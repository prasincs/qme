//! Hygienic `TextEdit` rewrites emitted by `Obs_0` projections & Live Probes.
//!
//! Interactive `qme-viz` actions NEVER mutate live program memory or bypass kernel proofs;
//! they emit syntactic `TextEdit` patches validated for bounds, UTF-8 boundaries, and non-overlap.

use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Hygienic byte-range source rewrite.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TextEdit {
    pub file: String,
    pub start_byte: usize,
    pub end_byte: usize,
    pub replacement: String,
}

impl TextEdit {
    pub fn new(
        file: impl Into<String>,
        start_byte: usize,
        end_byte: usize,
        replacement: impl Into<String>,
    ) -> Self {
        Self {
            file: file.into(),
            start_byte,
            end_byte,
            replacement: replacement.into(),
        }
    }
}

/// Errors returned when validating or applying hygienic `TextEdit` patches.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum TextEditError {
    #[error("invalid edit range: start_byte ({start}) > end_byte ({end})")]
    InvalidRange { start: usize, end: usize },
    #[error("edit range {start}..{end} out of bounds for source length {len}")]
    OutOfBounds {
        start: usize,
        end: usize,
        len: usize,
    },
    #[error("edit offset {offset} is not on a UTF-8 character boundary")]
    InvalidUtf8Boundary { offset: usize },
    #[error("overlapping edits detected between {first_start}..{first_end} and {second_start}..{second_end}")]
    OverlappingEdits {
        first_start: usize,
        first_end: usize,
        second_start: usize,
        second_end: usize,
    },
    #[error("mismatched target files in TextEdit batch: expected `{expected}`, found `{found}`")]
    MismatchedFile { expected: String, found: String },
}

/// Validates and applies a batch of non-overlapping `TextEdit` patches to `source`.
pub fn apply_text_edits(source: &str, edits: &[TextEdit]) -> Result<String, TextEditError> {
    if let Some(first) = edits.first() {
        for edit in &edits[1..] {
            if edit.file != first.file {
                return Err(TextEditError::MismatchedFile {
                    expected: first.file.clone(),
                    found: edit.file.clone(),
                });
            }
        }
    }

    let len = source.len();
    let mut sorted: Vec<&TextEdit> = edits.iter().collect();

    for edit in &sorted {
        if edit.start_byte > edit.end_byte {
            return Err(TextEditError::InvalidRange {
                start: edit.start_byte,
                end: edit.end_byte,
            });
        }
        if edit.end_byte > len {
            return Err(TextEditError::OutOfBounds {
                start: edit.start_byte,
                end: edit.end_byte,
                len,
            });
        }
        if !source.is_char_boundary(edit.start_byte) {
            return Err(TextEditError::InvalidUtf8Boundary {
                offset: edit.start_byte,
            });
        }
        if !source.is_char_boundary(edit.end_byte) {
            return Err(TextEditError::InvalidUtf8Boundary {
                offset: edit.end_byte,
            });
        }
    }

    sorted.sort_by_key(|e| (e.start_byte, e.end_byte));
    for pair in sorted.windows(2) {
        if pair[0].end_byte > pair[1].start_byte {
            return Err(TextEditError::OverlappingEdits {
                first_start: pair[0].start_byte,
                first_end: pair[0].end_byte,
                second_start: pair[1].start_byte,
                second_end: pair[1].end_byte,
            });
        }
    }

    let mut out = source.to_string();
    for edit in sorted.into_iter().rev() {
        out.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn applies_non_overlapping_edits_deterministically() {
        let src = "let tx = open(); use(tx);";
        let edits = vec![
            TextEdit::new("chan.qme", 17, 24, "defer close(tx); send(tx)"),
            TextEdit::new("chan.qme", 4, 6, "tx :^1 Sender @ once"),
        ];
        let out = apply_text_edits(src, &edits).expect("valid edits");
        assert_eq!(out, "let tx :^1 Sender @ once = open(); defer close(tx); send(tx);");
    }

    #[test]
    fn rejects_overlapping_out_of_bounds_and_invalid_ranges() {
        let src = "abcde";
        assert!(matches!(
            apply_text_edits(src, &[TextEdit::new("a.qme", 3, 2, "x")]),
            Err(TextEditError::InvalidRange { .. })
        ));
        assert!(matches!(
            apply_text_edits(src, &[TextEdit::new("a.qme", 0, 10, "x")]),
            Err(TextEditError::OutOfBounds { .. })
        ));
        assert!(matches!(
            apply_text_edits(
                src,
                &[
                    TextEdit::new("a.qme", 0, 3, "x"),
                    TextEdit::new("a.qme", 2, 4, "y"),
                ]
            ),
            Err(TextEditError::OverlappingEdits { .. })
        ));
        assert_eq!(
            apply_text_edits(
                src,
                &[
                    TextEdit::new("file_a.qme", 0, 1, "X"),
                    TextEdit::new("file_b.qme", 2, 3, "Y"),
                ]
            ),
            Err(TextEditError::MismatchedFile {
                expected: "file_a.qme".to_string(),
                found: "file_b.qme".to_string(),
            })
        );
    }
}
