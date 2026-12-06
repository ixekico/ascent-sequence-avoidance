# Pattern-avoiding ascent sequences

An ascent sequence starts with zero. Each subsequent entry is at most one plus the number of earlier adjacent rises. Entries in a forbidden pattern occur at increasing positions and may be separated by other letters.

These AI-assisted research drafts address the three cases marked open in Table 1 of Liu, Kitaev and Zhang. [Problem statements and published initial values](https://arxiv.org/html/2604.06735v3)

| Manuscript | Contents | Reproduction |
| --- | --- | --- |
| [Avoiding 0121, with and without 0120](output/pdf/ascent-avoidance.pdf) · [LaTeX](output/pdf/ascent-avoidance.tex) | Record decomposition, exact generating functions and logarithmic growth | [Python verifier](output/pdf/verify_ascent.py) |
| [Avoiding 0120](output/pdf/ascent-0120.pdf) · [LaTeX](output/pdf/ascent-0120.tex) | Witness update, rational generating functions at fixed nonrise count, exact pole orders and logarithmic growth | [Python verifier](output/pdf/verify_0120.py) |

## Lean proofs

The project uses Lean 4.19.0 and its standard library. The definitions in [Patterns](AscentAvoidance/Patterns.lean) use literal ordered subsequences. [Monitor](AscentAvoidance/Monitor.lean) proves the extension rule and the minimum-witness test for 0120. [Counting](AscentAvoidance/Counting.lean) proves soundness, completeness and absence of duplicates for the executable reference enumeration, for every length, under the 0120, 0121, simultaneous and 0122 restrictions.

The named results include `middle_iff_positive_triple`, `both_block_after_record`, `first_threshold_update`, `enumerate_spec`, `enumerate_nodup` and `high_iff_repeat`, all in the `AscentAvoidance` namespace. The manuscripts supply the proofs of their generating-function identities, exact pole orders, asymptotic estimates and non-D-finiteness. The Python programs implement the more efficient enumerations used for the numerical tables.

From the repository root, run

```sh
lake build
python -B output/pdf/verify_ascent.py --through 24 --brute-through 13
python -B output/pdf/verify_0120.py --through 24 --brute-through 13 --reverse-through 16 --slices 6
```

The Python checks require Python 3.10 or later and use only the standard library. Both PDFs can be rebuilt from their adjacent sources with a standard LaTeX distribution or Tectonic.
