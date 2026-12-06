# Pattern-avoiding ascent sequences

An ascent sequence starts with zero. Each subsequent entry is at most one plus the number of earlier adjacent rises. Entries in a forbidden pattern occur at increasing positions and may be separated by other letters.

The first two AI-assisted research drafts address the three cases marked open in Table 1 of Liu, Kitaev and Zhang. A third draft gives a scalar continued fraction for 0122, previously enumerated by a catalytic functional equation. [Liu, Kitaev and Zhang](https://arxiv.org/html/2604.06735v3) · [Mansour and Shabani](https://doi.org/10.26493/2590-9770.1952.f7b)

| Manuscript | Contents | Reproduction |
| --- | --- | --- |
| [Avoiding 0121, with and without 0120](output/pdf/ascent-avoidance.pdf) · [LaTeX](output/pdf/ascent-avoidance.tex) | Record decomposition, exact generating functions and logarithmic growth | [Python verifier](output/pdf/verify_ascent.py) |
| [Avoiding 0120](output/pdf/ascent-0120.pdf) · [LaTeX](output/pdf/ascent-0120.tex) | Witness update, rational generating functions at fixed nonrise count, exact pole orders and logarithmic growth | [Python verifier](output/pdf/verify_0120.py) |
| [A continued fraction for 0122](output/pdf/ascent-0122.pdf) · [LaTeX](output/pdf/ascent-0122.tex) | Explicit scalar continued fraction and the first error of every finite convergent | [Python verifier](output/pdf/verify_0122.py) |

## Lean proofs

Both Lean projects pin Lean 4.19.0. The root project uses its standard library. The power-series project in [series](series) also pins mathlib.

| Subject | Kernel-checked results |
| --- | --- |
| All four classes | Literal ordered-subsequence definitions, soundness, completeness and absence of duplicates for the reference enumeration at every length. [Patterns](AscentAvoidance/Patterns.lean) · [Counting](AscentAvoidance/Counting.lean) |
| 0120 and 0121 | The minimum-witness update for 0120, the positive-triple characterization for 0121, both directions of the binary-prefix decomposition, the bound of two repeats per nonrise, and the cover of available used letters by the last two positions of each increasing run. [Monitor](AscentAvoidance/Monitor.lean) · [Structure](AscentAvoidance/Structure.lean) |
| 0120 generating function and poles | The finite transfer formula for every nonrise count, the integer numerator with value one at one, and the exact degree and leading coefficient of the eventual polynomial. The proof identifies the unique reduced path attaining the triangular pole order. [Transfer formula](series/AscentSeries/FirstMatrix.lean) · [Equality case](series/AscentSeries/Extremal.lean) · [Exact pole theorem](series/AscentSeries/ExactPole.lean) |
| 0121 record blocks | A bijective insertion enumeration, its differential identity and the zero-decoration identity for each positive length. [Bare blocks](series/AscentSeries/BlockSeries.lean) · [Decorations](series/AscentSeries/ZeroGaps.lean) |
| 0121 and joint generating functions | Both ordinary generating functions in (4) and (5), from literal avoidance through the normalized record decomposition to the bivariate matrix inverse. The matrix weights agree with the decorated block coefficients in (2). [Matrix weights](series/AscentSeries/BlockEntries.lean) · [Record matrix](series/AscentSeries/RecordMatrix.lean) · [Joint formula](series/AscentSeries/PairSeries.lean) · [Single formula](series/AscentSeries/SingleSeries.lean) |
| Rationality in (3)–(5) | Every matrix entry is rational in both variables. Each univariate summand has polynomial numerator and denominator with nonzero denominator at zero. Its minimum degree gives coefficientwise finiteness. [Finite block automaton](series/AscentSeries/BlockAutomaton.lean) · [Rationality and support](series/AscentSeries/RationalFormula.lean) |
| Growth in the first two papers | The two logarithmic terms with an $O(n)$ remainder for all three literal counting sequences. The lower bound uses independently permuted columns of rectangular blocks. The upper bound encodes new labels by increasing ranks and cross-block repeats by binary trees. [Lower bound](series/AscentSeries/GrowthLower.lean) · [Coding bound](series/AscentSeries/CodingBound.lean) · [Asymptotic theorem](series/AscentSeries/LogGrowth.lean) |
| Analytic consequences | Zero ordinary radius, absolute convergence of the exponential series at every real argument, and absence of polynomial recurrences and differential equations over the reals. The recurrence proof compares neighboring coefficients at a discrete maximum. [Radii](series/AscentSeries/Radius.lean) · [Recurrences](series/AscentSeries/RecurrenceGap.lean) · [Differential equations](series/AscentSeries/DifferentialGap.lean) |
| 0122 | Equivalence of the compact rank recurrence and the exact number of words satisfying the literal definition. [HighRank](AscentAvoidance/HighRank.lean) |
| 0122 continued fraction | The rank generating series, reduction by finite differences to a tridiagonal recurrence, and the main theorem for every truncation depth. The depth-$N$ fraction agrees through degree $3N+1$ and undercounts by $N!$ at degree $3N+2$. [Rank series](series/AscentSeries/RankSeries.lean) · [Continued fraction and error](series/AscentSeries/Fraction.lean) |

In the first paper the two variables in the finite record inverse count positive letters and zeros. In the second paper the triangular exponent is $(d+2)(d+1)/2$ for exactly $d$ nonrises. For the third paper, the proof runs from the literal counting problem through the continued fraction and its first omitted coefficient.

From the repository root, run

```sh
lake build
python -B output/pdf/verify_ascent.py --through 24 --brute-through 13
python -B output/pdf/verify_0120.py --through 24 --brute-through 13 --reverse-through 16 --slices 6
python -B output/pdf/verify_0122.py --through 80 --brute-through 13
```

To check the generating functions and growth estimates, run

~~~sh
cd series
lake exe cache get Mathlib.RingTheory.Polynomial.HilbertPoly Mathlib.RingTheory.PowerSeries.Derivative Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Data.Nat.Choose.Bounds Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum
lake build
lake env lean Audit.lean
~~~

The main public declarations for all three manuscripts are listed in [the Lean audit](series/Audit.lean). The Python checks require Python 3.10 or later and use only the standard library. All PDFs can be rebuilt from their adjacent sources with a standard LaTeX distribution or Tectonic.
