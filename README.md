# Squares and Rectangles Bounded by the Sides and Diagonals of a Regular Polygon (OEIS A402844)

Lean 4 formalization and companion AMS LaTeX paper proving the open conjecture in [OEIS A402844](https://oeis.org/A402844) (*Number of squares bounded by the sides and diagonals of a regular 4n-gon*, authored by Pietro Tiaraju Giavarina dos Santos on November 27, 2026 and published December 5, 2026).

## Main Results

Importing only `Mathlib.Analysis.Convex.Segment` and `Mathlib.RingTheory.Polynomial.Cyclotomic.Roots` with zero computational-reflection tactics, all 7 exported theorems live in `OeisA402844.lean` under the namespace `OeisA402844`:

- **Equal-parity four-cosine classification** (`four_cosine_vanishing_classification`): classifies all positive-side solutions of `cos(pi d_0/(4n)) + cos(pi d_2/(4n)) = cos(pi d_1/(4n)) + cos(pi d_3/(4n))` in `{1, ..., 4n - 1}^4` of common parity (and their unit-disk subfamily) into orthogonal pair-matchings, the chiral trigonal `3 + 3 + 2` family (`3 | n`), nine chiral pentagonal-trigonal `D_4`-orbits (`15 | n`: four in-disk, five exterior), and three chiral exterior heptagonal-trigonal `D_4`-orbits (`21 | n`).
- **Divisibility obstruction and similarity invariance** (`boundedSquare_empty_of_not_dvd`, `boundedSquare_similarity_invariant`): no square is formed by the chords or extended chord lines of a regular `m`-gon when `4` does not divide `m`, and the bounded-square count is invariant under every orientation-preserving and orientation-reversing Euclidean similarity of `Complex`.
- **Closed form, chirality decomposition, and recurrence of OEIS A402844** (`oeis_a402844`, `a402844_decomposition_and_recurrence`): for every `n >= 1`, `a402844 n = n^2 * (2 * n - 1) + c(n) + d(n)` with `c(n) = 0` (`3` not dividing `n`), `4 * n * (n - 3) / 3` (`n = 3 (mod 6)`), `4 * n^2 / 3` (`6 | n`), and `d(n) = 32 * n` (`15 | n`), `0` otherwise, splitting into `n^2` concentric, `2 * n^2 * (n - 1)` off-center orthogonal (`n^2 * (2 * n - 1)` achiral), and `c(n) + d(n)` chiral squares (nonempty if and only if `3 | n` and `n >= 6`), with constant third period-`30` difference `324000` and order-`120` linear recurrence.
- **Extended-line squares and all-polygon rectangles** (`extendedSquareCount_eq`, `boundedRectangleCount_eq`): establishes the exact period-`105` closed form `extendedSquareCount n = n * (2 * n - 1) * (4 * n - 3) + 8 * n * (n - 3) * [3 | n] + 72 * n * [15 | n] + 24 * n * [21 | n]` (with third period-`105` difference `55566000`), and the exact bounded and extended rectangle counts `boundedRectangleCount (2 * k) = k^3 * (k^2 - 1) / 24` and two-branch quintic `extendedRectangleCount (2 * k)` (both `0` for odd `m`).

## Repository Layout

- `OeisA402844.lean` -- complete self-contained Lean 4 formalization (28 public definitions, 7 exported theorems, zero `sorry`, zero custom axioms).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution separation and configuration for independent kernel and comparator verification across all 7 theorems (axioms restricted to `propext`, `Quot.sound`, and `Classical.choice`).
- `paper/oeis_a402844.tex`, `paper/oeis_a402844.pdf` -- companion 24-page AMS LaTeX paper.
- `formalization.yaml` -- structured metadata for the [Palomar formalization registry](https://submit.palomar-registry.org/).

## Verification

With Lean `v4.35.0-rc2` (see `lean-toolchain`) and `lake`:

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Challenge.lean Solution.lean OeisA402844.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (see `LICENSE`).
