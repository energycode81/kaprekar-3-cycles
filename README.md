# A Lean 4 proof of Kauers–Koutschan Conjecture 23 (OEIS A164735)

Jeff Echt, December 2026

This repository contains a complete, machine-checked proof of a conjecture about the Kaprekar map
that was stated as open in 2023. It is an independent proof; an earlier one exists (see
"Related work" below). The proof compiles in Lean 4 with Mathlib, with no `sorry`.

## The result

The Kaprekar map sends a number to (its digits in descending order) minus (its digits in
ascending order). For example 6174 ↦ 7641 − 1467 = 6174. A 3-cycle is a set of three distinct
numbers that the map permutes cyclically, such as

    64308654 → 83208762 → 86526432 → 64308654.

Let a_n be the number of 3-cycles among n-digit numbers (OEIS [A164735](https://oeis.org/A164735)).
For example a_8 = 1: the cycle above is the only one among 8-digit numbers.

**Theorem.** Let n ≥ 3. Divide n by 18: let k be the quotient and i the remainder, so that
n = 18k + i with 0 ≤ i ≤ 17. Then a_n = a_{18k+i} is given by the following table: the
remainder i selects the row, and the quotient k is substituted into it.

| i | 40 · a_{18k+i} |
|---|---|
| 0 | 3(243k⁵ + 405k⁴ + 35k³ + 395k² − 318k + 40) |
| 1 | k(729k⁴ − 405k³ − 615k² + 225k + 106) |
| 2 | 729k⁵ + 1620k⁴ + 735k³ + 1320k² − 684k + 40 |
| 3 | k(729k⁴ − 705k² + 136) |
| 4 | 3k(243k⁴ + 675k³ + 515k² + 565k − 118) |
| 5 | k(729k⁴ + 405k³ − 615k² − 225k + 106) |
| 6 | 3k(243k⁴ + 810k³ + 845k² + 790k + 32) |
| 7 | 3k(k + 1)(243k³ + 27k² − 142k + 12) |
| 8 | 729k⁵ + 2835k⁴ + 3705k³ + 3405k² + 726k + 40 |
| 9 | 3k(k + 1)(243k³ + 162k² − 127k − 18) |
| 10 | 729k⁵ + 3240k⁴ + 5055k³ + 4860k² + 1636k + 160 |
| 11 | 3k(k + 1)(243k³ + 297k² − 52k − 48) |
| 12 | 729k⁵ + 3645k⁴ + 6585k³ + 6795k² + 2926k + 400 |
| 13 | 3k(k + 1)(243k³ + 432k² + 83k − 58) |
| 14 | 729k⁵ + 4050k⁴ + 8295k³ + 9270k² + 4696k + 800 |
| 15 | 3k(k + 1)(243k³ + 567k² + 278k − 28) |
| 16 | 3(k + 3)(243k⁴ + 756k³ + 1127k² + 734k + 160) |
| 17 | 3k(k + 1)(243k³ + 702k² + 533k + 62) |

Examples:

- n = 8: k = 0, i = 8. Row 8 at k = 0 gives 40, so a_8 = 40 / 40 = 1.
- n = 12: k = 0, i = 12. Row 12 at k = 0 gives 400, so a_12 = 10.
- n = 26: k = 1, i = 8. Row 8 at k = 1 gives 11440, so a_26 = 286.

So 8-digit and 26-digit numbers use the same row, because both leave remainder 8 when divided
by 18; they differ only in k.

This is Conjecture 23 of

> M. Kauers and C. Koutschan, *Some D-finite and some possibly D-finite sequences in the OEIS*,
> Journal of Integer Sequences 26 (2023), Article 23.4.5, [arXiv:2303.02793](https://arxiv.org/abs/2303.02793).

The authors found the formula by fitting the 70 known terms. They identified two families of
numbers lying on 3-cycles, but could not rule out further families for large n. The proof here
shows that there are no others, and then counts the two families: for n = 12, for instance,
they contain 12 + 3·6 = 30 numbers, which form the 10 cycles.

### Why 18 cases

Every number on a 3-cycle follows one of two digit patterns (the families X and Y of the paper),
each made of blocks of repeated digits whose lengths can vary. Counting 3-cycles among n-digit
numbers therefore means counting the ways to choose the block lengths so that they add up to n
digits.

Counts of this kind are given by polynomials. A simple example, which has nothing to do with
digits: take a whole number t and count the ways to write it as a sum of two positive integers,
where the order matters. The answer is t − 1. For t = 5 the four ways are 1 + 4, 2 + 3, 3 + 2
and 4 + 1.

Often, though, one polynomial is not enough, and the formula depends on a remainder. Change
the example so that the order does not matter. Then 5 can be written in two ways (1 + 4 and
2 + 3) and 6 in three ways (1 + 5, 2 + 4 and 3 + 3). The count is t/2 when t is even and
(t − 1)/2 when t is odd: two polynomials, selected by the remainder of t modulo 2.

The Kaprekar count a_n behaves the same way, with the remainder of the number of digits n
modulo 18 in place of the remainder of t modulo 2. Three effects depend on n:

- **Even or odd.** The numbers in family Y always have an even number of digits (8, 10, 12, …).
  So family Y contributes to a_n when n is even and contributes nothing when n is odd.

  *Example.* The smallest member of family Y is the 8-digit number 64308654, which lies on the
  cycle shown at the top. With 10 digits, family Y gives three cycles, one of them being
  6431088654 → 8732087622 → 8655264432. With 9 digits it gives none, and indeed a_9 = 0.

- **A block of 9 digits.** A number in family X has 2 × (a whole number) + 9m digits, where m
  counts how many times a certain 9-digit group of blocks is repeated. The first part is always
  even, so if n is even then m must be even (m = 0, 2, 4, …), and if n is odd then m must be odd
  (m = 1, 3, 5, …). Either way m goes up in steps of 2, and each step costs 2 × 9 = 18 digits.

  *Example.* With m = 0 the first cycle of family X has 10 digits:
  9751088421 → 9775084221 → 9755084421. With m = 1 the first has 19 digits:
  9876542109887543211 → 9877654209875432211 → 9876554209875443211. With m = 2 the first has
  28 digits. So for even n a new batch of cycles appears at 10, 28, 46, … digits, and for odd n
  at 19, 37, 55, … digits: every 18 digits in both cases.

- **A correction with period 3.** Some choices of block lengths in family X give a number that
  the map sends to itself (a fixed point) instead of a 3-cycle. This happens when three of the
  block lengths line up. These choices are subtracted from the count, and how many there are
  depends on a remainder modulo 3.

  *Example.* The smallest member of family X is 97508421, and the map sends it to itself:
  98754210 − 01245789 = 97508421. With m = 0, the number of such choices for
  n = 8, 10, 12, 14, 16, 18, 20, 22, 24, 26 is 1, 2, 3, 5, 7, 9, 12, 15, 18, 22. It grows by
  1, 1, 2, 2, 2, 3, 3, 3, 4: the step goes up once every three terms, so the exact count depends
  on which of three positions n is in.

Together these repeat exactly every 18 digits. For a fixed remainder i they always work out the
same way, so a_{18k+i} is an exact polynomial in k: one polynomial for each of the 18
remainders. The degree is 5 because, for each m, family X has four free block lengths (degree 4),
and summing over the possible values of m adds one more.

## Where to look

- **Readable account:** [`doc/kaprekar-3-cycles-proof.pdf`](doc/kaprekar-3-cycles-proof.pdf), a
  five-page note on what is proved, why the two families X and Y are the key, and how they were
  shown to be the only 3-cycles. The LaTeX source is beside it.
- **Statement:** `Kaprekar/Spec.lean` (about 60 lines, self-contained). It defines the map, the
  count `numThreeCycles`, the table above as `conjPoly i k`, and
  `Conjecture23 : ∀ n, 3 ≤ n → 40 * numThreeCycles n = conjPoly (n % 18) (n / 18)`.
- **Theorem:** `conjecture23 : Conjecture23` in `Kaprekar/Main.lean`.
- **Classification:** `paper_classification` in `Kaprekar/Paper.lean`. It defines the paper's
  patterns X_{m,a,b,c,d,e} and Y_{a,b,c} as numbers (`numX`, `numY`) and proves that every number
  on a 3-cycle is a non-fixed X_{m,a,b,c,d,e}, or a Y_{a,b,c}, or one of the other two members of
  the cycle of a Y_{a,b,c}. The same file proves the paper's arrow
  X_{m,a,b,c,d,e} → X_{m,c−1,b,d,a+1,e} (`numX_step`) using the standard axioms only.

## Status

The proof is checked by Lean, subject to the trust assumptions listed below. It has not been
peer reviewed.

## Related work

This is not the first proof. An earlier, independent Lean 4 proof of an equivalent statement
exists at [lefttosolve.com/p/oeis-a164735](https://lefttosolve.com/p/oeis-a164735). It proves the
recurrence and generating function conjectured for A164735 by Chai Wah Wu in 2024, which are
equivalent to the closed form above. Its key reduction was merged on 29 November 2026
([pull request](https://github.com/lefttosolve2/open-math-agents/pull/67330)) and the problem was
marked closed there on 12 December 2026; as of 21 December 2026 its statement was still under
review on that site. It also proceeds by showing that the families X and Y are the only 3-cycles.

The proof in this repository was developed in December 2026 without knowledge of that work. I
learned of it on 21 December 2026. The two are separate developments: this one states the
Kauers–Koutschan closed form directly (`Kaprekar/Spec.lean`) and ties the classification to the
digit patterns printed in their paper (`paper_classification`).

## How this was made

The proof was developed with Anthropic's Claude Fable 5.2, which wrote the Lean code. Lean's
check of the proof does not depend on who or what wrote it: what has to be trusted is listed
under "What is trusted" below.

## Rebuild

Lean `v4.36.0` (see `lean-toolchain`), Mathlib pinned in `lake-manifest.json`.

    lake exe cache get
    lake build

The last lines of the build print the axioms `conjecture23` depends on.

## What is trusted

- Lean's kernel and the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- 95 `native_decide` axioms: 90 runs of the verified checker (`Kaprekar/Run/*`) and 5 family
  runs (`Kaprekar/RunFam.lean`). These trust the Lean compiler for the code in `KCore/`.
- That `Kaprekar/Spec.lean` says what the conjecture says. Read that file; nothing else needs
  to be read to know what was proved.

No `sorry`, no extra axioms.

## Layout

| Files | Content |
|---|---|
| `KCore/` | Compiled definitions: certificate checker, symbolic step, families |
| `PL`, `Sym`, `Sound`, `FamSound` | Soundness of the checker |
| `Run/*`, `RunAll`, `RunFam` | The `native_decide` runs |
| `Eval`, `Glue` | `class3`: classification of 3-periodic digit-count vectors |
| `Digits`, `Pairing`, `Link1..3`, `Num` | Link from digit-count vectors to actual numbers |
| `Cycle`, `Cycle2`, `Cycle3`, `Card` | `card_cycle`: cycle points ↔ parameter sets |
| `Count`, `Count2`, `Final` | Counting the parameter sets; identity with `conjPoly` |
| `Main` | `conjecture23` |
| `Paper` | The families as the paper writes them: `numX_step`, `numX_cycle`, `numY_cycle`, `paper_classification` |

`gen_count.py` and `gen_final.py` generated `Count.lean` and `Final.lean`; they are not trusted.
`Bench.lean` is a small timing tool and is not part of the proof.
