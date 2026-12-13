# A Lean 4 proof of Kauers–Koutschan Conjecture 23 (OEIS A164735)

Jeff Echt, December 2026

This repository contains a complete, machine-checked proof of a conjecture about the Kaprekar map
that was stated as open in 2023. The proof compiles in Lean 4 with Mathlib, with no `sorry`.

## The result

The Kaprekar map sends a number to (its digits in descending order) minus (its digits in
ascending order). For example 6174 ↦ 7641 − 1467 = 6174. A 3-cycle is a set of three distinct
numbers that the map permutes cyclically, such as

    64308654 → 83208762 → 86526432 → 64308654.

Let a(n) be the number of 3-cycles among n-digit numbers (OEIS [A164735](https://oeis.org/A164735)).

**Theorem.** For every n ≥ 3, writing n = 18k + i with 0 ≤ i < 18, a(n) = P_i(k) / 40, where
P_0, …, P_17 are the eighteen explicit polynomials of degree 5 listed in `Kaprekar/Spec.lean`.

This is Conjecture 23 of

> M. Kauers and C. Koutschan, *Some D-finite and some possibly D-finite sequences in the OEIS*,
> Journal of Integer Sequences 26 (2023), Article 23.4.5, [arXiv:2303.02793](https://arxiv.org/abs/2303.02793).

The authors found the formula by fitting the 70 known terms. They identified two families of
numbers lying on 3-cycles, but could not rule out further families for large n. The proof here
shows that there are no others, and then counts the two families.

Simple example: for n = 12 the two families give 12 + 3·6 = 30 numbers on 3-cycles, so
a(12) = 10, and the formula gives P_12(0) / 40 = 400 / 40 = 10.

## Where to look

- **Statement:** `Kaprekar/Spec.lean` (about 60 lines, self-contained). It defines the map, the
  count `numThreeCycles`, the polynomials `conjPoly`, and
  `Conjecture23 : ∀ n, 3 ≤ n → 40 * numThreeCycles n = conjPoly (n % 18) (n / 18)`.
- **Theorem:** `conjecture23 : Conjecture23` in `Kaprekar/Main.lean`.

## Status

The proof is checked by Lean, subject to the trust assumptions listed below. It has not been
peer reviewed.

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

`gen_count.py` and `gen_final.py` generated `Count.lean` and `Final.lean`; they are not trusted.
`Bench.lean` is a small timing tool and is not part of the proof.
