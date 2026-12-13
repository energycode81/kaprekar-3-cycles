# Conjecture 23 of Kauers–Koutschan (OEIS A164735) in Lean 4

**Statement** (`Kaprekar/Spec.lean`, self-contained, about 60 lines): for every n ≥ 3,
`40 * numThreeCycles n = conjPoly (n % 18) (n / 18)`, where `numThreeCycles n` is the number of
3-cycles of the base-10 Kaprekar map (digits descending minus digits ascending) among n-digit
numbers, and `conjPoly` is the 18-case quasi-polynomial of the conjecture.

**Theorem**: `conjecture23 : Conjecture23` in `Kaprekar/Main.lean`.

Simple example: n = 12 gives 12 + 3·6 = 30 cycle points, so 10 three-cycles.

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
