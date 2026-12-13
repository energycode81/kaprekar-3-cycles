import Mathlib

/-!
# Statement of Conjecture 23 of Kauers and Koutschan (OEIS A164735)

This file contains only definitions.  It depends on nothing else in the project.
-/

/-- The Kaprekar map in base 10: the number formed by the digits of `x` in descending order minus
the number formed by them in ascending order.  (`Nat.digits` lists the least significant digit
first, so an ascending list is the descending-order number.) -/
def kaprekar (x : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≤ ·)) -
    Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≤ ·)).reverse

/-- The `n`-digit numbers that lie on a cycle of length exactly 3. -/
def threeCyclePoints (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter fun x =>
    (Nat.digits 10 x).length = n ∧ kaprekar (kaprekar (kaprekar x)) = x ∧ kaprekar x ≠ x

/-- A164735: the number of 3-cycles among `n`-digit numbers. -/
def numThreeCycles (n : ℕ) : ℕ := (threeCyclePoints n).card / 3

/-- The eighteen polynomials of Conjecture 23 (to be divided by 40). -/
def conjPoly (i : ℕ) (k : ℤ) : ℤ :=
  match i with
  | 0 => 3 * (243 * k ^ 5 + 405 * k ^ 4 + 35 * k ^ 3 + 395 * k ^ 2 - 318 * k + 40)
  | 1 => k * (729 * k ^ 4 - 405 * k ^ 3 - 615 * k ^ 2 + 225 * k + 106)
  | 2 => 729 * k ^ 5 + 1620 * k ^ 4 + 735 * k ^ 3 + 1320 * k ^ 2 - 684 * k + 40
  | 3 => k * (729 * k ^ 4 - 705 * k ^ 2 + 136)
  | 4 => 3 * k * (243 * k ^ 4 + 675 * k ^ 3 + 515 * k ^ 2 + 565 * k - 118)
  | 5 => k * (729 * k ^ 4 + 405 * k ^ 3 - 615 * k ^ 2 - 225 * k + 106)
  | 6 => 3 * k * (243 * k ^ 4 + 810 * k ^ 3 + 845 * k ^ 2 + 790 * k + 32)
  | 7 => 3 * k * (k + 1) * (243 * k ^ 3 + 27 * k ^ 2 - 142 * k + 12)
  | 8 => 729 * k ^ 5 + 2835 * k ^ 4 + 3705 * k ^ 3 + 3405 * k ^ 2 + 726 * k + 40
  | 9 => 3 * k * (k + 1) * (243 * k ^ 3 + 162 * k ^ 2 - 127 * k - 18)
  | 10 => 729 * k ^ 5 + 3240 * k ^ 4 + 5055 * k ^ 3 + 4860 * k ^ 2 + 1636 * k + 160
  | 11 => 3 * k * (k + 1) * (243 * k ^ 3 + 297 * k ^ 2 - 52 * k - 48)
  | 12 => 729 * k ^ 5 + 3645 * k ^ 4 + 6585 * k ^ 3 + 6795 * k ^ 2 + 2926 * k + 400
  | 13 => 3 * k * (k + 1) * (243 * k ^ 3 + 432 * k ^ 2 + 83 * k - 58)
  | 14 => 729 * k ^ 5 + 4050 * k ^ 4 + 8295 * k ^ 3 + 9270 * k ^ 2 + 4696 * k + 800
  | 15 => 3 * k * (k + 1) * (243 * k ^ 3 + 567 * k ^ 2 + 278 * k - 28)
  | 16 => 3 * (k + 3) * (243 * k ^ 4 + 756 * k ^ 3 + 1127 * k ^ 2 + 734 * k + 160)
  | _ => 3 * k * (k + 1) * (243 * k ^ 3 + 702 * k ^ 2 + 533 * k + 62)

/-- **Conjecture 23** (Kauers–Koutschan 2023): for `n ≥ 3`, writing `n = 18 k + i`,
`a(n) = P_i(k) / 40`. -/
def Conjecture23 : Prop :=
  ∀ n : ℕ, 3 ≤ n → 40 * (numThreeCycles n : ℤ) = conjPoly (n % 18) (n / 18)
