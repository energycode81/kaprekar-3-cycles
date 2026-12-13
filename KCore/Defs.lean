/-!
# A small verified checker for piecewise-linear integer arithmetic

Expressions are built from inputs, constants, `+`, `-`, `min`, `max` and `if c ≥ 1 then a else b`.
`sym` evaluates an expression symbolically over affine forms in six nonnegative integer variables,
splitting into cases at every `min`, `max` and `ite`.  A case is dropped only when `refute` proves it
empty, and `refute` only trusts an exactly verified Farkas certificate (`certOK`).
-/

namespace PL

/-- An affine form `a0*x0 + ... + a5*x5 + k` in six variables. -/
structure Form where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  k : Int
  deriving DecidableEq, Repr, Inhabited

structure Env where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int

def Env.Nonneg (e : Env) : Prop :=
  0 ≤ e.x0 ∧ 0 ≤ e.x1 ∧ 0 ≤ e.x2 ∧ 0 ≤ e.x3 ∧ 0 ≤ e.x4 ∧ 0 ≤ e.x5

namespace Form

def eval (f : Form) (e : Env) : Int :=
  f.a0 * e.x0 + f.a1 * e.x1 + f.a2 * e.x2 + f.a3 * e.x3 + f.a4 * e.x4 + f.a5 * e.x5 + f.k

def const (c : Int) : Form := ⟨0, 0, 0, 0, 0, 0, c⟩

def add (f g : Form) : Form :=
  ⟨f.a0 + g.a0, f.a1 + g.a1, f.a2 + g.a2, f.a3 + g.a3, f.a4 + g.a4, f.a5 + g.a5, f.k + g.k⟩

def sub (f g : Form) : Form :=
  ⟨f.a0 - g.a0, f.a1 - g.a1, f.a2 - g.a2, f.a3 - g.a3, f.a4 - g.a4, f.a5 - g.a5, f.k - g.k⟩

def smul (y : Int) (f : Form) : Form :=
  ⟨y * f.a0, y * f.a1, y * f.a2, y * f.a3, y * f.a4, y * f.a5, y * f.k⟩

def addc (f : Form) (c : Int) : Form :=
  ⟨f.a0, f.a1, f.a2, f.a3, f.a4, f.a5, f.k + c⟩

def neg (f : Form) : Form :=
  ⟨-f.a0, -f.a1, -f.a2, -f.a3, -f.a4, -f.a5, -f.k⟩

def isConst (f : Form) : Bool :=
  f.a0 == 0 && f.a1 == 0 && f.a2 == 0 && f.a3 == 0 && f.a4 == 0 && f.a5 == 0

end Form

/-- A context is a list of forms, each asserted to be `≥ 0`. -/
abbrev Ctx := List Form

def nth : List Form → Nat → Form
  | [], _ => Form.const 0
  | g :: _, 0 => g
  | _ :: r, n + 1 => nth r n

def nthI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: r, n + 1 => nthI r n

/-- `e` has nonnegative coordinates and satisfies every constraint of `Γ`. -/
def Sat (e : Env) (Γ : Ctx) : Prop := e.Nonneg ∧ ∀ g ∈ Γ, 0 ≤ g.eval e

/-! ## Farkas certificates -/

def combo (Γ : Ctx) : List (Nat × Int) → Form
  | [] => Form.const 0
  | p :: r => Form.add (Form.smul p.2 (nth Γ p.1)) (combo Γ r)

def negForm (s : Form) : Bool :=
  decide (s.a0 ≤ 0) && decide (s.a1 ≤ 0) && decide (s.a2 ≤ 0) && decide (s.a3 ≤ 0) &&
    decide (s.a4 ≤ 0) && decide (s.a5 ≤ 0) && decide (s.k < 0)

/-- Exact check of a certificate: nonnegative multipliers whose combination of the constraints has
nonpositive coefficients and negative constant. -/
def certOK (Γ : Ctx) (c : List (Nat × Int)) : Bool :=
  c.all (fun p => decide (0 ≤ p.2)) && negForm (combo Γ c)

end PL

/-!
# Certificate search (untrusted) and symbolic evaluation (verified)
-/

namespace PL

/-! ## Untrusted search for a Farkas certificate (floating-point simplex).
Nothing below `findCert` is used in any proof: its answer is re-checked exactly by `certOK`. -/

def ratApprox (v : Float) : Option (Nat × Nat) := Id.run do
  let mut x := v
  let mut p0 : Nat := 0
  let mut q0 : Nat := 1
  let mut p1 : Nat := 1
  let mut q1 : Nat := 0
  let scale : Float := if v.abs > 1.0 then v.abs else 1.0
  for _ in [0:40] do
    let fl := x.floor
    if fl > 1e12 then return none
    let a := fl.toUInt64.toNat
    let p2 := a * p1 + p0
    let q2 := a * q1 + q0
    if q2 > 100000000 then return none
    p0 := p1
    q0 := q1
    p1 := p2
    q1 := q2
    if (v - p1.toFloat / q1.toFloat).abs < 1e-10 * scale then return some (p1, q1)
    let fr := x - fl
    if fr < 1e-13 then return none
    x := 1.0 / fr
  return none

def Form.coefF (f : Form) (j : Nat) : Float :=
  match j with
  | 0 => Float.ofInt f.a0
  | 1 => Float.ofInt f.a1
  | 2 => Float.ofInt f.a2
  | 3 => Float.ofInt f.a3
  | 4 => Float.ofInt f.a4
  | 5 => Float.ofInt f.a5
  | _ => Float.ofInt f.k

/-- Look for multipliers `y ≥ 0` with `Σ y_i * (coefficients of g_i) ≤ 0` and `Σ y_i * k_i < 0`. -/
def findCert (Γ : Ctx) : Option (List (Nat × Int)) := Id.run do
  let cons := Γ.toArray
  let m := cons.size
  let c := m + 6          -- columns: y_0..y_{m-1}, sigma_0..sigma_5
  let w := c + 1          -- plus right-hand side
  let eps : Float := 1e-9
  let mut t : Array Float := Array.replicate (7 * w) 0.0
  for j in [0:6] do
    for i in [0:m] do
      t := t.set! (j * w + i) (cons[i]!.coefF j)
    t := t.set! (j * w + m + j) 1.0
  for i in [0:m] do
    t := t.set! (6 * w + i) (-(cons[i]!.coefF 6))
  t := t.set! (6 * w + c) 1.0
  let mut bas : Array Nat := #[m, m + 1, m + 2, m + 3, m + 4, m + 5, c]
  let mut found := false
  for _ in [0:20000] do
    let mut e := c
    for j in [0:c] do
      if e == c && t[6 * w + j]! > eps && !(bas.contains j) then e := j
    if e == c then break
    let mut lr := 7
    let mut best : Float := 0.0
    for r in [0:7] do
      let v := t[r * w + e]!
      if v > eps then
        let ra := t[r * w + c]! / v
        if lr == 7 || ra < best - 1e-12 ||
            ((ra - best).abs <= 1e-12 && r != 6 && (lr == 6 || bas[r]! < bas[lr]!)) then
          lr := r
          best := ra
    if lr == 7 then break
    let pv := t[lr * w + e]!
    for j in [0:w] do
      t := t.set! (lr * w + j) (t[lr * w + j]! / pv)
    for r in [0:7] do
      if r != lr then
        let f := t[r * w + e]!
        if f != 0.0 then
          for j in [0:w] do
            t := t.set! (r * w + j) (t[r * w + j]! - f * t[lr * w + j]!)
    bas := bas.set! lr e
    if lr == 6 then
      found := true
      break
  if !found then return none
  let mut items : List (Nat × Nat × Nat) := []
  let mut l : Nat := 1
  for r in [0:7] do
    let b := bas[r]!
    let v := t[r * w + c]!
    if b < m && v > 1e-11 then
      match ratApprox v with
      | none => return none
      | some (p, q) =>
        items := (b, p, q) :: items
        l := Nat.lcm l q
  return some (items.map fun (b, p, q) => (b, Int.ofNat (p * (l / q))))

/-! ## Verified part -/

/-- `true` only if `Γ` has no solution with nonnegative variables. -/
def infeasible (Γ : Ctx) : Bool :=
  match findCert Γ with
  | none => false
  | some c => certOK Γ c

/-- `true` only if no point of `Γ` satisfies `g ≥ 0`. -/
def refute (Γ : Ctx) (g : Form) : Bool :=
  if g.isConst then decide (g.k < 0) else infeasible (g :: Γ)

/-- Explore the case `g ≥ 0`, unless it is proven empty. -/
def split (Γ : Ctx) (g : Form) (k : Ctx → Bool) : Bool :=
  if refute Γ g then true else k (g :: Γ)

/-- Piecewise-linear expressions over a list of inputs. -/
inductive E where
  | inp (i : Nat)
  | const (c : Int)
  | add (a b : E)
  | sub (a b : E)
  | min (a b : E)
  | max (a b : E)
  | ite (c a b : E)      -- `if c ≥ 1 then a else b`
  deriving Repr, Inhabited

def E.eval (v : List Int) : E → Int
  | .inp i => nthI v i
  | .const c => c
  | .add a b => a.eval v + b.eval v
  | .sub a b => a.eval v - b.eval v
  | .min a b => Min.min (a.eval v) (b.eval v)
  | .max a b => Max.max (a.eval v) (b.eval v)
  | .ite c a b => if 1 ≤ c.eval v then a.eval v else b.eval v

/-- Symbolic evaluation in continuation-passing style: `k` is called on every case that is not
proven empty, with the constraints of that case and the affine value of the expression there. -/
def sym (fs : List Form) : E → Ctx → (Ctx → Form → Bool) → Bool
  | .inp i, Γ, k => k Γ (nth fs i)
  | .const c, Γ, k => k Γ (Form.const c)
  | .add a b, Γ, k => sym fs a Γ fun Γ1 fa => sym fs b Γ1 fun Γ2 fb => k Γ2 (fa.add fb)
  | .sub a b, Γ, k => sym fs a Γ fun Γ1 fa => sym fs b Γ1 fun Γ2 fb => k Γ2 (fa.sub fb)
  | .min a b, Γ, k => sym fs a Γ fun Γ1 fa => sym fs b Γ1 fun Γ2 fb =>
      split Γ2 (fb.sub fa) (fun Γ3 => k Γ3 fa) &&
        split Γ2 ((fa.sub fb).addc (-1)) (fun Γ3 => k Γ3 fb)
  | .max a b, Γ, k => sym fs a Γ fun Γ1 fa => sym fs b Γ1 fun Γ2 fb =>
      split Γ2 (fa.sub fb) (fun Γ3 => k Γ3 fa) &&
        split Γ2 ((fb.sub fa).addc (-1)) (fun Γ3 => k Γ3 fb)
  | .ite c a b, Γ, k => sym fs c Γ fun Γ1 fc =>
      split Γ1 (fc.addc (-1)) (fun Γ2 => sym fs a Γ2 k) &&
        split Γ1 fc.neg (fun Γ2 => sym fs b Γ2 k)

/-- Symbolic evaluation of a list of expressions. -/
def symL (fs : List Form) : List E → Ctx → (Ctx → List Form → Bool) → Bool
  | [], Γ, k => k Γ []
  | e :: es, Γ, k => sym fs e Γ fun Γ1 f => symL fs es Γ1 fun Γ2 r => k Γ2 (f :: r)

end PL

/-!
# The Kaprekar step on digit counts, as piecewise-linear layers, and the case-analysis checker

State vector (12 entries): `R_0 .. R_9` (digit counts), `k = ⌊n/2⌋`, `alive`.
-/

namespace PL

open E

def sumInp : List Nat → E
  | [] => .const 0
  | i :: r => .add (.inp i) (sumInp r)

def maxL : List E → E
  | [] => .const 0
  | [e] => e
  | e :: r => .max e (maxL r)

def iteChain : List (E × Int) → E
  | [] => .const 0
  | p :: r => .ite p.1 (.const p.2) (iteChain r)

/-- number of digits `≥ j` (inputs `R_0..R_9` at positions `0..9`) -/
def Pge (j : Nat) : E := sumInp (List.range' j (10 - j))
/-- number of digits `≤ m` -/
def Qle (m : Nat) : E := sumInp (List.range (m + 1))
/-- number of pairs (i-th largest, i-th smallest) whose difference is `≥ d` -/
def Dge (d : Nat) : E := maxL ((List.range' d (10 - d)).map fun j => .min (Pge j) (Qle (j - d)))

/-- `[R_0..R_9, k, alive] ↦ [R_0..R_9, k, D_1]` -/
def layerA : List E := (List.range 11).map .inp ++ [Dge 1]

/-- `[R_0..R_9, k, D_1] ↦ [D_1..D_9, n, k]` -/
def layerB : List E := [.inp 11] ++ (List.range' 2 8).map Dge ++ [Qle 9, .inp 10]

def Dn (d : Nat) : E := .inp (d - 1)
/-- number of pairs with difference exactly `d` (`1 ≤ d ≤ 9`) -/
def cE (d : Nat) : E := if d = 9 then Dn 9 else .sub (Dn d) (Dn (d + 1))

def sE : E := iteChain ((List.range' 1 9).map fun d => (cE d, (d : Int)))
def tE : E := iteChain ((List.range' 1 9).reverse.map fun d => (Dn d, (d : Int)))
def aliveE : E :=
  .ite (Dn 1) (.ite (Dn 2) (.const 1) (.ite (.sub (Dn 1) (.const 1)) (.const 1) (.const 0)))
    (.const 0)

/-- `[D_1..D_9, n, k] ↦ [D_1..D_9, n, k, s, t, alive]` -/
def layerC : List E := (List.range 11).map .inp ++ [sE, tE, aliveE]

/-- indicator of `x = j` -/
def ind (x : E) (j : Int) : E :=
  .ite (.add (.sub x (.const j)) (.const 1))
    (.ite (.add (.sub (.const j) x) (.const 1)) (.const 1) (.const 0)) (.const 0)

def sI : E := .inp 11
def tI : E := .inp 12

def Rnew (j : Nat) : E :=
  if j = 0 then .sub (.add (cE 9) (ind sI 1)) (ind tI 9)
  else if j = 9 then
    .add (.sub (.add (cE 9) (.sub (.inp 9) (.add (Dn 1) (Dn 1)))) (ind sI 9)) (ind tI 1)
  else
    .add (.sub (.add (.sub (.add (cE j) (cE (9 - j))) (ind sI j)) (ind sI (j + 1)))
      (ind tI (9 - j))) (ind tI (10 - j))

/-- `[D_1..D_9, n, k, s, t, alive] ↦ [R'_0..R'_9, k, alive]` -/
def layerD : List E := (List.range 10).map Rnew ++ [.inp 10, .inp 13]

def runL (l : List E) (v : List Int) : List Int := l.map (·.eval v)

/-- One Kaprekar step on the state vector. -/
def stepV (v : List Int) : List Int := runL layerD (runL layerC (runL layerB (runL layerA v)))

/-- Number of zero differences when pairing the digits of `v`. -/
def kappa (v : List Int) : Int := nthI (runL layerA v) 10 - nthI (runL layerA v) 11

/-! ## Checker -/

def entails (Γ : Ctx) (g : Form) : Bool := refute Γ (g.neg.addc (-1))

def assumeL : List Form → Ctx → (Ctx → Bool) → Bool
  | [], Γ, k => k Γ
  | g :: gs, Γ, k => split Γ g fun Γ1 => assumeL gs Γ1 k

/-- One symbolic step; assumes `kappa ≥ c0` and `alive ≥ 1`. -/
def stage (v : List Form) (c0 : Form) (Γ : Ctx) (k : Ctx → List Form → Bool) : Bool :=
  symL v layerA Γ fun Γ1 va =>
    split Γ1 (((nth va 10).sub (nth va 11)).sub c0) fun Γ2 =>
      symL va layerB Γ2 fun Γ3 vb =>
        symL vb layerC Γ3 fun Γ4 vc =>
          split Γ4 ((nth vc 13).addc (-1)) fun Γ5 =>
            symL vc layerD Γ5 k

def eqE (a b : Nat) (c : Int) : List E :=   -- inp a = inp b + c
  [.sub (.inp a) (.add (.inp b) (.const c)), .sub (.add (.inp b) (.const c)) (.inp a)]
def geE (a : Nat) (c : Int) : List E := [.sub (.inp a) (.const c)]   -- inp a ≥ c
def eqC (a : Nat) (c : Int) : List E := [.sub (.inp a) (.const c), .sub (.const c) (.inp a)]

/-- inputs: `v0 ++ v1` (the first state at 0..11, the second at 12..23) -/
def condFixed : List E := (List.range 10).flatMap fun j => eqE (12 + j) j 0
def mE : E := .sub (.inp 9) (.inp 0)
def condX : List E :=
  eqE 1 8 0 ++ eqE 2 7 0 ++ eqE 3 6 0 ++ eqE 4 5 0 ++ geE 0 1 ++ [mE,
    .sub (.inp 1) (.add mE (.const 1)), .sub (.inp 2) (.add mE (.const 1)),
    .sub (.inp 4) (.add mE (.const 1)), .sub (.inp 3) mE]
def condYA : List E :=
  eqC 0 0 ++ eqC 1 0 ++ eqC 9 0 ++ eqC 8 1 ++ eqE 4 5 0 ++ geE 4 1 ++ eqE 6 3 1 ++ geE 3 1 ++
    eqE 2 7 2
def condYB : List E :=
  eqC 0 1 ++ eqC 2 0 ++ eqC 7 0 ++ eqC 9 0 ++ eqE 8 1 1 ++ eqE 6 3 1 ++ geE 3 1 ++ eqE 4 5 1 ++
    geE 5 1
def condYC : List E :=
  eqC 0 1 ++ eqC 4 0 ++ eqC 5 0 ++ eqC 9 0 ++ eqE 8 1 2 ++ eqE 2 7 1 ++ geE 7 1 ++ eqE 3 6 0 ++
    geE 3 1
def goalConds : List (List E) := [condFixed, condX, condYA, condYB, condYC]

def goal (Γ : Ctx) (v0 v1 : List Form) : Bool :=
  goalConds.any fun cs => symL (v0 ++ v1) cs Γ fun Γ' fs => fs.all (entails Γ')

def var (i : Nat) : Form :=
  match i with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 1, 0⟩

/-- correction to digit `j` for labels `(s, t)` -/
def corr (s t j : Nat) : Int :=
  (if j = s then -1 else 0) + (if j + 1 = s then 1 else 0) + (if j + t = 9 then -1 else 0) +
    (if j + t = 10 then 1 else 0)

/-- Digit counts of a general image: variables `w, c0, u1, u2, u3, u4`. -/
def initR (eps : Int) (s t j : Nat) : Form :=
  let base : Form :=
    if j = 0 then var 0
    else if j = 9 then (var 0).add ((var 1).add ((var 1).addc eps))
    else if j ≤ 4 then var (j + 1) else var (10 - j)
  base.addc (corr s t j)

def initK : Form := (var 0).add ((var 1).add ((var 2).add ((var 3).add ((var 4).add (var 5)))))

def initState (eps : Int) (s t : Nat) : List Form :=
  (List.range 10).map (initR eps s t) ++ [initK, Form.const 1]

def eqForms : List Form → List Form → List Form
  | a :: as, b :: bs => a.sub b :: b.sub a :: eqForms as bs
  | _, _ => []

def checkLabel (eps : Int) (s t : Nat) : Bool :=
  let v0 := initState eps s t
  assumeL (v0.take 10) [] fun Γ0 =>
    stage v0 (var 1) Γ0 fun Γ1 v1 =>
      stage v1 (var 1) Γ1 fun Γ2 v2 =>
        stage v2 (var 1) Γ2 fun Γ3 v3 =>
          assumeL (eqForms (v3.take 10) (v0.take 10)) Γ3 fun Γ4 => goal Γ4 v0 v1

/-- the `alive` flag computed by the first three layers -/
def aliveV (v : List Int) : Int := nthI (runL layerC (runL layerB (runL layerA v))) 13

/-- The conclusion of the case analysis: one of the listed families of conditions holds. -/
def GoalI (vals : List Int) : Prop := ∃ cs ∈ goalConds, ∀ e ∈ cs, 0 ≤ e.eval vals

end PL
