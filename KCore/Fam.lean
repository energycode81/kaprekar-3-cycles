import KCore.Defs

/-! # Checker for "one step maps this family onto that family" -/

namespace PL

def idx10 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- `true` only if, for all nonnegative values of the variables, the state `v` is alive and its
first ten entries after one step are those of `exp`. -/
def checkStep (v exp : List Form) : Bool :=
  symL v layerA [] fun Γ1 va =>
    symL va layerB Γ1 fun Γ2 vb =>
      symL vb layerC Γ2 fun Γ3 vc =>
        symL vc layerD Γ3 fun Γ4 vd =>
          entails Γ4 ((nth vc 13).addc (-1)) &&
            idx10.all fun j =>
              entails Γ4 ((nth vd j).sub (nth exp j)) && entails Γ4 ((nth exp j).sub (nth vd j))

/-! Family X with parity `eps`: variables `x0..x5 ≥ 0`,
`w = 1 + x0`, `m = 2 x1 + eps`, `a = m + 1 + x2`, `b = m + 1 + x3`, `c = m + x4`, `e = m + 1 + x5`. -/
def fW : Form := ⟨1, 0, 0, 0, 0, 0, 1⟩
def fA (eps : Int) : Form := ⟨0, 2, 1, 0, 0, 0, eps + 1⟩
def fB (eps : Int) : Form := ⟨0, 2, 0, 1, 0, 0, eps + 1⟩
def fC (eps : Int) : Form := ⟨0, 2, 0, 0, 1, 0, eps⟩
def fE (eps : Int) : Form := ⟨0, 2, 0, 0, 0, 1, eps + 1⟩
def fWM (eps : Int) : Form := ⟨1, 2, 0, 0, 0, 0, eps + 1⟩
def fK (eps : Int) : Form := ⟨1, 9, 1, 1, 1, 1, 4 + 4 * eps⟩

def famX (eps : Int) : List Form :=
  [fW, fA eps, fB eps, fC eps, fE eps, fE eps, fC eps, fB eps, fA eps, fWM eps, fK eps,
    Form.const 1]
def famX' (eps : Int) : List Form :=
  [fW, fE eps, fA eps, fC eps, fB eps, fB eps, fC eps, fA eps, fE eps, fWM eps]

/-! Families Y: `a = 1 + x0`, `b = 1 + x1`, `g = x2`. -/
def yA : Form := ⟨1, 0, 0, 0, 0, 0, 1⟩
def yA1 : Form := ⟨1, 0, 0, 0, 0, 0, 2⟩
def yB : Form := ⟨0, 1, 0, 0, 0, 0, 1⟩
def yBm : Form := ⟨0, 1, 0, 0, 0, 0, 0⟩
def yB1 : Form := ⟨0, 1, 0, 0, 0, 0, 2⟩
def yG : Form := ⟨0, 0, 1, 0, 0, 0, 0⟩
def yG1 : Form := ⟨0, 0, 1, 0, 0, 0, 1⟩
def yG2 : Form := ⟨0, 0, 1, 0, 0, 0, 2⟩
def yK : Form := ⟨1, 1, 1, 0, 0, 0, 4⟩
def c0 : Form := Form.const 0
def c1 : Form := Form.const 1

def famYA : List Form := [c0, c0, yG2, yA, yB, yB, yA1, yG, c1, c0, yK, c1]
def famYB : List Form := [c1, yBm, c0, yA, yG2, yG1, yA1, c0, yB, c0, yK, c1]
def famYC : List Form := [c1, yG, yB1, yA, c0, c0, yA, yB, yG2, c0, yK, c1]

end PL
