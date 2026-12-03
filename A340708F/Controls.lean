/-
Controls: the same checker definitions accept true data and reject deliberately broken data.
Every line is decided by the kernel.
-/
import A340708F.DPDefs
import A340708F.Gen.CtlK4

namespace A340708F.Controls

open A340708F.DP A340708F.Enum

/-! ### Degree-sequence recursion on a hand-made table
Entries: two vertices joined by an edge `[1,1]`, a double edge `[2,2]`, the path `[1,1,2]`,
the triangle `[2,2,2]` (3 spanning trees). -/

def good : Tab :=
  Tab.node (Tab.node Tab.leaf 130 [1, 1] 1 1 false Tab.leaf) 195 [2, 2] 0 3 false
    (Tab.node Tab.leaf 12418 [1, 1, 2] 1 1 false (Tab.node Tab.leaf 12483 [2, 2, 2] 3 2 false Tab.leaf))

example : Tab.all (chkE good []) good = true := by decide +kernel

example : getS good [2, 2, 2] = some 3 := by decide +kernel

example : getM good [2, 2] = some 2 := by decide +kernel

/-- Broken: the triangle's bound lowered from 3 to 2. -/
def badTriangle : Tab :=
  Tab.node (Tab.node Tab.leaf 130 [1, 1] 1 1 false Tab.leaf) 195 [2, 2] 0 3 false
    (Tab.node Tab.leaf 12418 [1, 1, 2] 1 1 false (Tab.node Tab.leaf 12483 [2, 2, 2] 2 2 false Tab.leaf))

example : Tab.all (chkE badTriangle []) badTriangle = false := by decide +kernel

/-- Broken: the double edge's bound lowered from 2 to 1. -/
def badDouble : Tab :=
  Tab.node (Tab.node Tab.leaf 130 [1, 1] 1 1 false Tab.leaf) 195 [2, 2] 0 2 false
    (Tab.node Tab.leaf 12418 [1, 1, 2] 1 1 false (Tab.node Tab.leaf 12483 [2, 2, 2] 3 2 false Tab.leaf))

example : Tab.all (chkE badDouble []) badDouble = false := by decide +kernel

/-- Broken: an entry marked as enumerated that is not in the list of enumerated classes. -/
def badOracle : Tab :=
  Tab.node (Tab.node Tab.leaf 130 [1, 1] 1 1 false Tab.leaf) 195 [2, 2] 0 3 false
    (Tab.node Tab.leaf 12418 [1, 1, 2] 1 1 false (Tab.node Tab.leaf 12483 [2, 2, 2] 3 2 true Tab.leaf))

example : Tab.all (chkE badOracle []) badOracle = false := by decide +kernel

example : Tab.all (chkE badOracle [([2, 2, 2], 3)]) badOracle = true := by decide +kernel

/-- A missing entry makes the check fail instead of defaulting to a bound. -/
def missing : Tab :=
  Tab.node (Tab.node Tab.leaf 130 [1, 1] 1 1 false Tab.leaf) 195 [2, 2] 0 3 false
    (Tab.node Tab.leaf 12483 [2, 2, 2] 3 2 false Tab.leaf)

example : Tab.all (chkE missing []) missing = false := by decide +kernel

example : uOK [1, 1, 2, 3, 5] = true := by decide +kernel

example : uOK [1, 1, 2, 2, 5] = false := by decide +kernel

example : parts 14 3 12 = [[3, 3, 3, 3], [3, 3, 6], [3, 4, 5], [3, 9], [4, 4, 4], [4, 8], [5, 7], [6, 6], [12]] := by
  decide +kernel

/-! ### Certified search on the complete graph `K4` (16 spanning trees, edge resistance 1/2) -/

example : chk CtlK4.cls 16 [] CtlK4.ch0 = true := by decide +kernel

/-- Broken: bound 15 with no exception listed. -/
example : chk CtlK4.cls 15 [] CtlK4.ch0 = false := by decide +kernel

example : tauLe CtlK4.cls 16 CtlK4.exc0 = true := by decide +kernel

example : tauLe CtlK4.cls 15 CtlK4.exc0 = false := by decide +kernel

example : excOK CtlK4.cls 2 CtlK4.exc0 CtlK4.excCert0 = true := by decide +kernel

/-- Broken: denominator threshold 1 (the true reduced denominator is 2). -/
example : excOK CtlK4.cls 1 CtlK4.exc0 CtlK4.excCert0 = false := by decide +kernel

/-- Broken: one potential changed. -/
example : excOK CtlK4.cls 16 CtlK4.exc0 ((16, 2, [9, 1, 4, 4]) :: CtlK4.excCert0.tail) = false := by
  decide +kernel

/-- Broken: the roots do not cover the whole code range. -/
example : tiles CtlK4.cls.P [(1, 0, 0, 1)] 0 = false := by decide +kernel

end A340708F.Controls
