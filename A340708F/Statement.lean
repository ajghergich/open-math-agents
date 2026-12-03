import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Bounds.Basic

/-!
# OEIS A340708

[Source](https://oeis.org/A340708). The class of networks is defined in
[OEIS A337517](https://oeis.org/A337517).

Each network has exactly `n` unit resistors. It is represented by an edge list, so parallel
resistors are allowed. Each edge must be on a simple path between the two terminals.
The terminals are driven by a unit current and the resistance is their voltage difference.
The conjectured maximum reduced denominators for 19 and 20 resistors are 22233 and 39918.
-/

namespace OMA.S_oeis_a340708

abbrev Vertex (n : ℕ) := Fin (2 * n)
abbrev Resistors (n : ℕ) := Fin n → Vertex n × Vertex n

/-- Resistor `e` occurs on a simple path from terminal `s` to terminal `t`. -/
def OnTerminalPath {n : ℕ} (edges : Resistors n) (s t : Vertex n) (e : Fin n) : Prop :=
  ∃ len : ℕ, ∃ vertices : Fin (len + 1) → Vertex n, ∃ path : Fin len → Fin n,
    vertices 0 = s ∧ vertices (Fin.last len) = t ∧ Function.Injective vertices ∧
      (∀ j : Fin len,
        edges (path j) = (vertices j.castSucc, vertices j.succ) ∨
        edges (path j) = (vertices j.succ, vertices j.castSucc)) ∧
      ∃ j : Fin len, path j = e

/-- A voltage solution with unit current injected at `s` and withdrawn at `t`. -/
def IsResistance (n : ℕ) (r : ℚ) : Prop :=
  ∃ edges : Resistors n, ∃ s t : Vertex n, s ≠ t ∧
    (∀ e : Fin n, OnTerminalPath edges s t e) ∧
    ∃ voltage : Vertex n → ℚ, r = voltage s - voltage t ∧
      ∀ v : Vertex n,
        (∑ e : Fin n,
          ((if (edges e).1 = v then voltage v - voltage (edges e).2 else 0) +
          (if (edges e).2 = v then voltage v - voltage (edges e).1 else 0))) =
          (if v = s then 1 else if v = t then -1 else 0)

/-- The set of reduced denominators obtainable with exactly `n` unit resistors. -/
def Denominators (n : ℕ) : Set ℕ := {d | ∃ r : ℚ, IsResistance n r ∧ r.den = d}

end OMA.S_oeis_a340708
