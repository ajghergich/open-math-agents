import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Connectivity correlation for the random-cluster model

This is the finite simple graph case of Conjecture 6.3 of Çiçeksiz and Ravichandran.
https://arxiv.org/html/2610.00549v1#S6.Thmthm3

Left to Solve problem page
https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation

Formalized by @ajghergich.
-/

open scoped BigOperators

namespace OMA.Physics.random_cluster_connectivity_positive_correlation

variable {V : Type*}

/-- Keep all vertices of `V` and use the edges in `A`. -/
def spanningGraph (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- Count the equivalence classes of reachability, including isolated vertices. -/
noncomputable def componentCount [Finite V] (A : Finset (Sym2 V)) : ℕ :=
  Nat.card (spanningGraph A).ConnectedComponent

/-- The unnormalized weight of an edge configuration. -/
noncomputable def weight [Finite V] (q : ℝ) (z : Sym2 V → ℝ) (A : Finset (Sym2 V)) : ℝ :=
  q ^ componentCount A * ∏ e ∈ A, z e

/-- Sum weights over the configurations in an event on the edge set of `G`. -/
noncomputable def partitionSum [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (event : Finset (Sym2 V) → Prop) : ℝ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset.filter event, weight q z A

/-- The event that `a` and `b` lie in the same component of the configuration. -/
def connectivityEvent (a b : V) (A : Finset (Sym2 V)) : Prop :=
  (spanningGraph A).Reachable a b

/-- The correlation inequality with the common normalization cleared. -/
def CorrelationInequality [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (a b c d : V) : Prop :=
  partitionSum G q z (connectivityEvent a b) * partitionSum G q z (connectivityEvent c d) ≤
    partitionSum G q z (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) *
      partitionSum G q z (fun _ => True)

theorem main [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    CorrelationInequality G q z a b c d := by
  sorry

end OMA.Physics.random_cluster_connectivity_positive_correlation
