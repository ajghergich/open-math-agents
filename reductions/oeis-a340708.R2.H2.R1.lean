import OMAReductions.R_oeis_a340708_R2

/-!
OEIS A340708, step H2 of oeis-a340708.R2 (tree-count bounds for 34 degree lists), split by size of
the search: the largest class alone, and the other 33.

A graph is given by symmetric multiplicities `w` on a vertex set `A`.  Degree lists are written as
decimal numbers: `Nat.digits 10 n` is the list of degrees.  The determinant is the grounded
Laplacian determinant, which counts spanning trees (matrix-tree theorem).

H1  Every simple graph with degrees 3,3,3,3,3,3,4,4,4,4,4 has at most 21952 spanning trees.
H2  The same for 33 further degree lists, each with its own bound.
-/

namespace OMA.R_oeis_a340708_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → g ∈ A → ∀ p ∈ ([(44444333333, 21952)] : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → Matrix.det (fun a b : V => if a ∈ A.erase g ∧ b ∈ A.erase g then (if a = b then ((∑ c ∈ A.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ)) else if a = b then 1 else 0) ≤ (p.2 : ℤ)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → g ∈ A → ∀ p ∈ ([(43333333333, 6020), (433333333, 1200), (44433333333, 11760), (633333333, 1728), (5443333333, 6552), (543333333, 2016), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (55333333, 1080), (544433333, 3765), (54433333, 1215), (74433333, 1568), (65433333, 1782), (44443333, 1280), (444443333, 4032), (644443333, 6000), (55443333, 2025), (6443333, 585), (544444333, 6776), (54444333, 2112), (74444333, 2800), (5444333, 657), (65444333, 3096), (6544333, 960), (444433, 225), (4444444433, 22720), (64444433, 3256), (55444433, 3480), (6444433, 1024), (65544433, 5088), (6544443, 1648)] : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → Matrix.det (fun a b : V => if a ∈ A.erase g ∧ b ∈ A.erase g then (if a = b then ((∑ c ∈ A.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ)) else if a = b then 1 else 0) ≤ (p.2 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a340708_R2.H2 :=
  fun h1 h2 V _ _ w A g hw hs hg p hp hd =>
    (List.mem_append.mp hp).elim (fun hp => h1 V w A g hw hs hg p hp hd)
      (fun hp => h2 V w A g hw hs hg p hp hd)

end OMA.R_oeis_a340708_R2_H2_R1
