import OMAStatements.S_oeis_a340708

/-!
OEIS A340708: the largest reduced denominators for 19 and 20 unit resistors are 22233 and 39918.
The proof is split into the two attaining networks, two finite searches, and the argument that
turns the search results into the upper bounds.

A graph is given by symmetric multiplicities `w` on a vertex set `A`.  Degree lists are written as
decimal numbers: `Nat.digits 10 n` is the list of degrees.  The determinant is the grounded
Laplacian determinant, which counts spanning trees (matrix-tree theorem).

H1  Both values are attained.  (Explicit networks were given by Air-crypto in pull request 175551.)
H2  Tree-count bounds for 34 degree lists: every simple graph with that degree list has at most the
    stated number of spanning trees.
H3  In a connected simple graph of unit resistors with degrees 3,3,4,4,4,4,4,4,4,4 every resistance
    between two nodes has reduced denominator at most 22233; with degrees 4 (ten times) or
    3,3,3,3,4,4,4,4,4,4,4 at most 39918.
H4  H2 and H3 imply both upper bounds.  (Networks become multigraphs; the reduced denominator
    divides the tree count; deletion and contraction bound the tree count of every other graph.)
-/

namespace OMA.R_oeis_a340708_R2

def H1 : Prop :=
  22233 ∈ OMA.S_oeis_a340708.Denominators 19 ∧ 39918 ∈ OMA.S_oeis_a340708.Denominators 20

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → g ∈ A → ∀ p ∈ ([(44444333333, 21952)] ++ [(43333333333, 6020), (433333333, 1200), (44433333333, 11760), (633333333, 1728), (5443333333, 6552), (543333333, 2016), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (55333333, 1080), (544433333, 3765), (54433333, 1215), (74433333, 1568), (65433333, 1782), (44443333, 1280), (444443333, 4032), (644443333, 6000), (55443333, 2025), (6443333, 585), (544444333, 6776), (54444333, 2112), (74444333, 2800), (5444333, 657), (65444333, 3096), (6544333, 960), (444433, 225), (4444444433, 22720), (64444433, 3256), (55444433, 3480), (6444433, 1024), (65544433, 5088), (6544443, 1648)] : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → Matrix.det (fun a b : V => if a ∈ A.erase g ∧ b ∈ A.erase g then (if a = b then ((∑ c ∈ A.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ)) else if a = b then 1 else 0) ≤ (p.2 : ℤ)

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → s ∈ A → t ∈ A → s ≠ t → (∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ 0 < w x y) a b) → (∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A, (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)) → ∀ p ∈ ([(4444444433, 22233), (4444444444, 39918), (44444443333, 39918)] : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → r.den ≤ p.2

def H4 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → g ∈ A → ∀ p ∈ ([(44444333333, 21952)] ++ [(43333333333, 6020), (433333333, 1200), (44433333333, 11760), (633333333, 1728), (5443333333, 6552), (543333333, 2016), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (55333333, 1080), (544433333, 3765), (54433333, 1215), (74433333, 1568), (65433333, 1782), (44443333, 1280), (444443333, 4032), (644443333, 6000), (55443333, 2025), (6443333, 585), (544444333, 6776), (54444333, 2112), (74444333, 2800), (5444333, 657), (65444333, 3096), (6544333, 960), (444433, 225), (4444444433, 22720), (64444433, 3256), (55444433, 3480), (6444433, 1024), (65544433, 5088), (6544443, 1648)] : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → Matrix.det (fun a b : V => if a ∈ A.erase g ∧ b ∈ A.erase g then (if a = b then ((∑ c ∈ A.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ)) else if a = b then 1 else 0) ≤ (p.2 : ℤ)) → (∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → s ∈ A → t ∈ A → s ≠ t → (∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ 0 < w x y) a b) → (∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A, (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)) → ∀ p ∈ ([(4444444433, 22233), (4444444444, 39918), (44444443333, 39918)] : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → r.den ≤ p.2) → (∀ d ∈ OMA.S_oeis_a340708.Denominators 19, d ≤ 22233) ∧ (∀ d ∈ OMA.S_oeis_a340708.Denominators 20, d ≤ 39918)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a340708.main :=
  fun h1 h2 h3 h4 =>
    ⟨⟨h1.1, fun d hd => (h4 h2 h3).1 d hd⟩, ⟨h1.2, fun d hd => (h4 h2 h3).2 d hd⟩⟩

end OMA.R_oeis_a340708_R2
