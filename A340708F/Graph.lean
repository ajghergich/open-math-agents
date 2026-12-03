/-
Tree counts of multigraphs as determinants, on a fixed ambient vertex type.

A multigraph is a vertex set `A : Finset V` and symmetric multiplicities `w : V → V → ℕ`
(the diagonal is ignored). `tau w A g` is the determinant of the Laplacian of the graph on `A`
with the row and column of the ground vertex `g` replaced by a unit vector, written as a matrix
on the whole type `V` that is the identity outside `A.erase g`.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree of `a` inside `A` (loops ignored). -/
def deg (w : V → V → ℕ) (A : Finset V) (a : V) : ℕ := ∑ c ∈ A.erase a, w a c

/-- Laplacian of the graph on `A` restricted to `S`; identity outside `S`. -/
def gmat (w : V → V → ℕ) (A S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then (if a = b then (deg w A a : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

/-- Grounded Laplacian determinant (the number of spanning trees). -/
def tau (w : V → V → ℕ) (A : Finset V) (g : V) : ℤ := (gmat w A (A.erase g)).det

/-- Symmetric multiplicities. -/
def Symm (w : V → V → ℕ) : Prop := ∀ a b, w a b = w b a

/-! ### Two determinant lemmas -/

/-- If row `y` is the unit vector `e_y`, the determinant does not depend on the other entries of
column `y`. -/
theorem det_eq_of_unit_row {M M' : Matrix V V ℤ} (y : V)
    (hy : ∀ b, M y b = if b = y then 1 else 0) (hy' : ∀ b, M' y b = if b = y then 1 else 0)
    (h : ∀ a b, b ≠ y → M a b = M' a b) : M.det = M'.det := by
  have key : ∀ N : Matrix V V ℤ, (∀ b, N y b = if b = y then 1 else 0) →
      N.det = (Matrix.of fun a b => if b = y then (if a = y then (1 : ℤ) else 0) else N a b).det := by
    intro N hN
    refine det_eq_of_forall_row_eq_smul_add_const (fun a => if a = y then 0 else N a y) y
      (by simp) ?_
    intro a b
    by_cases hay : a = y
    · subst hay
      by_cases hb : b = a
      · subst hb; simp [hN]
      · simp [hN, hb]
    · by_cases hb : b = y
      · subst hb; simp [hay]
      · simp [hay, hb, hN]
  rw [key M hy, key M' hy']
  congr 1
  ext a b
  by_cases hb : b = y
  · simp [hb]
  · simp [hb, h a b hb]

/-- Adding a unit vector to row `y`. -/
theorem det_row_add_unit (M : Matrix V V ℤ) (y : V) :
    (M.updateRow y (M y + Pi.single y 1)).det = M.det + (M.updateRow y (Pi.single y 1)).det := by
  rw [det_updateRow_add, updateRow_eq_self]

/-! ### Basic facts about `gmat` -/

theorem gmat_row_not_mem {w : V → V → ℕ} {A S : Finset V} {a : V} (ha : a ∉ S) (b : V) :
    gmat w A S a b = if b = a then 1 else 0 := by
  unfold gmat
  simp only [ha, false_and, if_false]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem tau_eq_one_of_erase_empty (w : V → V → ℕ) (A : Finset V) (g : V) (h : A.erase g = ∅) :
    tau w A g = 1 := by
  unfold tau
  have : gmat w A (A.erase g) = 1 := by
    ext a b
    rw [gmat_row_not_mem (by simp [h])]
    by_cases hab : b = a
    · subst hab; simp
    · simp [hab, Ne.symm hab, Matrix.one_apply]
  rw [this, det_one]

/-- A vertex other than the ground with no edges gives tree count zero. -/
theorem tau_eq_zero_of_isolated {w : V → V → ℕ} {A : Finset V} {g y : V} (hy : y ∈ A) (hyg : y ≠ g)
    (h : ∀ b ∈ A, b ≠ y → w y b = 0) : tau w A g = 0 := by
  unfold tau
  refine det_eq_zero_of_row_eq_zero y ?_
  intro b
  unfold gmat
  have hyS : y ∈ A.erase g := Finset.mem_erase.mpr ⟨hyg, hy⟩
  by_cases hb : b ∈ A.erase g
  · simp only [hyS, hb, and_self, if_true]
    by_cases hyb : y = b
    · subst hyb
      simp only [if_true]
      have : deg w A y = 0 := by
        unfold deg
        refine Finset.sum_eq_zero ?_
        intro c hc
        exact h c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
      simp [this]
    · simp only [hyb, if_false]
      have := h b (Finset.mem_of_mem_erase hb) (Ne.symm hyb)
      simp [this]
  · have hyb : y ≠ b := fun e => hb (e ▸ hyS)
    simp [hb, hyb]

/-! ### Deletion and contraction -/

/-- Remove one copy of the edge `y u`. -/
def dec (w : V → V → ℕ) (y u : V) : V → V → ℕ :=
  fun a b => if (a = y ∧ b = u) ∨ (a = u ∧ b = y) then w a b - 1 else w a b

/-- Move the edges of `y` onto `u` (contraction of `y` into `u`, to be used on `A.erase y`). -/
def move (w : V → V → ℕ) (y u : V) : V → V → ℕ :=
  fun a b => if a = u then w u b + w y b else if b = u then w a u + w a y else w a b

theorem dec_symm {w : V → V → ℕ} (hw : Symm w) (y u : V) : Symm (dec w y u) := by
  intro a b
  unfold dec
  by_cases h1 : (a = y ∧ b = u) ∨ (a = u ∧ b = y)
  · have h2 : (b = y ∧ a = u) ∨ (b = u ∧ a = y) := by tauto
    simp [h1, h2, hw a b]
  · have h2 : ¬((b = y ∧ a = u) ∨ (b = u ∧ a = y)) := by tauto
    simp [h1, h2, hw a b]

theorem move_symm {w : V → V → ℕ} (hw : Symm w) (y u : V) : Symm (move w y u) := by
  intro a b
  unfold move
  by_cases ha : a = u <;> by_cases hb : b = u
  · subst ha; subst hb; rfl
  · simp [ha, hb, hw u b, hw y b]
  · simp [ha, hb, hw a u, hw a y]
  · simp [ha, hb, hw a b]

theorem deg_dec_of_ne {w : V → V → ℕ} {A : Finset V} {y u a : V} (hay : a ≠ y) (hau : a ≠ u) :
    deg (dec w y u) A a = deg w A a := by
  unfold deg dec
  refine Finset.sum_congr rfl ?_
  intro c _
  simp [hay, hau]

theorem deg_dec_self {w : V → V → ℕ} {A : Finset V} {y u : V} (hu : u ∈ A) (hyu : y ≠ u)
    (hpos : 1 ≤ w y u) : deg (dec w y u) A y + 1 = deg w A y := by
  unfold deg
  have hmem : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have h1 : dec w y u y u = w y u - 1 := by simp [dec]
  have h2 : ∑ c ∈ (A.erase y).erase u, dec w y u y c = ∑ c ∈ (A.erase y).erase u, w y c := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcu : c ≠ u := Finset.ne_of_mem_erase hc
    simp [dec, hcu, hyu]
  rw [h1, h2]
  omega

theorem deg_move {w : V → V → ℕ} {A : Finset V} {y u a : V} (hu : u ∈ A) (hyu : y ≠ u)
    (hay : a ≠ y) (hau : a ≠ u) (hy : y ∈ A) :
    deg (move w y u) (A.erase y) a = deg w A a := by
  unfold deg
  have hu1 : u ∈ (A.erase y).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hau, Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩⟩
  have hy2 : y ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hay, hy⟩
  have hu2 : u ∈ (A.erase a).erase y :=
    Finset.mem_erase.mpr ⟨Ne.symm hyu, Finset.mem_erase.mpr ⟨Ne.symm hau, hu⟩⟩
  rw [← Finset.add_sum_erase _ _ hu1, ← Finset.add_sum_erase _ _ hy2, ← Finset.add_sum_erase _ _ hu2]
  have e1 : move w y u a u = w a u + w a y := by simp [move, hau]
  have e2 : ((A.erase y).erase a).erase u = ((A.erase a).erase y).erase u := by
    ext x; simp only [Finset.mem_erase]; tauto
  have e3 : ∑ c ∈ ((A.erase a).erase y).erase u, move w y u a c =
      ∑ c ∈ ((A.erase a).erase y).erase u, w a c := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcu : c ≠ u := Finset.ne_of_mem_erase hc
    simp [move, hau, hcu]
  rw [e1, e2, e3]
  ring

/-- Deletion–contraction for an edge `y u`, with ground `u`. -/
theorem tau_dc {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A) (hyu : y ≠ u)
    (hpos : 1 ≤ w y u) :
    tau w A u = tau (dec w y u) A u + tau (move w y u) (A.erase y) u := by
  unfold tau
  set S := A.erase u with hS
  have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyu, hy⟩
  set M₁ := gmat (dec w y u) A S with hM₁
  have hM : gmat w A S = M₁.updateRow y (M₁ y + Pi.single y 1) := by
    ext a b
    by_cases hay : a = y
    · subst hay
      rw [updateRow_self]
      simp only [Pi.add_apply, hM₁]
      unfold gmat
      by_cases hb : b ∈ S
      · simp only [hyS, hb, and_self, if_true]
        by_cases hab : a = b
        · subst hab
          have := deg_dec_self (w := w) (A := A) hu hyu hpos
          simp only [if_true, Pi.single_eq_same]
          rw [← this]; push_cast; ring
        · have hbu : b ≠ u := Finset.ne_of_mem_erase hb
          simp [hab, Ne.symm hab, dec, hbu, hyu]
      · have hab : a ≠ b := fun e => hb (e ▸ hyS)
        simp [hb, hab, Ne.symm hab]
    · rw [updateRow_ne hay]
      simp only [hM₁]
      unfold gmat
      by_cases hab' : a ∈ S ∧ b ∈ S
      · have hau : a ≠ u := Finset.ne_of_mem_erase hab'.1
        simp only [hab', and_self, if_true]
        by_cases hab : a = b
        · simp [hab, deg_dec_of_ne (w := w) (A := A) (y := y) (u := u) (hab ▸ hay) (hab ▸ hau)]
        · simp [hab, dec, hay, hau]
      · simp [hab']
  rw [hM, det_row_add_unit]
  congr 1
  refine det_eq_of_unit_row y ?_ ?_ ?_
  · intro b
    rw [updateRow_self]
    by_cases hb : b = y
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro a b hby
    by_cases hay : a = y
    · subst hay
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hby, Pi.single_apply]
    · rw [updateRow_ne hay]
      simp only [hM₁]
      have hSS : (A.erase y).erase u = S.erase y := by
        rw [hS, Finset.erase_right_comm]
      rw [hSS]
      unfold gmat
      by_cases haS : a ∈ S
      · have hau : a ≠ u := Finset.ne_of_mem_erase haS
        have haA : a ∈ A := Finset.mem_of_mem_erase haS
        have haS' : a ∈ S.erase y := Finset.mem_erase.mpr ⟨hay, haS⟩
        by_cases hbS : b ∈ S
        · have hbS' : b ∈ S.erase y := Finset.mem_erase.mpr ⟨hby, hbS⟩
          have hbu : b ≠ u := Finset.ne_of_mem_erase hbS
          simp only [haS, hbS, haS', hbS', and_self, if_true]
          by_cases hab : a = b
          · simp [hab, deg_dec_of_ne (w := w) (A := A) (y := y) (u := u) (hab ▸ hay) (hab ▸ hau),
              deg_move (w := w) hu hyu (hab ▸ hay) (hab ▸ hau) hy]
          · simp [hab, dec, move, hay, hau, hbu]
        · have hbS' : b ∉ S.erase y := fun h => hbS (Finset.mem_of_mem_erase h)
          simp [hbS, hbS']
      · have haS' : a ∉ S.erase y := fun h => haS (Finset.mem_of_mem_erase h)
        simp [haS, haS']

/-! ### Independence of the ground vertex -/

theorem gmat_full_symm {w : V → V → ℕ} (hw : Symm w) (A : Finset V) :
    (gmat w A A)ᵀ = gmat w A A := by
  ext a b
  simp only [transpose_apply]
  unfold gmat
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases h : a ∈ A ∧ b ∈ A
    · have h' : b ∈ A ∧ a ∈ A := ⟨h.2, h.1⟩
      simp [h, h', hab, hba, hw b a]
    · have h' : ¬(b ∈ A ∧ a ∈ A) := fun x => h ⟨x.2, x.1⟩
      simp [h, h', hab, hba]

theorem gmat_full_mulVec {w : V → V → ℕ} (A : Finset V) :
    (gmat w A A) *ᵥ (fun a => if a ∈ A then (1 : ℤ) else 0) = 0 := by
  ext a
  simp only [mulVec, dotProduct, Pi.zero_apply]
  by_cases ha : a ∈ A
  · have h1 : ∑ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) = ∑ b ∈ A, gmat w A A a b := by
      have e : ∀ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) =
          if b ∈ A then gmat w A A a b else 0 := by
        intro b; split_ifs <;> simp
      simp_rw [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.add_sum_erase _ _ ha]
    have h2 : gmat w A A a a = (deg w A a : ℤ) := by simp [gmat, ha]
    have h3 : ∑ b ∈ A.erase a, gmat w A A a b = -(deg w A a : ℤ) := by
      unfold deg
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb' : b ∈ A := Finset.mem_of_mem_erase hb
      have hne : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      simp [gmat, ha, hb', hne]
    rw [h2, h3]; ring
  · refine Finset.sum_eq_zero ?_
    intro b _
    rw [gmat_row_not_mem ha]
    by_cases hb : b = a
    · subst hb; simp [ha]
    · simp [hb]

theorem tau_eq_adjugate {w : V → V → ℕ} {A : Finset V} {g : V} :
    tau w A g = adjugate (gmat w A A) g g := by
  rw [adjugate_apply]
  unfold tau
  refine det_eq_of_unit_row g ?_ ?_ ?_
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro b
    rw [updateRow_self]
    by_cases hb : b = g
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro a b hb
    by_cases ha : a = g
    · subst ha
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hb, Pi.single_apply]
    · rw [updateRow_ne ha]
      unfold gmat
      simp [Finset.mem_erase, ha, hb]

theorem adjugate_col_const {w : V → V → ℕ} {A : Finset V} {g a : V} (hg : g ∈ A) (ha : a ∈ A) :
    adjugate (gmat w A A) a g = adjugate (gmat w A A) g g := by
  set K := gmat w A A with hK
  set one : V → ℤ := fun a => if a ∈ A then (1 : ℤ) else 0 with hone
  set K' := K.updateRow g (K g + Pi.single g 1) with hK'
  have hmul : K' *ᵥ one = Pi.single g 1 := by
    ext c
    by_cases hc : c = g
    · subst hc
      have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_self, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Pi.single_eq_same]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hone, hg]
    · have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_ne hc]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hc]
  have hadj : ∀ c, adjugate K' c g = adjugate K c g := by
    intro c
    rw [adjugate_apply, adjugate_apply, hK', updateRow_idem]
  have hcol : ∀ c, c ∈ A → adjugate K' c g = K'.det := by
    intro c hc
    have h1 : (adjugate K' * K') *ᵥ one = K'.det • one := by
      rw [adjugate_mul, smul_mulVec, one_mulVec]
    rw [← mulVec_mulVec, hmul] at h1
    have h2 := congrFun h1 c
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single g] at h2
    · simpa [hone, hc] using h2
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ g) h
  rw [← hadj a, ← hadj g, hcol a ha, hcol g hg]

/-- The tree count does not depend on the ground vertex. -/
theorem tau_ground {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g g' : V} (hg : g ∈ A)
    (hg' : g' ∈ A) : tau w A g = tau w A g' := by
  rw [tau_eq_adjugate, tau_eq_adjugate]
  have hsymm : ∀ a b, adjugate (gmat w A A) a b = adjugate (gmat w A A) b a := by
    intro a b
    have := adjugate_transpose (gmat w A A)
    rw [gmat_full_symm hw] at this
    have h2 := congrFun (congrFun this a) b
    simpa [transpose_apply] using h2.symm
  rw [← adjugate_col_const (w := w) hg hg', hsymm g' g, adjugate_col_const (w := w) hg' hg]

end A340708F
