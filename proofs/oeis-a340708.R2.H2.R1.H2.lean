import OMAReductions.R_oeis_a340708_R2_H2_R1

/-!
OEIS A340708 (largest reduced denominator of a network of 19 or 20 unit
resistors), step H2 of oeis-a340708.R2.H2.R1:
tree-count bounds for 33 degree lists.  One exhaustive search per list.

The statement is the catalog's (OEIS A340708).  The attaining networks and the parent split
oeis-a340708.R1 are by Air-crypto (pull request 175551).
This upper-bound proof is by AJ Ghergich with Claude Fable 5.2, from the math-is-hard project.
All search data in this file is re-checked by the Lean kernel (`decide +kernel`); no outside
certificate is trusted.  The kernel checks are stated as definitions so that Lean runs them one
after another (as theorems they run as background tasks whose memory is not reused).
-/

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def deg (w : V → V → ℕ) (A : Finset V) (a : V) : ℕ := ∑ c ∈ A.erase a, w a c

def gmat (w : V → V → ℕ) (A S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then (if a = b then (deg w A a : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def tau (w : V → V → ℕ) (A : Finset V) (g : V) : ℤ := (gmat w A (A.erase g)).det

def Symm (w : V → V → ℕ) : Prop := ∀ a b, w a b = w b a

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

theorem det_row_add_unit (M : Matrix V V ℤ) (y : V) :
    (M.updateRow y (M y + Pi.single y 1)).det = M.det + (M.updateRow y (Pi.single y 1)).det := by
  rw [det_updateRow_add, updateRow_eq_self]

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

def dec (w : V → V → ℕ) (y u : V) : V → V → ℕ :=
  fun a b => if (a = y ∧ b = u) ∨ (a = u ∧ b = y) then w a b - 1 else w a b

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

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def degs (w : V → V → ℕ) (A : Finset V) : Multiset ℕ := A.val.map (deg w A)

def dsum (w : V → V → ℕ) (A : Finset V) : ℕ := ∑ a ∈ A, deg w A a

theorem degs_sum (w : V → V → ℕ) (A : Finset V) : (degs w A).sum = dsum w A := rfl

theorem degs_card (w : V → V → ℕ) (A : Finset V) : Multiset.card (degs w A) = A.card := by
  simp [degs]

def Simple (w : V → V → ℕ) (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1

theorem dec_comm (w : V → V → ℕ) (y u : V) : dec w y u = dec w u y := by
  funext a b
  unfold dec
  by_cases h : (a = y ∧ b = u) ∨ (a = u ∧ b = y)
  · have h' : (a = u ∧ b = y) ∨ (a = y ∧ b = u) := h.symm
    simp [h, h']
  · have h' : ¬((a = u ∧ b = y) ∨ (a = y ∧ b = u)) := fun x => h x.symm
    simp [h, h']

theorem le_deg {w : V → V → ℕ} {A : Finset V} {y u : V} (hu : u ∈ A) (hyu : y ≠ u) :
    w y u ≤ deg w A y := by
  unfold deg
  have hmem : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  exact Finset.single_le_sum (f := fun c => w y c) (fun _ _ => Nat.zero_le _) hmem

theorem deg_move_self {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    deg (move w y u) (A.erase y) u + w u y + w y u = deg w A u + deg w A y := by
  unfold deg
  have h1 : y ∈ A.erase u := Finset.mem_erase.mpr ⟨hyu, hy⟩
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  have e2 : (A.erase u).erase y = (A.erase y).erase u := by
    ext x; simp only [Finset.mem_erase]; tauto
  have e3 : ∑ c ∈ (A.erase y).erase u, move w y u u c =
      ∑ c ∈ (A.erase y).erase u, w u c + ∑ c ∈ (A.erase y).erase u, w y c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c _
    simp [move]
  rw [e2, e3]
  ring

theorem val_split {A : Finset V} {y : V} (hy : y ∈ A) : A.val = y ::ₘ (A.erase y).val := by
  rw [Finset.erase_val, Multiset.cons_erase hy]

def restDegs (w : V → V → ℕ) (A : Finset V) (y u : V) : Multiset ℕ :=
  ((A.erase y).erase u).val.map (deg w A)

theorem degs_split {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) : degs w A = deg w A y ::ₘ deg w A u ::ₘ restDegs w A y u := by
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  unfold degs restDegs
  rw [val_split hy, val_split h2, Multiset.map_cons, Multiset.map_cons]

theorem degs_dec {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (h1 : 1 ≤ w y u) (h2 : 1 ≤ w u y) :
    degs (dec w y u) A = (deg w A y - 1) ::ₘ (deg w A u - 1) ::ₘ restDegs w A y u := by
  rw [degs_split (w := dec w y u) hy hu hyu]
  have e1 : deg (dec w y u) A y = deg w A y - 1 := by
    have := deg_dec_self (w := w) (A := A) hu hyu h1
    omega
  have e2 : deg (dec w y u) A u = deg w A u - 1 := by
    have := deg_dec_self (w := w) (A := A) hy (Ne.symm hyu) h2
    rw [dec_comm]
    omega
  have e3 : restDegs (dec w y u) A y u = restDegs w A y u := by
    unfold restDegs
    refine Multiset.map_congr rfl ?_
    intro a ha
    have ha' : a ∈ (A.erase y).erase u := ha
    have hau : a ≠ u := Finset.ne_of_mem_erase ha'
    have hay : a ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
    exact deg_dec_of_ne hay hau
  rw [e1, e2, e3]

theorem degs_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    degs (move w y u) (A.erase y) =
      (deg w A u + deg w A y - w u y - w y u) ::ₘ restDegs w A y u := by
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  unfold degs restDegs
  rw [val_split h2, Multiset.map_cons]
  have e1 : deg (move w y u) (A.erase y) u = deg w A u + deg w A y - w u y - w y u := by
    have := deg_move_self (w := w) hy hu hyu
    omega
  rw [e1]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro a ha
  have ha' : a ∈ (A.erase y).erase u := ha
  have hau : a ≠ u := Finset.ne_of_mem_erase ha'
  have hay : a ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
  exact deg_move hu hyu hay hau hy

theorem dsum_dec {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (h1 : 1 ≤ w y u) (h2 : 1 ≤ w u y) :
    dsum (dec w y u) A + 2 = dsum w A := by
  rw [← degs_sum, ← degs_sum, degs_dec hy hu hyu h1 h2, degs_split (w := w) hy hu hyu]
  simp only [Multiset.sum_cons]
  have a1 := le_deg (w := w) hu hyu
  have a2 := le_deg (w := w) hy (Ne.symm hyu)
  omega

theorem dsum_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    dsum (move w y u) (A.erase y) + w u y + w y u = dsum w A := by
  rw [← degs_sum, ← degs_sum, degs_move hy hu hyu, degs_split (w := w) hy hu hyu]
  simp only [Multiset.sum_cons]
  have a1 := le_deg (w := w) hu hyu
  have a2 := le_deg (w := w) hy (Ne.symm hyu)
  omega

theorem tau_nonneg : ∀ (n : ℕ) (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A →
    A.card + dsum w A ≤ n → 0 ≤ tau w A g := by
  intro n
  induction n with
  | zero =>
    intro w A g _ hg hn
    have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  | succ n ih =>
    intro w A g hw hg hn
    by_cases hE : A.erase g = ∅
    · rw [tau_eq_one_of_erase_empty w A g hE]; exact zero_le_one
    · obtain ⟨y, hyE⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : y ∈ A := Finset.mem_of_mem_erase hyE
      have hyg : y ≠ g := Finset.ne_of_mem_erase hyE
      by_cases hiso : ∀ b ∈ A, b ≠ y → w y b = 0
      · rw [tau_eq_zero_of_isolated hy hyg hiso]
      · push Not at hiso
        obtain ⟨u, hu, huy, hwu⟩ := hiso
        have hyu : y ≠ u := Ne.symm huy
        have h1 : 1 ≤ w y u := Nat.one_le_iff_ne_zero.mpr hwu
        have h2 : 1 ≤ w u y := by rw [hw u y]; exact h1
        rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
        have d1 := dsum_dec (w := w) hy hu hyu h1 h2
        have d2 := dsum_move (w := w) hy hu hyu
        have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
        refine add_nonneg ?_ ?_
        · exact ih (dec w y u) A u (dec_symm hw y u) hu (by omega)
        · exact ih (move w y u) (A.erase y) u (move_symm hw y u)
            (Finset.mem_erase.mpr ⟨huy, hu⟩) (by omega)

theorem tau_nonneg' {w : V → V → ℕ} {A : Finset V} {g : V} (hw : Symm w) (hg : g ∈ A) :
    0 ≤ tau w A g := tau_nonneg _ w A g hw hg le_rfl

def Adj (w : V → V → ℕ) (A : Finset V) (a b : V) : Prop := a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ 0 < w a b

def Conn (w : V → V → ℕ) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (Adj w A) a b

theorem conn_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hw : Symm w) (hy : y ∈ A)
    (hu : u ∈ A) (hyu : y ≠ u) (hc : Conn w A) : Conn (move w y u) (A.erase y) := by
  intro a ha b hb
  have hay : a ≠ y := Finset.ne_of_mem_erase ha
  have hby : b ≠ y := Finset.ne_of_mem_erase hb
  have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  have step : ∀ x x', Adj w A x x' → Relation.ReflTransGen (Adj (move w y u) (A.erase y))
      (if x = y then u else x) (if x' = y then u else x') := by
    intro x x' hxx
    obtain ⟨hx, hx', hne, hpos⟩ := hxx
    by_cases hxy : x = y
    · subst hxy
      have hx'y : x' ≠ x := Ne.symm hne
      simp only [if_true, hx'y, if_false]
      by_cases hx'u : x' = u
      · subst hx'u; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨huE, Finset.mem_erase.mpr ⟨hx'y, hx'⟩, Ne.symm hx'u, ?_⟩
        simp only [move, if_true]
        omega
    · by_cases hx'y : x' = y
      · subst hx'y
        simp only [hxy, if_false, if_true]
        by_cases hxu : x = u
        · subst hxu; exact Relation.ReflTransGen.refl
        · refine Relation.ReflTransGen.single ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, huE, hxu, ?_⟩
          simp only [move, hxu, if_false, if_true]
          omega
      · simp only [hxy, hx'y, if_false]
        refine Relation.ReflTransGen.single ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩,
          Finset.mem_erase.mpr ⟨hx'y, hx'⟩, hne, ?_⟩
        unfold move
        by_cases hxu : x = u
        · simp only [hxu, if_true]
          subst hxu
          omega
        · by_cases hx'u : x' = u
          · simp only [hxu, hx'u, if_false, if_true]
            subst hx'u
            omega
          · simp only [hxu, hx'u, if_false]
            exact hpos
  have key : ∀ a' b', Relation.ReflTransGen (Adj w A) a' b' →
      Relation.ReflTransGen (Adj (move w y u) (A.erase y))
        (if a' = y then u else a') (if b' = y then u else b') := by
    intro a' b' h0
    induction h0 with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxx ih => exact ih.trans (step _ _ hxx)
  simpa [hay, hby] using key a b (hc a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))

theorem tau_pos : ∀ (n : ℕ) (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A →
    Conn w A → A.card ≤ n → 0 < tau w A g := by
  intro n
  induction n with
  | zero =>
    intro w A g _ hg _ hn
    have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  | succ n ih =>
    intro w A g hw hg hc hn
    by_cases hE : A.erase g = ∅
    · rw [tau_eq_one_of_erase_empty w A g hE]; exact zero_lt_one
    · obtain ⟨y, hyE⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : y ∈ A := Finset.mem_of_mem_erase hyE
      have hyg : y ≠ g := Finset.ne_of_mem_erase hyE
      have hpath := hc y hy g hg
      rcases Relation.ReflTransGen.cases_head hpath with h | ⟨u, hadj, _⟩
      · exact absurd h hyg
      · obtain ⟨_, hu, hyu, hpos⟩ := hadj
        have h1 : 1 ≤ w y u := hpos
        rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
        have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
        have p1 : 0 ≤ tau (dec w y u) A u := tau_nonneg' (dec_symm hw y u) hu
        have p2 : 0 < tau (move w y u) (A.erase y) u :=
          ih (move w y u) (A.erase y) u (move_symm hw y u)
            (Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩) (conn_move hw hy hu hyu hc) (by omega)
        linarith

end A340708F

namespace A340708F.Enum

structure Cls where
  v : Nat
  P : Nat
  pairs : List (Nat × Nat)
  inc : List (List Nat)
  degs : List Nat

def pos (v i j : Nat) : Nat := i * v - i * (i + 1) / 2 + (j - i - 1)

def upos (v a b : Nat) : Nat := bif Nat.blt a b then pos v a b else pos v b a

def nb (c k : Nat) : Nat := Nat.mod (Nat.shiftRight c k) 2

def pb (p b q : Nat) : Nat := nb b (Nat.sub (Nat.sub p 1) q)

def ones (p b : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs

def decd (p : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs

def ovr (C : Cls) (p b i : Nat) : Bool :=
  Nat.blt (C.degs.getD i 0) (ones p b (C.inc.getD i [])) ||
    Nat.blt (Nat.sub (Nat.sub C.v 1) (C.degs.getD i 0))
      (Nat.sub (decd p (C.inc.getD i [])) (ones p b (C.inc.getD i [])))

def sg (s i : Nat) : Nat := Nat.mod (Nat.shiftRight s (Nat.mul 4 i)) 16

def permOK (C : Cls) (s : Nat) : Bool :=
  (List.range C.v).all (fun i =>
    Nat.blt (sg s i) C.v && Nat.beq (C.degs.getD (sg s i) 0) (C.degs.getD i 0)) &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    Nat.beq i j || !(Nat.beq (sg s i) (sg s j))))

def walk (v s p b : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (i, j) :: rest, q =>
    bif Nat.blt q p then
      bif Nat.blt (upos v (sg s i) (sg s j)) p then
        bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
          walk v s p b rest (Nat.add q 1)
        else Nat.beq (pb p b q) 1
      else false
    else false

def symCheck (C : Cls) (s p b : Nat) : Bool := permOK C s && walk C.v s p b C.pairs 0

def zipW (p ci : Nat) : List Nat → List Nat → List Nat
  | w :: ws, cj :: cs => Nat.add (Nat.mul p w) (Nat.mul ci cj) :: zipW p ci ws cs
  | _, _ => []

def elimRows (p : Nat) : List Nat → List (List Nat) → List (List Nat)
  | ci :: c', r :: rs => zipW p ci r c' :: elimRows p c' rs
  | _, _ => []

def elimMu (p mu0 : Nat) : List Nat → List Nat → List Nat
  | m :: ms, ci :: cs => Nat.add (Nat.mul p m) (Nat.mul ci mu0) :: elimMu p mu0 ms cs
  | _, _ => []

def sumL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumL l)

def detQ : Nat → List Nat → List (List Nat) → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
    match ms with
    | [] => (m0, 1)
    | _ :: _ =>
      ((detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).1,
       Nat.mul (detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).2
         (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
  | _ + 1, _, _ => (0, 0)

def rowOf (v P c i : Nat) : List Nat :=
  (List.range' (i + 1) (v - 1 - i)).map (fun j => nb c (Nat.sub (Nat.sub P 1) (pos v i j)))

def rowsOf (v P c : Nat) : List (List Nat) := (List.range v).map (rowOf v P c)

def tauLe (C : Cls) (B c : Nat) : Bool :=
  match rowsOf C.v C.P c with
  | mus :: rs =>
    Nat.blt 0 (detQ C.v mus rs).2 && Nat.ble (detQ C.v mus rs).1 (Nat.mul B (detQ C.v mus rs).2)
  | [] => false

def leafCheck (C : Cls) (B : Nat) (exc : List Nat) (c : Nat) : Bool :=
  tauLe C B c || exc.contains c

inductive Step where
  | stop (certs : List Nat)
  | fail
  | cont (certs : List Nat)

def nodeStep (C : Cls) (p b hi hj : Nat) (certs : List Nat) : Step :=
  bif ovr C p b hi || ovr C p b hj then Step.stop certs else
  match certs with
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 1048576) 0 then
      (bif symCheck C (Nat.div c 1048576) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def visit (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | [], p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' => bif leafCheck C B exc b then some certs' else none
  | (i, j) :: rest, p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' =>
      match visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs' with
      | none => none
      | some c1 => visit C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1) i j c1

def visitList (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → Bool
  | [], certs => certs.isEmpty
  | (p, b, hi, hj) :: rest, certs =>
    match visit C B exc (C.pairs.drop p) p b hi hj certs with
    | some c1 => visitList C B exc rest c1
    | none => false

def chk (C : Cls) (B : Nat) (exc : List Nat) (ch : List (Nat × Nat × Nat × Nat) × List Nat) : Bool :=
  visitList C B exc ch.1 ch.2

def tiles (P : Nat) : List (Nat × Nat × Nat × Nat) → Nat → Bool
  | [], nxt => Nat.beq nxt (Nat.pow 2 P)
  | (p, b, _, _) :: rest, nxt =>
    Nat.ble p P && Nat.beq (Nat.shiftLeft b (Nat.sub P p)) nxt &&
      tiles P rest (Nat.shiftLeft (Nat.add b 1) (Nat.sub P p))

def wf (C : Cls) : Bool :=
  Nat.blt 1 C.v && Nat.blt C.v 16 && Nat.beq C.pairs.length C.P && Nat.beq C.degs.length C.v &&
  Nat.beq C.inc.length C.v &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    !(Nat.blt i j) || (Nat.blt (pos C.v i j) C.P && Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).1 i &&
      Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).2 j))) &&
  (List.range C.P).all (fun q =>
    Nat.blt (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 &&
    Nat.blt (C.pairs.getD q (0, 0)).2 C.v &&
    Nat.beq (pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2) q) &&
  (List.range C.v).all (fun i =>
    C.inc.getD i [] == ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j))

def lapSum (C : Cls) (c : Nat) (ys : List Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)

def degSum (C : Cls) (c : Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)

def pairOK (C : Cls) (T c a b : Nat) (cert : Nat × Nat × List Nat) : Bool :=
  Nat.blt 0 cert.1 && Nat.blt 0 cert.2.1 && Nat.ble cert.2.1 T &&
  Nat.ble (cert.2.2.getD b 0) (cert.2.2.getD a 0) &&
  Nat.beq (Nat.mod (Nat.mul cert.2.1 (Nat.sub (cert.2.2.getD a 0) (cert.2.2.getD b 0))) cert.1) 0 &&
  (List.range C.v).all (fun i => Nat.beq i b ||
    Nat.beq (Nat.mul (degSum C c i (List.range C.v)) (cert.2.2.getD i 0))
      (Nat.add (lapSum C c cert.2.2 i (List.range C.v)) (bif Nat.beq i a then cert.1 else 0)))

def pairsOK (C : Cls) (T c : Nat) : List (Nat × Nat) → List (Nat × Nat × List Nat) → Bool
  | [], [] => true
  | (a, b) :: ps, cert :: cs => pairOK C T c a b cert && pairsOK C T c ps cs
  | _, _ => false

def excOK (C : Cls) (T c : Nat) (certs : List (Nat × Nat × List Nat)) : Bool :=
  pairsOK C T c C.pairs certs

end A340708F.Enum

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def gmatW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then
      (if a = b then ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def detW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : ℤ := (gmatW μ w S).det

theorem gmatW_diag {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a : V} (ha : a ∈ S) :
    gmatW μ w S a a = ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) := by
  simp [gmatW, ha]

theorem gmatW_off {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : gmatW μ w S a b = -(w a b : ℤ) := by
  simp [gmatW, ha, hb, hab]

theorem gmatW_out {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (h : ¬(a ∈ S ∧ b ∈ S)) :
    gmatW μ w S a b = if a = b then 1 else 0 := by
  unfold gmatW
  rw [if_neg h]

theorem tau_eq_detW {w : V → V → ℕ} {A : Finset V} {g : V} (hg : g ∈ A) :
    tau w A g = detW (fun a => w a g) w (A.erase g) := by
  unfold tau detW
  congr 1
  ext a b
  unfold gmat gmatW
  by_cases h : a ∈ A.erase g ∧ b ∈ A.erase g
  · rw [if_pos h, if_pos h]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      congr 1
      unfold deg
      have hga : g ∈ A.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase h.1).symm, hg⟩
      rw [← Finset.add_sum_erase _ _ hga]
      have e : (A.erase a).erase g = (A.erase g).erase a := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [e]
    · rw [if_neg hab, if_neg hab]
  · rw [if_neg h, if_neg h]

theorem detW_empty (μ : V → ℕ) (w : V → V → ℕ) : detW μ w ∅ = 1 := by
  unfold detW
  have : gmatW μ w ∅ = 1 := by
    ext a b
    rw [gmatW_out (by simp)]
    simp [Matrix.one_apply]
  rw [this, det_one]

def pivot (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) (x : V) : ℕ := μ x + ∑ c ∈ S.erase x, w x c

def elimW (p : ℕ) (w : V → V → ℕ) (x : V) : V → V → ℕ := fun a b => p * w a b + w a x * w x b

def elimMuF (p : ℕ) (μ : V → ℕ) (w : V → V → ℕ) (x : V) : V → ℕ := fun a => p * μ a + w a x * μ x

theorem detW_eq_zero_of_pivot {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S)
    (hp : pivot μ w S x = 0) : detW μ w S = 0 := by
  unfold detW
  refine det_eq_zero_of_row_eq_zero x ?_
  intro b
  unfold pivot at hp
  by_cases hb : b ∈ S
  · by_cases hxb : x = b
    · subst hxb
      rw [gmatW_diag hx, hp]; rfl
    · rw [gmatW_off hx hb hxb]
      have hmem : b ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxb, hb⟩
      have h1 : w x b ≤ ∑ c ∈ S.erase x, w x c :=
        Finset.single_le_sum (f := fun c => w x c) (fun _ _ => Nat.zero_le _) hmem
      have : w x b = 0 := by omega
      simp [this]
  · have hxb : x ≠ b := fun e => hb (e ▸ hx)
    rw [gmatW_out (fun h => hb h.2)]
    simp [hxb]

theorem detW_elim {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S) :
    ((pivot μ w S x : ℕ) : ℤ) ^ (S.card - 1) * detW μ w S =
      ((pivot μ w S x : ℕ) : ℤ) *
        detW (elimMuF (pivot μ w S x) μ w x) (elimW (pivot μ w S x) w x) (S.erase x) := by
  generalize hp : pivot μ w S x = p
  set M := gmatW μ w S with hM
  set T := S.erase x with hT
  set M₃ := gmatW (elimMuF p μ w x) (elimW p w x) T with hM₃
  let k : V → ℤ := fun a => if a ∈ T then (p : ℤ) else 1
  let c : V → ℤ := fun a => if a ∈ T then (w a x : ℤ) else 0
  let M₁ : Matrix V V ℤ := Matrix.of fun a b => k a * M a b
  let M₂ : Matrix V V ℤ := fun a b => M₁ a b + c a * M₁ x b
  have hxT : x ∉ T := by simp [hT]
  have hMxx : M x x = (p : ℤ) := by
    rw [hM, gmatW_diag hx, ← hp]; rfl
  have d1 : M₁.det = (p : ℤ) ^ (S.card - 1) * M.det := by
    rw [show M₁.det = (∏ a, k a) * M.det from det_mul_column k M]
    congr 1
    simp only [k]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hT, Finset.card_erase_of_mem hx]
  have d2 : M₂.det = M₁.det :=
    det_eq_of_forall_row_eq_smul_add_const c x (by simp [c, hxT]) (fun _ _ => rfl)
  have hM₁x : ∀ b, M₁ x b = M x b := by
    intro b
    simp [M₁, k, hxT]

  have hrowx : ∀ b, M₂ x b = M x b := by
    intro b
    simp [M₂, c, hxT, hM₁x]
  have hout : ∀ a b, a ∉ T → a ≠ x → M₂ a b = if a = b then 1 else 0 := by
    intro a b ha hax
    have haS : a ∉ S := fun h => ha (Finset.mem_erase.mpr ⟨hax, h⟩)
    simp only [M₂, M₁, c, k, ha, if_false, Matrix.of_apply, one_mul, zero_mul, add_zero]
    rw [hM, gmatW_out (fun h => haS h.1)]
  have hin : ∀ a b, a ∈ T → M₂ a b = (p : ℤ) * M a b + (w a x : ℤ) * M x b := by
    intro a b ha
    simp only [M₂, M₁, c, k, ha, if_true, Matrix.of_apply, hxT, if_false, one_mul]
  have hcolx : ∀ a, M₂ a x = if a = x then (p : ℤ) else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax; rw [hrowx, hMxx]; simp
    · by_cases haT : a ∈ T
      · have haS : a ∈ S := Finset.mem_of_mem_erase haT
        rw [hin a x haT, hMxx, hM, gmatW_off haS hx hax, if_neg hax]
        ring
      · rw [hout a x haT hax]
        simp [hax]
  have hmain : ∀ a b, a ≠ x → b ≠ x → M₂ a b = M₃ a b := by
    intro a b hax hbx
    by_cases haT : a ∈ T
    · have haS : a ∈ S := Finset.mem_of_mem_erase haT
      rw [hin a b haT]
      by_cases hbT : b ∈ T
      · have hbS : b ∈ S := Finset.mem_of_mem_erase hbT
        by_cases hab : a = b
        · subst hab
          rw [hM, hM₃, gmatW_diag haS, gmatW_off hx haS (Ne.symm hax), gmatW_diag haT]
          have hxa : x ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hax, hx⟩
          have e1 : (S.erase a).erase x = T.erase a := by
            ext z; simp only [hT, Finset.mem_erase]; tauto
          have h1 : ∑ c ∈ S.erase a, w a c = w a x + ∑ c ∈ T.erase a, w a c := by
            rw [← Finset.add_sum_erase _ _ hxa, e1]
          have h2 : p = μ x + (w x a + ∑ c ∈ T.erase a, w x c) := by
            rw [← hp]; unfold pivot
            rw [← Finset.add_sum_erase _ _ haT]
          have h3 : ∑ c ∈ T.erase a, elimW p w x a c =
              p * ∑ c ∈ T.erase a, w a c + w a x * ∑ c ∈ T.erase a, w x c := by
            unfold elimW
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          rw [h1, h3]
          unfold elimMuF
          have h2' : (p : ℤ) = (μ x : ℤ) + ((w x a : ℤ) + ((∑ c ∈ T.erase a, w x c : ℕ) : ℤ)) := by
            exact_mod_cast h2
          push_cast
          push_cast at h2'
          linear_combination (w a x : ℤ) * h2'
        · rw [hM, hM₃, gmatW_off haS hbS hab, gmatW_off hx hbS (Ne.symm hbx), gmatW_off haT hbT hab]
          unfold elimW
          push_cast
          ring
      · have hbS : b ∉ S := fun h => hbT (Finset.mem_erase.mpr ⟨hbx, h⟩)
        have hab : a ≠ b := fun e => hbS (e ▸ haS)
        rw [hM, hM₃, gmatW_out (fun h => hbS h.2), gmatW_out (fun h => hbS h.2),
          gmatW_out (fun h => hbT h.2)]
        have hxb : x ≠ b := Ne.symm hbx
        simp [hab, hxb]
    · rw [hout a b haT hax, hM₃, gmatW_out (fun h => haT h.1)]
  have d3 : M₂.det = (p : ℤ) * M₃.det := by
    rw [← det_transpose M₂, ← det_transpose M₃]
    have e : M₂ᵀ = (M₂ᵀ).updateRow x ((p : ℤ) • Pi.single x (1 : ℤ)) := by
      ext i j
      by_cases hi : i = x
      · subst hi
        rw [updateRow_self, transpose_apply, hcolx]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Pi.single_apply]
      · rw [updateRow_ne hi]
    rw [e, det_updateRow_smul]
    congr 1
    refine det_eq_of_unit_row x ?_ ?_ ?_
    · intro b
      rw [updateRow_self]
      by_cases hb : b = x
      · subst hb; simp
      · simp [hb, Pi.single_apply]
    · intro b
      rw [transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
    · intro a b hb
      by_cases ha : a = x
      · subst ha
        rw [updateRow_self, transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
        simp [hb, Pi.single_apply]
      · rw [updateRow_ne ha, transpose_apply, transpose_apply]
        exact hmain b a hb ha
  show (p : ℤ) ^ (S.card - 1) * M.det = (p : ℤ) * M₃.det
  rw [← d1, ← d2, d3]

def tri (w : V → V → ℕ) : List V → List (List ℕ)
  | [] => []
  | x :: rest => rest.map (w x) :: tri w rest

theorem tri_congr {w w' : V → V → ℕ} : ∀ (l : List V), (∀ a ∈ l, ∀ b ∈ l, w a b = w' a b) →
    tri w l = tri w' l
  | [], _ => rfl
  | x :: rest, h => by
    unfold tri
    rw [tri_congr rest (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    congr 1
    exact List.map_congr_left (fun b hb => h x List.mem_cons_self b (List.mem_cons_of_mem _ hb))

theorem sumL_eq : ∀ l : List ℕ, Enum.sumL l = l.sum
  | [] => rfl
  | a :: l => by
    show Nat.add a (Enum.sumL l) = (a :: l).sum
    rw [sumL_eq l, List.sum_cons]; rfl

theorem zipW_map (p ci : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.zipW p ci (l.map f) (l.map g) = l.map (fun b => p * f b + ci * g b)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul ci (g b)) :: Enum.zipW p ci (l.map f) (l.map g) = _
    rw [zipW_map p ci f g l]; rfl

theorem elimMu_map (p mu0 : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.elimMu p mu0 (l.map f) (l.map g) = l.map (fun b => p * f b + g b * mu0)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul (g b) mu0) :: Enum.elimMu p mu0 (l.map f) (l.map g) = _
    rw [elimMu_map p mu0 f g l]; rfl

theorem elimRows_tri (p : ℕ) (w : V → V → ℕ) (x : V) : ∀ l : List V,
    Enum.elimRows p (l.map (w x)) (tri w l) = tri (fun a b => p * w a b + w x a * w x b) l
  | [] => rfl
  | a :: l => by
    show Enum.zipW p (w x a) (l.map (w a)) (l.map (w x)) ::
      Enum.elimRows p (l.map (w x)) (tri w l) = _
    rw [elimRows_tri p w x l, zipW_map]
    rfl

theorem detQ_spec : ∀ (fuel : ℕ) (vs : List V) (μ : V → ℕ) (w : V → V → ℕ), vs.Nodup → vs ≠ [] →
    vs.length ≤ fuel → (∀ a ∈ vs, ∀ b ∈ vs, w a b = w b a) →
    0 < (Enum.detQ fuel (vs.map μ) (tri w vs)).2 ∧
    detW μ w vs.toFinset * ((Enum.detQ fuel (vs.map μ) (tri w vs)).2 : ℤ) =
      ((Enum.detQ fuel (vs.map μ) (tri w vs)).1 : ℤ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vs μ w _ hne hlen _
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest => simp at hlen
  | succ fuel ih =>
    intro vs μ w hnd hne hlen hsym
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      have hxr : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hndr : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hS : (x :: rest).toFinset.erase x = rest.toFinset := by
        rw [List.toFinset_cons, Finset.erase_insert]
        simpa using hxr
      have hxS : x ∈ (x :: rest).toFinset := by simp
      have hcard : (x :: rest).toFinset.card = rest.length + 1 := by
        rw [List.toFinset_card_of_nodup hnd]; rfl
      have hpiv : pivot μ w (x :: rest).toFinset x = μ x + Enum.sumL (rest.map (w x)) := by
        unfold pivot
        rw [hS, sumL_eq, List.sum_toFinset _ hndr]
      generalize hp : μ x + Enum.sumL (rest.map (w x)) = p at hpiv
      have hunf : Enum.detQ (fuel + 1) ((x :: rest).map μ) (tri w (x :: rest)) =
          bif Nat.beq p 0 then (0, 1) else
          match rest.map μ with
          | [] => (μ x, 1)
          | _ :: _ =>
            ((Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).1,
             Nat.mul (Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).2
               (Nat.pow p (Nat.sub (rest.map μ).length 1))) := by
        rw [← hp]; rfl
      rw [hunf]
      cases hb : Nat.beq p 0 with
      | true =>
        have hp0 : p = 0 := Nat.eq_of_beq_eq_true hb
        simp only [cond_true]
        refine ⟨Nat.one_pos, ?_⟩
        rw [detW_eq_zero_of_pivot hxS (by rw [hpiv, hp0])]
        simp
      | false =>
        have hp0 : p ≠ 0 := Nat.ne_of_beq_eq_false hb
        have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
        simp only [cond_false]
        have helim := detW_elim (μ := μ) (w := w) hxS
        rw [hpiv, hS, hcard, Nat.add_sub_cancel] at helim
        cases rest with
        | nil =>
          simp only [List.map_nil]
          refine ⟨Nat.one_pos, ?_⟩
          have hd : detW μ w [x].toFinset = (p : ℤ) := by
            simpa [detW_empty] using helim
          have hpx : p = μ x := by rw [← hp]; simp [Enum.sumL]
          rw [hd, hpx]; simp
        | cons y rest' =>
          simp only [List.map_cons]
          have hrest : (y :: rest') ≠ [] := by simp
          have hlen' : (y :: rest').length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hsymx : ∀ a ∈ (y :: rest'), w x a = w a x := fun a ha =>
            hsym x List.mem_cons_self a (List.mem_cons_of_mem _ ha)
          have e1 : Enum.elimMu p (μ x) ((y :: rest').map μ) ((y :: rest').map (w x)) =
              (y :: rest').map (elimMuF p μ w x) := by
            rw [elimMu_map]
            refine List.map_congr_left ?_
            intro a ha
            unfold elimMuF
            rw [hsymx a ha]
          have e2 : Enum.elimRows p ((y :: rest').map (w x)) (tri w (y :: rest')) =
              tri (elimW p w x) (y :: rest') := by
            rw [elimRows_tri]
            refine tri_congr _ ?_
            intro a ha b _
            unfold elimW
            rw [hsymx a ha]
          have hsym' : ∀ a ∈ (y :: rest'), ∀ b ∈ (y :: rest'), elimW p w x a b = elimW p w x b a := by
            intro a ha b hb
            unfold elimW
            rw [hsym a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
              hsymx a ha, hsymx b hb]
            ring
          have hIH := ih (y :: rest') (elimMuF p μ w x) (elimW p w x) hndr hrest hlen' hsym'
          simp only [List.map_cons] at e1 e2 hIH
          rw [e1, e2]
          obtain ⟨hpos, hval⟩ := hIH
          refine ⟨Nat.mul_pos hpos (Nat.pow_pos (Nat.pos_of_ne_zero hp0)), ?_⟩
          have hlen2 : (List.length (μ y :: List.map μ rest')).sub 1 = rest'.length := by
            show (List.map μ rest').length + 1 - 1 = rest'.length
            simp
          have hk : (y :: rest').length = rest'.length + 1 := rfl
          rw [hk, pow_succ] at helim
          have hcancel : (p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset =
              detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
            have : (p : ℤ) * ((p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset) =
                (p : ℤ) * detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
              rw [← helim]; ring
            exact mul_left_cancel₀ hpZ this
          rw [hlen2]
          show detW μ w (x :: y :: rest').toFinset * ((_ * p ^ rest'.length : ℕ) : ℤ) = _
          rw [← hval, ← hcancel]
          push_cast
          ring

end A340708F

namespace A340708F

open Matrix Finset OMA.S_oeis_a340708

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsRes (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ) : Prop :=
  ∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A,
    (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)

theorem IsRes.swap {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hst : s ≠ t)
    (h : IsRes w A s t r) : IsRes w A t s r := by
  obtain ⟨f, hr, hf⟩ := h
  refine ⟨fun x => -f x, by rw [hr]; ring, ?_⟩
  intro x hx
  have h1 := hf x hx
  have h2 : (∑ c ∈ A, (w x c : ℚ) * (-f x - -f c)) = -(∑ c ∈ A, (w x c : ℚ) * (f x - f c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  rw [h2, h1]
  by_cases hxs : x = s
  · subst hxs
    simp [hst]
  · by_cases hxt : x = t
    · simp [hxt, Ne.symm hst]
    · simp [hxs, hxt]

theorem green {w : V → V → ℕ} (hw : Symm w) (A : Finset V) (f g : V → ℚ) :
    ∑ x ∈ A, g x * (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) =
      ∑ x ∈ A, f x * (∑ c ∈ A, (w x c : ℚ) * (g x - g c)) := by
  have key : ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) = 0 := by
    have h1 : ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) =
        ∑ x ∈ A, ∑ c ∈ A, (w c x : ℚ) * (f c * g x - g c * f x) := Finset.sum_comm
    have h2 : ∑ x ∈ A, ∑ c ∈ A, (w c x : ℚ) * (f c * g x - g c * f x) =
        -∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hw c x]; ring
    linarith
  have hdiff : ∑ x ∈ A, g x * (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) -
      ∑ x ∈ A, f x * (∑ c ∈ A, (w x c : ℚ) * (g x - g c)) =
      ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  linarith

theorem res_of_potential {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) (y : V → ℤ) (D : ℤ)
    (hy : ∀ x ∈ A, x ≠ t → (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = if x = s then D else 0)
    {r : ℚ} (hr : IsRes w A s t r) : (D : ℚ) * r = ((y s - y t : ℤ) : ℚ) := by
  obtain ⟨f, hrf, hf⟩ := hr
  have hg := green hw A (fun x => f x - f t) (fun x => (y x : ℚ))
  have hL : ∑ x ∈ A, (y x : ℚ) * (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
      (y s : ℚ) - (y t : ℚ) := by
    have e : ∀ x ∈ A, (y x : ℚ) * (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
        (if x = s then (y x : ℚ) else 0) - (if x = t then (y x : ℚ) else 0) := by
      intro x hx
      have e1 : (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
          ∑ c ∈ A, (w x c : ℚ) * (f x - f c) :=
        Finset.sum_congr rfl (fun c _ => by ring)
      rw [e1, hf x hx]
      by_cases hxs : x = s
      · have hxt : x ≠ t := fun h => hst (hxs.symm.trans h)
        simp [hxs, hst]
      · by_cases hxt : x = t
        · simp [hxt, Ne.symm hst]
        · simp [hxs, hxt]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq' A s, Finset.sum_ite_eq' A t]
    simp [hs, ht]
  have hR : ∑ x ∈ A, (f x - f t) * (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
      (f s - f t) * (D : ℚ) := by
    have e : ∀ x ∈ A, (f x - f t) * (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
        if x = s then (f s - f t) * (D : ℚ) else 0 := by
      intro x hx
      by_cases hxt : x = t
      · have hxs : x ≠ s := fun h => hst (h.symm.trans hxt)
        rw [if_neg hxs, hxt]; simp
      · have h1 := hy x hx hxt
        have h2 : (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
            ((∑ c ∈ A, (w x c : ℤ) * (y x - y c) : ℤ) : ℚ) := by push_cast; rfl
        rw [h2, h1]
        by_cases hxs : x = s
        · simp [hxs]
        · simp [hxs]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' A s]
    simp [hs]
  have hg' : (y s : ℚ) - (y t : ℚ) = (f s - f t) * (D : ℚ) := by
    rw [← hL, ← hR]; exact hg
  rw [hrf]; push_cast; linarith

theorem den_dvd_of_mul_eq_int {r : ℚ} {q : ℕ} (hq : 0 < q) {z : ℤ} (h : (q : ℚ) * r = (z : ℚ)) :
    r.den ∣ q := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hr : r = Rat.divInt z (q : ℤ) := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hq')]
    push_cast
    linarith
  have := Rat.den_dvd z (q : ℤ)
  rw [← hr] at this
  exact_mod_cast this

theorem den_dvd_tau {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) {r : ℚ} (hr : IsRes w A s t r) (hpos : 0 < tau w A t) :
    r.den ∣ (tau w A t).toNat := by
  set S := A.erase t with hS
  set M := gmat w A S with hM
  have hsS : s ∈ S := Finset.mem_erase.mpr ⟨hst, hs⟩
  have htS : t ∉ S := by simp [hS]
  let y : V → ℤ := fun x => adjugate M x s
  have hMy : ∀ x, ∑ b, M x b * y b = if x = s then tau w A t else 0 := by
    intro x
    have h1 := congrFun (congrFun (mul_adjugate M) x) s
    rw [Matrix.mul_apply] at h1
    rw [h1]
    simp [Matrix.smul_apply, Matrix.one_apply, tau, hM, hS]
  have hyt : y t = 0 := by
    have h1 := hMy t
    have h2 : ∑ b, M t b * y b = y t := by
      rw [Finset.sum_eq_single t]
      · rw [hM, gmat_row_not_mem htS]; simp
      · intro b _ hb
        rw [hM, gmat_row_not_mem htS]; simp [hb]
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [h2] at h1
    rw [h1, if_neg (Ne.symm hst)]
  have hpot : ∀ x ∈ A, x ≠ t →
      (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = if x = s then tau w A t else 0 := by
    intro x hx hxt
    have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxt, hx⟩
    rw [← hMy x]

    have r1 : ∑ b, M x b * y b = ∑ b ∈ S, M x b * y b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro b _ hb
      have hxb : x ≠ b := fun e => hb (e ▸ hxS)
      have : M x b = 0 := by
        rw [hM]; unfold gmat; simp [hb, hxb]
      rw [this, zero_mul]
    have r2 : ∑ b ∈ S, M x b * y b =
        (deg w A x : ℤ) * y x - ∑ b ∈ S.erase x, (w x b : ℤ) * y b := by
      rw [← Finset.add_sum_erase _ _ hxS]
      have d : M x x = (deg w A x : ℤ) := by rw [hM]; unfold gmat; simp [hxS]
      have o : ∑ b ∈ S.erase x, M x b * y b = -∑ b ∈ S.erase x, (w x b : ℤ) * y b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hbS : b ∈ S := Finset.mem_of_mem_erase hb
        have hxb : x ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
        have : M x b = -(w x b : ℤ) := by rw [hM]; unfold gmat; simp [hxS, hbS, hxb]
        rw [this]; ring
      rw [d, o]; ring

    have l1 : (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = ∑ c ∈ A.erase x, (w x c : ℤ) * (y x - y c) := by
      symm
      refine Finset.sum_erase A ?_
      simp
    have l2 : ∑ c ∈ A.erase x, (w x c : ℤ) * (y x - y c) =
        (deg w A x : ℤ) * y x - ∑ c ∈ A.erase x, (w x c : ℤ) * y c := by
      unfold deg
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun c _ => by ring)
    have l3 : ∑ c ∈ A.erase x, (w x c : ℤ) * y c = ∑ c ∈ S.erase x, (w x c : ℤ) * y c := by
      have htx : t ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxt, ht⟩
      rw [← Finset.add_sum_erase _ _ htx, hyt, mul_zero, zero_add]
      have e : (A.erase x).erase t = S.erase x := by
        ext z; simp only [hS, Finset.mem_erase]; tauto
      rw [e]
    rw [l1, l2, l3, r1, r2]
  have hmain := res_of_potential hw hs ht hst y (tau w A t) hpot hr
  have hcast : (((tau w A t).toNat : ℕ) : ℚ) = ((tau w A t : ℤ) : ℚ) := by
    have : (((tau w A t).toNat : ℕ) : ℤ) = tau w A t := Int.toNat_of_nonneg (le_of_lt hpos)
    exact_mod_cast this
  refine den_dvd_of_mul_eq_int (z := y s - y t) ?_ ?_
  · have : (0 : ℤ) < ((tau w A t).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hpos
    exact_mod_cast this
  · rw [hcast]; exact hmain

theorem den_le_of_tau_le {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) (hc : Conn w A) {r : ℚ} (hr : IsRes w A s t r) {B : ℕ}
    (hB : tau w A t ≤ (B : ℤ)) : r.den ≤ B := by
  have hpos : 0 < tau w A t := tau_pos _ w A t hw ht hc le_rfl
  have hdvd := den_dvd_tau hw hs ht hst hr hpos
  have h1 : r.den ≤ (tau w A t).toNat :=
    Nat.le_of_dvd (by
      have : (0 : ℤ) < ((tau w A t).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hpos
      exact_mod_cast this) hdvd
  have h2 : (tau w A t).toNat ≤ B := by
    have : (((tau w A t).toNat : ℕ) : ℤ) ≤ (B : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hB
    exact_mod_cast this
  exact le_trans h1 h2

end General

section Circuit

variable {n : ℕ}

def wOf (R : Resistors n) : Vertex n → Vertex n → ℕ :=
  fun a b => (Finset.univ.filter (fun e : Fin n => R e = (a, b) ∨ R e = (b, a))).card

def AOf (R : Resistors n) : Finset (Vertex n) :=
  Finset.univ.filter (fun x => ∃ e : Fin n, (R e).1 = x ∨ (R e).2 = x)

theorem wOf_symm (R : Resistors n) : Symm (wOf R) := by
  intro a b
  unfold wOf
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem mem_AOf_fst (R : Resistors n) (e : Fin n) : (R e).1 ∈ AOf R := by
  unfold AOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, Or.inl rfl⟩

theorem mem_AOf_snd (R : Resistors n) (e : Fin n) : (R e).2 ∈ AOf R := by
  unfold AOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, Or.inr rfl⟩

theorem sum_wOf (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) (x : Vertex n)
    (h : Vertex n → ℚ) :
    ∑ c ∈ AOf R, (wOf R x c : ℚ) * h c =
      ∑ e : Fin n, ((if (R e).1 = x then h (R e).2 else 0) + (if (R e).2 = x then h (R e).1 else 0)) := by
  have e1 : ∀ c, (wOf R x c : ℚ) * h c =
      ∑ e : Fin n, if R e = (x, c) ∨ R e = (c, x) then h c else 0 := by
    intro c
    unfold wOf
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs <;> simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hl := hloop e
  have h1 := mem_AOf_fst R e
  have h2 := mem_AOf_snd R e
  rcases hRe : R e with ⟨a, b⟩
  rw [hRe] at hl h1 h2
  simp only at hl h1 h2
  simp only [Prod.mk.injEq]
  by_cases hax : a = x
  · have hbx : b ≠ x := fun hb => hl (hax.trans hb.symm)
    have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) =
        if b = c then h c else 0 := by
      intro c _
      simp [hax, hbx]
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq (AOf R) b]
    simp [hax, hbx, h2]
  · by_cases hbx : b = x
    · have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) =
          if a = c then h c else 0 := by
        intro c _
        simp [hax, hbx]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq (AOf R) a]
      simp [hax, hbx, h1]
    · have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) = 0 := by
        intro c _
        simp [hax, hbx]
      rw [Finset.sum_congr rfl e2]
      simp [hax, hbx]

theorem wOf_self (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) (x : Vertex n) :
    wOf R x x = 0 := by
  unfold wOf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  have : R e = (x, x) := by tauto
  exact hloop e (by rw [this])

theorem dsum_wOf (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) :
    dsum (wOf R) (AOf R) = 2 * n := by
  have hdeg : ∀ x ∈ AOf R, (deg (wOf R) (AOf R) x : ℚ) =
      ∑ e : Fin n, ((if (R e).1 = x then 1 else 0) + (if (R e).2 = x then 1 else 0)) := by
    intro x _
    have h1 : deg (wOf R) (AOf R) x = ∑ c ∈ AOf R, wOf R x c := by
      unfold deg
      exact Finset.sum_erase _ (wOf_self R hloop x)
    rw [h1]
    push_cast
    have := sum_wOf R hloop x (fun _ => 1)
    simpa using this
  have hq : (dsum (wOf R) (AOf R) : ℚ) = ((2 * n : ℕ) : ℚ) := by
    unfold dsum
    push_cast
    rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
    have he2 : ∀ e : Fin n, (∑ x ∈ AOf R,
        (((if (R e).1 = x then 1 else 0) + (if (R e).2 = x then 1 else 0)) : ℚ)) = 2 := by
      intro e
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq (AOf R) (R e).1, Finset.sum_ite_eq (AOf R) (R e).2]
      simp [mem_AOf_fst R e, mem_AOf_snd R e]
      norm_num
    rw [Finset.sum_congr rfl (fun e _ => he2 e)]
    simp
    ring
  exact_mod_cast hq

theorem bridge (hn : 0 < n) {r : ℚ} (h : IsResistance n r) :
    ∃ (w : Vertex n → Vertex n → ℕ) (A : Finset (Vertex n)) (s t : Vertex n),
      Symm w ∧ s ∈ A ∧ t ∈ A ∧ s ≠ t ∧ Conn w A ∧ dsum w A = 2 * n ∧ IsRes w A s t r := by
  obtain ⟨R, s, t, hst, hpaths, volt, hr, hkcl⟩ := h
  have hloop : ∀ e, (R e).1 ≠ (R e).2 := by
    intro e
    obtain ⟨len, vs, path, _, _, hinj, hsteps, j, hj⟩ := hpaths e
    have hne : vs j.castSucc ≠ vs j.succ := hinj.ne (ne_of_lt Fin.castSucc_lt_succ)
    rcases hsteps j with h1 | h1
    · rw [hj] at h1; rw [h1]; exact hne
    · rw [hj] at h1; rw [h1]; exact Ne.symm hne
  have hw := wOf_symm R

  have hadj : ∀ (len : ℕ) (vs : Fin (len + 1) → Vertex n) (path : Fin len → Fin n),
      Function.Injective vs →
      (∀ j : Fin len, R (path j) = (vs j.castSucc, vs j.succ) ∨
        R (path j) = (vs j.succ, vs j.castSucc)) →
      ∀ j : Fin len, Adj (wOf R) (AOf R) (vs j.castSucc) (vs j.succ) := by
    intro len vs path hinj hsteps j
    have hne : vs j.castSucc ≠ vs j.succ := hinj.ne (ne_of_lt Fin.castSucc_lt_succ)
    have hpos : 0 < wOf R (vs j.castSucc) (vs j.succ) := by
      unfold wOf
      rw [Finset.card_pos]
      exact ⟨path j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsteps j⟩
    rcases hsteps j with h1 | h1
    · refine ⟨?_, ?_, hne, hpos⟩
      · have := mem_AOf_fst R (path j); rw [h1] at this; exact this
      · have := mem_AOf_snd R (path j); rw [h1] at this; exact this
    · refine ⟨?_, ?_, hne, hpos⟩
      · have := mem_AOf_snd R (path j); rw [h1] at this; exact this
      · have := mem_AOf_fst R (path j); rw [h1] at this; exact this
  have hreach : ∀ (len : ℕ) (vs : Fin (len + 1) → Vertex n) (path : Fin len → Fin n),
      vs 0 = s → Function.Injective vs →
      (∀ j : Fin len, R (path j) = (vs j.castSucc, vs j.succ) ∨
        R (path j) = (vs j.succ, vs j.castSucc)) →
      ∀ i : Fin (len + 1), Relation.ReflTransGen (Adj (wOf R) (AOf R)) s (vs i) := by
    intro len vs path h0 hinj hsteps i
    induction i using Fin.induction with
    | zero => rw [h0]
    | succ j ih => exact Relation.ReflTransGen.tail ih (hadj len vs path hinj hsteps j)

  have e0 : Fin n := ⟨0, hn⟩
  obtain ⟨len, vs, path, h0, hl, hinj, hsteps, j, hj⟩ := hpaths e0
  have hsA : s ∈ AOf R := by
    cases len with
    | zero => exact j.elim0
    | succ len' =>
      have := (hadj _ vs path hinj hsteps 0).1
      rwa [Fin.castSucc_zero, h0] at this
  have htA : t ∈ AOf R := by
    cases len with
    | zero => exact j.elim0
    | succ len' =>
      have := (hadj _ vs path hinj hsteps (Fin.last len')).2.1
      rwa [Fin.succ_last, hl] at this
  have hsymm : ∀ a b, Adj (wOf R) (AOf R) a b → Adj (wOf R) (AOf R) b a := by
    intro a b hab
    exact ⟨hab.2.1, hab.1, Ne.symm hab.2.2.1, by rw [hw b a]; exact hab.2.2.2⟩
  have hrev : ∀ a b, Relation.ReflTransGen (Adj (wOf R) (AOf R)) a b →
      Relation.ReflTransGen (Adj (wOf R) (AOf R)) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  have hfrom : ∀ a ∈ AOf R, Relation.ReflTransGen (Adj (wOf R) (AOf R)) s a := by
    intro a ha
    unfold AOf at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨e, he⟩ := ha
    obtain ⟨len, vs, path, h0, _, hinj, hsteps, j, hj⟩ := hpaths e
    have hr1 := hreach len vs path h0 hinj hsteps j.castSucc
    have hr2 := hreach len vs path h0 hinj hsteps j.succ
    rcases hsteps j with h1 | h1
    · rw [hj] at h1
      rcases he with he | he
      · rw [h1] at he; rw [← he]; exact hr1
      · rw [h1] at he; rw [← he]; exact hr2
    · rw [hj] at h1
      rcases he with he | he
      · rw [h1] at he; rw [← he]; exact hr2
      · rw [h1] at he; rw [← he]; exact hr1
  have hconn : Conn (wOf R) (AOf R) := by
    intro a ha b hb
    exact Relation.ReflTransGen.trans
      (hrev _ _ (hfrom a ha)) (hfrom b hb)
  refine ⟨wOf R, AOf R, s, t, hw, hsA, htA, hst, hconn, dsum_wOf R hloop, volt, hr, ?_⟩
  intro x _
  rw [← hkcl x]
  have := sum_wOf R hloop x (fun c => volt x - volt c)
  rw [this]

end Circuit

end A340708F

namespace A340708F.Enum

theorem nb_eq (c k : ℕ) : nb c k = c / 2 ^ k % 2 := by
  show (c >>> k) % 2 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem nb_le (c k : ℕ) : nb c k ≤ 1 := by
  rw [nb_eq]; omega

theorem testBit_eq (c k : ℕ) : c.testBit k = decide (nb c k = 1) := by
  rw [nb_eq]; exact Nat.testBit_eq_decide_div_mod_eq

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

theorem blt_false {a b : ℕ} (h : ¬a < b) : Nat.blt a b = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; exact h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

def Pre (C : Cls) (p b c : ℕ) : Prop := p ≤ C.P ∧ c >>> (C.P - p) = b

theorem pb_full (C : Cls) (c q : ℕ) : pb C.P c q = nb c (C.P - 1 - q) := rfl

theorem pb_pre {C : Cls} {p b c q : ℕ} (h : Pre C p b c) (hq : q < p) :
    pb p b q = nb c (C.P - 1 - q) := by
  obtain ⟨hp, hb⟩ := h
  show nb b (p - 1 - q) = _
  rw [← hb]
  show ((c >>> (C.P - p)) >>> (p - 1 - q)) % 2 = (c >>> (C.P - 1 - q)) % 2
  rw [← Nat.shiftRight_add]
  congr 2
  omega

theorem ones_cons (p b q : ℕ) (qs : List ℕ) :
    ones p b (q :: qs) = if q < p then pb p b q + ones p b qs else ones p b qs := by
  show (bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem decd_cons (p q : ℕ) (qs : List ℕ) :
    decd p (q :: qs) = if q < p then decd p qs + 1 else decd p qs := by
  show (bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem pb_le (p b q : ℕ) : pb p b q ≤ 1 := nb_le _ _

theorem ones_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) : ∀ L : List ℕ, ones p b L ≤ ones C.P c L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons]
    have ih := ones_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      omega
    · rw [if_neg hq]
      split_ifs <;> omega

theorem decd_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) :
    ∀ L : List ℕ, decd p L + ones C.P c L ≤ L.length + ones p b L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons, decd_cons]
    have ih := decd_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      simp only [List.length_cons]
      omega
    · rw [if_neg hq, if_neg hq]
      have := pb_le C.P c q
      simp only [List.length_cons]
      split_ifs <;> omega

structure WF (C : Cls) : Prop where
  vgt : 1 < C.v
  vlt : C.v < 16
  plen : C.pairs.length = C.P
  dlen : C.degs.length = C.v
  ilen : C.inc.length = C.v
  posOK : ∀ i j, i < j → j < C.v →
    pos C.v i j < C.P ∧ C.pairs.getD (pos C.v i j) (0, 0) = (i, j)
  pairOK : ∀ q, q < C.P → (C.pairs.getD q (0, 0)).1 < (C.pairs.getD q (0, 0)).2 ∧
    (C.pairs.getD q (0, 0)).2 < C.v ∧
    pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 = q
  incOK : ∀ i, i < C.v → C.inc.getD i [] =
    ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j)

theorem WF.of_wf {C : Cls} (h : wf C = true) : WF C := by
  unfold wf at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨lt_of_blt h1, lt_of_blt h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, ?_, ?_, ?_⟩
  · intro i j hij hj
    have := h6 i (lt_trans hij hj) j hj
    rw [blt_true hij] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    obtain ⟨⟨a, b⟩, c⟩ := this
    refine ⟨lt_of_blt a, ?_⟩
    exact Prod.ext (Nat.eq_of_beq_eq_true b) (Nat.eq_of_beq_eq_true c)
  · intro q hq
    obtain ⟨⟨a, b⟩, c⟩ := h7 q hq
    exact ⟨lt_of_blt a, lt_of_blt b, Nat.eq_of_beq_eq_true c⟩
  · intro i hi
    have := h8 i hi
    simpa using this

theorem getD_nil_of_le {α : Type} {l : List α} {i : ℕ} {d : α} (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem inc_len {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    (C.inc.getD i []).length ≤ C.v - 1 := by
  rw [hwf.incOK i hi, List.length_map]
  have : ((List.range C.v).filter (fun j => !(Nat.beq j i))).length < (List.range C.v).length := by
    rw [List.length_filter_lt_length_iff_exists]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp
  rw [List.length_range] at this
  omega

theorem inc_lt {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    ∀ q ∈ C.inc.getD i [], q < C.P := by
  intro q hq
  rw [hwf.incOK i hi, List.mem_map] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [List.mem_filter, List.mem_range] at hj
  obtain ⟨hjv, hne⟩ := hj
  have hji : j ≠ i := by
    intro e; subst e; simp at hne
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact (hwf.posOK i j h hjv).1
  · rw [blt_false h]
    have : j < i := by omega
    exact (hwf.posOK j i this hi).1

def BadDeg (C : Cls) (c : ℕ) : Prop :=
  ∃ i, i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0

theorem over_bad {C : Cls} (hwf : WF C) {p b c i : ℕ} (h : Pre C p b c) (ho : ovr C p b i = true) :
    i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0 := by
  have hi : i < C.v := by
    by_contra hcon
    have hcon' : C.v ≤ i := not_lt.mp hcon
    have e1 : C.inc.getD i [] = [] := getD_nil_of_le (by rw [hwf.ilen]; exact hcon')
    have e2 : C.degs.getD i 0 = 0 := getD_nil_of_le (by rw [hwf.dlen]; exact hcon')
    unfold ovr at ho
    rw [e1, e2] at ho
    simp [ones, decd] at ho
  refine ⟨hi, ?_⟩
  have h1 := ones_le h (C.inc.getD i [])
  have h2 := decd_le h (C.inc.getD i [])
  have h3 := inc_len hwf hi
  unfold ovr at ho
  rw [Bool.or_eq_true] at ho
  rcases ho with ho | ho
  · have := lt_of_blt ho
    omega
  · have := lt_of_blt ho
    change C.v - 1 - C.degs.getD i 0 <
      decd p (C.inc.getD i []) - ones p b (C.inc.getD i []) at this
    omega

def spos (C : Cls) (s k : ℕ) : ℕ :=
  upos C.v (sg s (C.pairs.getD k (0, 0)).1) (sg s (C.pairs.getD k (0, 0)).2)

theorem walk_cons (v s p b i j : ℕ) (rest : List (ℕ × ℕ)) (q : ℕ) :
    walk v s p b ((i, j) :: rest) q =
      (bif Nat.blt q p then
        bif Nat.blt (upos v (sg s i) (sg s j)) p then
          bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
            walk v s p b rest (Nat.add q 1)
          else Nat.beq (pb p b q) 1
        else false
      else false) := rfl

theorem walk_spec {C : Cls} {s p b c : ℕ} (h : Pre C p b c) :
    ∀ (rest : List (ℕ × ℕ)) (q : ℕ), walk C.v s p b rest q = true →
      ∃ k, k < rest.length ∧ q + k < p ∧
        (∀ k', k' < k → nb c (C.P - 1 - (q + k')) =
          nb c (C.P - 1 - upos C.v (sg s (rest.getD k' (0, 0)).1) (sg s (rest.getD k' (0, 0)).2))) ∧
        nb c (C.P - 1 - (q + k)) = 1 ∧
        nb c (C.P - 1 - upos C.v (sg s (rest.getD k (0, 0)).1) (sg s (rest.getD k (0, 0)).2)) = 0
  | [], q, hw => by cases hw
  | (i, j) :: rest, q, hw => by
    rw [walk_cons] at hw
    cases h1 : Nat.blt q p with
    | false => rw [h1] at hw; cases hw
    | true =>
      rw [h1] at hw
      simp only [cond_true] at hw
      have hq : q < p := lt_of_blt h1
      cases h2 : Nat.blt (upos C.v (sg s i) (sg s j)) p with
      | false => rw [h2] at hw; cases hw
      | true =>
        rw [h2] at hw
        simp only [cond_true] at hw
        have hu : upos C.v (sg s i) (sg s j) < p := lt_of_blt h2
        rw [pb_pre h hq, pb_pre h hu] at hw
        cases h3 : Nat.beq (nb c (C.P - 1 - q)) (nb c (C.P - 1 - upos C.v (sg s i) (sg s j))) with
        | true =>
          rw [h3] at hw
          simp only [cond_true] at hw
          have heq := Nat.eq_of_beq_eq_true h3
          obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h rest (q + 1) hw
          refine ⟨k + 1, by simp only [List.length_cons]; omega, by omega, ?_, ?_, ?_⟩
          · intro k' hk'
            cases k' with
            | zero => simpa using heq
            | succ k'' =>
              have := hk3 k'' (by omega)
              rw [List.getD_cons_succ]
              rw [show q + (k'' + 1) = q + 1 + k'' by omega]
              exact this
          · rw [show q + (k + 1) = q + 1 + k by omega]; exact hk4
          · rw [List.getD_cons_succ]; exact hk5
        | false =>
          rw [h3] at hw
          simp only [cond_false] at hw
          have hx : nb c (C.P - 1 - q) = 1 := Nat.eq_of_beq_eq_true hw
          have hne := Nat.ne_of_beq_eq_false h3
          have hy := nb_le c (C.P - 1 - upos C.v (sg s i) (sg s j))
          refine ⟨0, by simp, by omega, ?_, ?_, ?_⟩
          · intro k' hk'; omega
          · simpa using hx
          · simp only [List.getD_cons_zero]
            omega

def SymLt (C : Cls) (c : ℕ) : Prop :=
  ∃ s, permOK C s = true ∧ ∃ k, k < C.P ∧
    (∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k')) ∧
    nb c (C.P - 1 - k) = 1 ∧ nb c (C.P - 1 - spos C s k) = 0

theorem sym_lt {C : Cls} (hwf : WF C) {s p b c : ℕ} (h : Pre C p b c)
    (hs : symCheck C s p b = true) : SymLt C c := by
  unfold symCheck at hs
  rw [Bool.and_eq_true] at hs
  obtain ⟨hperm, hwalk⟩ := hs
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h C.pairs 0 hwalk
  refine ⟨s, hperm, k, by rw [← hwf.plen]; exact hk1, ?_, ?_, ?_⟩
  · intro k' hk'
    have := hk3 k' hk'
    simpa [spos] using this
  · simpa using hk4
  · exact hk5

def Closed (C : Cls) (B : ℕ) (exc : List ℕ) (c : ℕ) : Prop :=
  BadDeg C c ∨ SymLt C c ∨ leafCheck C B exc c = true

theorem nodeStep_stop {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} {p b c hi hj : ℕ}
    {certs r : List ℕ} (h : Pre C p b c) (hs : nodeStep C p b hi hj certs = Step.stop r) :
    Closed C B exc c := by
  unfold nodeStep at hs
  cases ho : (ovr C p b hi || ovr C p b hj) with
  | true =>
    rw [Bool.or_eq_true] at ho
    rcases ho with ho | ho
    · exact Or.inl ⟨hi, over_bad hwf h ho⟩
    · exact Or.inl ⟨hj, over_bad hwf h ho⟩
  | false =>
    rw [ho] at hs
    simp only [cond_false] at hs
    cases certs with
    | nil => cases hs
    | cons c' cs =>
      simp only at hs
      cases hm : Nat.beq (Nat.mod c' 1048576) 0 with
      | false => rw [hm] at hs; cases hs
      | true =>
        rw [hm] at hs
        simp only [cond_true] at hs
        cases hsym : symCheck C (Nat.div c' 1048576) p b with
        | false => rw [hsym] at hs; cases hs
        | true => exact Or.inr (Or.inl (sym_lt hwf h hsym))

theorem visit_sound {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (p b hi hj : ℕ) (certs certs' : List ℕ),
      visit C B exc ps p b hi hj certs = some certs' → p + ps.length = C.P →
      ∀ c, c >>> (C.P - p) = b → Closed C B exc c
  | [], p, b, hi, hj, certs, certs', hv, hlen, c, hpre => by
    have hpP : p = C.P := by simpa using hlen
    rw [visit] at hv
    cases hn : nodeStep C p b hi hj certs with
    | stop r => exact nodeStep_stop hwf ⟨by omega, hpre⟩ hn
    | fail => rw [hn] at hv; cases hv
    | cont certs1 =>
      rw [hn] at hv
      simp only at hv
      cases hl : leafCheck C B exc b with
      | false => rw [hl] at hv; cases hv
      | true =>
        have hcb : c = b := by
          rw [← hpre, hpP, Nat.sub_self]; rfl
        rw [hcb]
        exact Or.inr (Or.inr hl)
  | (i, j) :: rest, p, b, hi, hj, certs, certs', hv, hlen, c, hpre => by
    have hlen' : p + 1 + rest.length = C.P := by
      simp only [List.length_cons] at hlen; omega
    rw [visit] at hv
    cases hn : nodeStep C p b hi hj certs with
    | stop r => exact nodeStep_stop hwf ⟨by omega, hpre⟩ hn
    | fail => rw [hn] at hv; cases hv
    | cont certs1 =>
      rw [hn] at hv
      simp only at hv
      have hd : c >>> (C.P - (p + 1)) = 2 * b ∨ c >>> (C.P - (p + 1)) = 2 * b + 1 := by
        have e : C.P - p = (C.P - (p + 1)) + 1 := by omega
        rw [e, Nat.shiftRight_succ] at hpre
        omega
      cases h0 : visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs1 with
      | none => rw [h0] at hv; cases hv
      | some c1 =>
        rw [h0] at hv
        simp only at hv
        rcases hd with hd | hd
        · exact visit_sound hwf rest (p + 1) (2 * b) i j certs1 c1 h0 hlen' c hd
        · exact visit_sound hwf rest (p + 1) (2 * b + 1) i j c1 certs' hv hlen' c hd

def RootOK (C : Cls) (B : ℕ) (exc : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ certs certs', visit C B exc (C.pairs.drop r.1) r.1 r.2.1 r.2.2.1 r.2.2.2 certs = some certs'

def RootsOK (C : Cls) (B : ℕ) (exc : List ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ r ∈ l, RootOK C B exc r

theorem visitList_ok {C : Cls} {B : ℕ} {exc : List ℕ} :
    ∀ (roots : List (ℕ × ℕ × ℕ × ℕ)) (certs : List ℕ),
      visitList C B exc roots certs = true → RootsOK C B exc roots
  | [], _, _, r, hr => by cases hr
  | (p, b, hi, hj) :: rest, certs, h, r, hr => by
    rw [visitList] at h
    cases hv : visit C B exc (C.pairs.drop p) p b hi hj certs with
    | none => rw [hv] at h; cases h
    | some c1 =>
      rw [hv] at h
      simp only at h
      rcases List.mem_cons.mp hr with hr' | hr'
      · subst hr'; exact ⟨certs, c1, hv⟩
      · exact visitList_ok rest c1 h r hr'

theorem RootsOK.of_chk {C : Cls} {B : ℕ} {exc : List ℕ}
    {ch : List (ℕ × ℕ × ℕ × ℕ) × List ℕ} (h : chk C B exc ch = true) : RootsOK C B exc ch.1 :=
  visitList_ok _ _ h

theorem RootsOK.append {C : Cls} {B : ℕ} {exc : List ℕ} {l1 l2 : List (ℕ × ℕ × ℕ × ℕ)}
    (h1 : RootsOK C B exc l1) (h2 : RootsOK C B exc l2) : RootsOK C B exc (l1 ++ l2) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

theorem tiles_cover (P : ℕ) : ∀ (roots : List (ℕ × ℕ × ℕ × ℕ)) (nxt : ℕ),
    tiles P roots nxt = true → ∀ c, nxt ≤ c → c < 2 ^ P →
      ∃ r ∈ roots, r.1 ≤ P ∧ c >>> (P - r.1) = r.2.1
  | [], nxt, h, c, h1, h2 => by
    have : nxt = 2 ^ P := Nat.eq_of_beq_eq_true h
    omega
  | (p, b, hi, hj) :: rest, nxt, h, c, h1, h2 => by
    have h' : (Nat.ble p P && Nat.beq (Nat.shiftLeft b (Nat.sub P p)) nxt &&
        tiles P rest (Nat.shiftLeft (Nat.add b 1) (Nat.sub P p))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨ha, hb⟩, hc⟩ := h'
    have hpP : p ≤ P := Nat.le_of_ble_eq_true ha
    have hlo : b <<< (P - p) = nxt := Nat.eq_of_beq_eq_true hb
    by_cases hlt : c < (b + 1) <<< (P - p)
    · refine ⟨(p, b, hi, hj), List.mem_cons_self, hpP, ?_⟩
      show c >>> (P - p) = b
      rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.shiftLeft_eq] at hlo hlt
      exact Nat.div_eq_of_lt_le (by omega) hlt
    · obtain ⟨r, hr, hr2⟩ := tiles_cover P rest _ hc c (not_lt.mp hlt) h2
      exact ⟨r, List.mem_cons_of_mem _ hr, hr2⟩

theorem allClosed {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} {roots : List (ℕ × ℕ × ℕ × ℕ)}
    (ht : tiles C.P roots 0 = true) (hr : RootsOK C B exc roots) :
    ∀ c, c < 2 ^ C.P → Closed C B exc c := by
  intro c hc
  obtain ⟨r, hrm, hrP, hpre⟩ := tiles_cover C.P roots 0 ht c (Nat.zero_le _) hc
  obtain ⟨certs, certs', hv⟩ := hr r hrm
  refine visit_sound hwf _ _ _ _ _ certs certs' hv ?_ c hpre
  rw [List.length_drop, hwf.plen]
  omega

end A340708F.Enum

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

structure Lab (C : Cls) (w : V → V → ℕ) (A : Finset V) (e : ℕ → V) : Prop where
  inj : ∀ i, i < C.v → ∀ j, j < C.v → e i = e j → i = j
  mem : ∀ x, x ∈ A ↔ ∃ i, i < C.v ∧ e i = x
  deg : ∀ i, i < C.v → deg w A (e i) = C.degs.getD i 0

def IsCode (C : Cls) (w : V → V → ℕ) (e : ℕ → V) (c : ℕ) : Prop :=
  c < 2 ^ C.P ∧ ∀ i j, i < j → j < C.v → nb c (C.P - 1 - pos C.v i j) = w (e i) (e j)

theorem nbeq_iff (j i : ℕ) : (!(Nat.beq j i)) = true ↔ j ≠ i := by
  cases h : Nat.beq j i with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false => simp [Nat.ne_of_beq_eq_false h]

theorem code_upos {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hw : Symm w)
    (hc : IsCode C w e c) {i j : ℕ} (hi : i < C.v) (hj : j < C.v) (hij : i ≠ j) :
    nb c (C.P - 1 - upos C.v i j) = w (e i) (e j) := by
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact hc.2 i j h hj
  · rw [blt_false h]
    have h' : j < i := by omega
    rw [hw (e i) (e j)]
    exact hc.2 j i h' hi

theorem Lab.memA {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) : e i ∈ A := (hl.mem _).mpr ⟨i, hi, rfl⟩

theorem erase_eq {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) :
    A.erase (e i) = (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).toFinset := by
  ext x
  simp only [Finset.mem_erase, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    nbeq_iff, hl.mem]
  constructor
  · rintro ⟨hne, k, hk, rfl⟩
    exact ⟨k, ⟨hk, fun h => hne (by rw [h])⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
    exact ⟨fun h => hji (hl.inj j hj i hi h), j, hj, rfl⟩

theorem nodup_others {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e)
    (i : ℕ) : (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro x hx y hy hxy
  rw [List.mem_filter, List.mem_range] at hx hy
  exact hl.inj x hx.1 y hy.1 hxy

theorem ones_full (C : Cls) (c : ℕ) : ∀ L : List ℕ, (∀ q ∈ L, q < C.P) →
    ones C.P c L = (L.map (fun q => nb c (C.P - 1 - q))).sum
  | [], _ => rfl
  | q :: qs, h => by
    rw [ones_cons, if_pos (h q List.mem_cons_self), pb_full,
      ones_full C c qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    simp

theorem deg_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) {i : ℕ} (hi : i < C.v) :
    deg w A (e i) = ones C.P c (C.inc.getD i []) := by
  rw [ones_full C c _ (inc_lt hwf hi), hwf.incOK i hi]
  unfold deg
  rw [erase_eq hl hi, List.sum_toFinset _ (nodup_others hl i), List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro j hj
  rw [List.mem_filter, List.mem_range, nbeq_iff] at hj
  simp only [Function.comp]
  exact (code_upos hw hc hi hj.1 (Ne.symm hj.2)).symm

theorem not_bad {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) : ¬BadDeg C c := by
  rintro ⟨i, hi, hne⟩
  exact hne (by rw [← deg_code hwf hw hl hc hi, hl.deg i hi])

theorem exists_bits : ∀ (P : ℕ) (β : ℕ → ℕ), (∀ q, q < P → β q ≤ 1) →
    ∃ c, c < 2 ^ P ∧ ∀ q, q < P → nb c (P - 1 - q) = β q := by
  intro P
  induction P with
  | zero => intro β _; exact ⟨0, by simp, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ P ih =>
    intro β hβ
    obtain ⟨c0, hc0, hb⟩ := ih β (fun q hq => hβ q (by omega))
    have hP := hβ P (by omega)
    refine ⟨2 * c0 + β P, by rw [pow_succ]; omega, ?_⟩
    intro q hq
    by_cases hqP : q = P
    · subst hqP
      rw [show q + 1 - 1 - q = 0 by omega, nb_eq]
      simp only [pow_zero, Nat.div_one]
      omega
    · have hq' : q < P := by omega
      rw [show P + 1 - 1 - q = 1 + (P - 1 - q) by omega]
      show ((2 * c0 + β P) >>> (1 + (P - 1 - q))) % 2 = β q
      rw [Nat.shiftRight_add]
      have : (2 * c0 + β P) >>> 1 = c0 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      rw [this]
      exact hb q hq'

theorem exists_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    (hs : Simple w A) (hl : Lab C w A e) : ∃ c, IsCode C w e c := by
  obtain ⟨c, hc, hb⟩ := exists_bits C.P
    (fun q => w (e (C.pairs.getD q (0, 0)).1) (e (C.pairs.getD q (0, 0)).2)) (by
      intro q hq
      obtain ⟨h1, h2, _⟩ := hwf.pairOK q hq
      refine hs _ (hl.memA (lt_trans h1 h2)) _ (hl.memA h2) ?_
      intro h
      have := hl.inj _ (lt_trans h1 h2) _ h2 h
      omega)
  refine ⟨c, hc, ?_⟩
  intro i j hij hj
  obtain ⟨h1, h2⟩ := hwf.posOK i j hij hj
  rw [hb _ h1, h2]

theorem perm_facts {C : Cls} {s : ℕ} (h : permOK C s = true) :
    (∀ i, i < C.v → sg s i < C.v ∧ C.degs.getD (sg s i) 0 = C.degs.getD i 0) ∧
    (∀ i, i < C.v → ∀ j, j < C.v → sg s i = sg s j → i = j) := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ⟨lt_of_blt (h1 i hi).1, Nat.eq_of_beq_eq_true (h1 i hi).2⟩, ?_⟩
  intro i hi j hj hij
  rcases h2 i hi j hj with h | h
  · exact Nat.eq_of_beq_eq_true h
  · rw [hij] at h
    have : Nat.beq (sg s j) (sg s j) = true := by simp
    rw [this] at h
    simp at h

theorem lab_perm {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {s : ℕ}
    (hl : Lab C w A e) (hp : permOK C s = true) : Lab C w A (fun i => e (sg s i)) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj h
    exact p2 i hi j hj (hl.inj _ (p1 i hi).1 _ (p1 j hj).1 h)
  · intro x
    rw [hl.mem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have himg : (Finset.range C.v).image (sg s) = Finset.range C.v := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨i, hi, rfl⟩ := hy
          exact Finset.mem_range.mpr (p1 i (Finset.mem_range.mp hi)).1
        · rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          exact p2 a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
      have hk' : k ∈ (Finset.range C.v).image (sg s) := by
        rw [himg]; exact Finset.mem_range.mpr hk
      rw [Finset.mem_image] at hk'
      obtain ⟨i, hi, hik⟩ := hk'
      exact ⟨i, Finset.mem_range.mp hi, by rw [hik]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨sg s i, (p1 i hi).1, rfl⟩
  · intro i hi
    rw [hl.deg _ (p1 i hi).1, (p1 i hi).2]

theorem code_perm {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P) : nb c' (C.P - 1 - k) = nb c (C.P - 1 - spos C s k) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK k hk
  have hi : (C.pairs.getD k (0, 0)).1 < C.v := lt_trans h1 h2
  have := hc'.2 _ _ h1 h2
  rw [h3] at this
  rw [this]
  unfold spos
  rw [code_upos hw hc (p1 _ hi).1 (p1 _ h2).1]
  intro h
  have := p2 _ hi _ h2 h
  omega

theorem lt_of_symLt {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P)
    (h1 : ∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k'))
    (h2 : nb c (C.P - 1 - k) = 1) (h3 : nb c (C.P - 1 - spos C s k) = 0) : c' < c := by
  refine Nat.lt_of_testBit (C.P - 1 - k) ?_ ?_ ?_
  · rw [testBit_eq, code_perm hwf hw hp hc hc' hk, h3]; rfl
  · rw [testBit_eq, h2]; rfl
  · intro j hj
    by_cases hjP : j < C.P
    · have hk' : C.P - 1 - j < k := by omega
      have e1 := code_perm hwf hw hp hc hc' (k := C.P - 1 - j) (by omega)
      have e2 := h1 (C.P - 1 - j) hk'
      rw [show C.P - 1 - (C.P - 1 - j) = j by omega] at e1 e2
      rw [testBit_eq, testBit_eq, e1, ← e2]
    · have hP : 2 ^ C.P ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc'.1 hP),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc.1 hP)]

theorem class_closed {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) : ∀ (c : ℕ) (e : ℕ → V), Lab C w A e → IsCode C w e c →
      ∃ e' c', Lab C w A e' ∧ IsCode C w e' c' ∧ leafCheck C B exc c' = true := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro e hl hc
    rcases hall c hc.1 with hbad | hsym | hleaf
    · exact absurd hbad (not_bad hwf hw hl hc)
    · obtain ⟨s, hp, k, hk, h1, h2, h3⟩ := hsym
      have hl' := lab_perm hl hp
      obtain ⟨c', hc'⟩ := exists_code hwf hs hl'
      exact ih c' (lt_of_symLt hwf hw hp hc hc' hk h1 h2 h3) _ hl' hc'
    · exact ⟨e, c, hl, hc, hleaf⟩

theorem tri_range' (w : V → V → ℕ) (e : ℕ → V) : ∀ (n k : ℕ),
    tri w ((List.range' k n).map e) =
      (List.range' k n).map (fun i => (List.range' (i + 1) (k + n - 1 - i)).map (fun j => w (e i) (e j)))
  | 0, k => rfl
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, List.map_cons]
    show ((List.range' (k + 1) n).map e).map (w (e k)) :: tri w ((List.range' (k + 1) n).map e) = _
    rw [tri_range' w e n (k + 1), List.map_map]
    congr 1
    · rw [show k + (n + 1) - 1 - k = n by omega]; rfl
    · refine List.map_congr_left ?_
      intro i _
      rw [show k + 1 + n - 1 - i = k + (n + 1) - 1 - i by omega]

theorem rowsOf_eq {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hc : IsCode C w e c) :
    rowsOf C.v C.P c = tri w ((List.range' 0 C.v).map e) := by
  rw [tri_range', rowsOf, List.range_eq_range']
  refine List.map_congr_left ?_
  intro i hi
  have hiv : i < C.v := by
    have := List.mem_range'_1.mp hi; omega
  unfold rowOf
  rw [show 0 + C.v - 1 - i = C.v - 1 - i by omega]
  refine List.map_congr_left ?_
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  exact hc.2 i j (by omega) (by omega)

theorem tauLe_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) :
    tau w A (e 0) ≤ (B : ℤ) := by
  have hv := hwf.vgt
  have h0 : e 0 ∈ A := hl.memA (by omega)
  set rest := (List.range' 1 (C.v - 1)).map e with hrest
  have hrange : List.range' 0 C.v = 0 :: List.range' 1 (C.v - 1) := by
    have : C.v = (C.v - 1) + 1 := by omega
    rw [this, List.range'_succ]; simp
  have hrows : rowsOf C.v C.P c = rest.map (fun a => w a (e 0)) :: tri w rest := by
    rw [rowsOf_eq hc, hrange, List.map_cons]
    show rest.map (w (e 0)) :: tri w rest = _
    congr 1
    refine List.map_congr_left ?_
    intro a _
    exact hw (e 0) a
  have hmem : ∀ x, x ∈ rest ↔ ∃ j, 1 ≤ j ∧ j < C.v ∧ e j = x := by
    intro x
    rw [hrest, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := List.mem_range'_1.mp hj
      exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      exact ⟨j, List.mem_range'_1.mpr (by omega), rfl⟩
  have hnd : rest.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy hxy
    have hx' := List.mem_range'_1.mp hx
    have hy' := List.mem_range'_1.mp hy
    exact hl.inj x (by omega) y (by omega) hxy
  have hne : rest ≠ [] := by
    intro h
    have : rest.length = 0 := by rw [h]; rfl
    rw [hrest, List.length_map, List.length_range'] at this
    omega
  have hlen : rest.length ≤ C.v := by
    rw [hrest, List.length_map, List.length_range']; omega
  have hfin : rest.toFinset = A.erase (e 0) := by
    ext x
    rw [List.mem_toFinset, hmem, Finset.mem_erase, hl.mem]
    constructor
    · rintro ⟨j, h1, h2, rfl⟩
      refine ⟨fun h => ?_, j, h2, rfl⟩
      have := hl.inj j h2 0 (by omega) h
      omega
    · rintro ⟨hne0, j, hj, rfl⟩
      refine ⟨j, ?_, hj, rfl⟩
      by_contra hcon
      have : j = 0 := by omega
      exact hne0 (by rw [this])
  have hspec := detQ_spec C.v rest (fun a => w a (e 0)) w hnd hne hlen
    (fun a _ b _ => hw a b)
  unfold tauLe at ht
  rw [hrows] at ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨_, hle⟩ := ht
  have hle' : (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 ≤
      B * (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 := Nat.le_of_ble_eq_true hle
  obtain ⟨hpos, hval⟩ := hspec
  rw [tau_eq_detW h0, ← hfin]
  have hposZ : (0 : ℤ) < ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hpos
  have hleZ : ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 : ℤ) ≤
      (B : ℤ) * ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hle'
  rw [← hval] at hleZ
  exact le_of_mul_le_mul_right hleZ hposZ

theorem exists_perm_map {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (l₂ : List β) (l : List α), (l.map g).Perm l₂ → ∃ l' : List α, l'.Perm l ∧ l'.map g = l₂
  | [], l, h => by
    have h1 := h.length_eq
    simp only [List.length_map, List.length_nil] at h1
    have : l = [] := List.eq_nil_of_length_eq_zero h1
    exact ⟨[], by rw [this], rfl⟩
  | x :: l₂, l, h => by
    have hx : x ∈ l.map g := h.symm.subset List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 : ((l.erase a).map g).Perm l₂ := by
      have h3 : (g a :: (l.erase a).map g).Perm (g a :: l₂) := (h1.map g).symm.trans h
      exact List.Perm.cons_inv h3
    obtain ⟨l'', hp, hm⟩ := exists_perm_map g l₂ (l.erase a) h2
    exact ⟨a :: l'', (hp.cons a).trans h1.symm, by rw [List.map_cons, hm]⟩

theorem exists_lab {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V}
    (hd : degs w A = (C.degs : Multiset ℕ)) : ∃ e, Lab C w A e := by
  have hperm : (A.toList.map (deg w A)).Perm C.degs := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact hd
  obtain ⟨l, hlp, hlm⟩ := exists_perm_map (deg w A) C.degs A.toList hperm
  have hlen : l.length = C.v := by
    rw [← hwf.dlen, ← hlm, List.length_map]
  have hnd : l.Nodup := hlp.nodup_iff.mpr A.nodup_toList
  have hne : l ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; have := hwf.vgt; omega
  obtain ⟨x0, _⟩ := List.exists_mem_of_ne_nil l hne
  refine ⟨fun i => l.getD i x0, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  · intro x
    rw [← Finset.mem_toList, ← hlp.mem_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, List.getD_eq_getElem _ _ hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩
  · intro i hi
    have hi' : i < l.length := by omega
    show deg w A (l.getD i x0) = C.degs.getD i 0
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by rw [hwf.dlen]; exact hi)]
    have : (l.map (deg w A))[i]'(by rw [List.length_map]; exact hi') = deg w A l[i] := by
      simp
    rw [← this]
    congr 1

theorem class_bound {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) {g : V} (hg : g ∈ A) :
    tau w A g ≤ (B : ℤ) ∨ ∃ e c, Lab C w A e ∧ IsCode C w e c ∧ c ∈ exc := by
  obtain ⟨e, hl⟩ := exists_lab hwf hd
  obtain ⟨c, hc⟩ := exists_code hwf hs hl
  obtain ⟨e', c', hl', hc', hleaf⟩ := class_closed hwf hall hw hs c e hl hc
  unfold leafCheck at hleaf
  rw [Bool.or_eq_true] at hleaf
  rcases hleaf with h | h
  · left
    rw [tau_ground hw hg (hl'.memA (i := 0) (by have := hwf.vgt; omega))]
    exact tauLe_sound hwf hw hl' hc' h
  · right
    exact ⟨e', c', hl', hc', by simpa using h⟩

theorem exc_tau {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) {g : V}
    (hg : g ∈ A) : tau w A g ≤ (B : ℤ) := by
  rw [tau_ground hw hg (hl.memA (i := 0) (by have := hwf.vgt; omega))]
  exact tauLe_sound hwf hw hl hc ht

theorem pairsOK_get (C : Cls) (T c : ℕ) : ∀ (ps : List (ℕ × ℕ)) (cs : List (ℕ × ℕ × List ℕ)),
    pairsOK C T c ps cs = true → ∀ k, k < ps.length →
      ∃ cert, pairOK C T c (ps.getD k (0, 0)).1 (ps.getD k (0, 0)).2 cert = true
  | [], _, _, k, hk => by simp at hk
  | (a, b) :: ps, [], h, _, _ => by cases h
  | (a, b) :: ps, cert :: cs, h, k, hk => by
    have h' : (pairOK C T c a b cert && pairsOK C T c ps cs) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => exact ⟨cert, by simpa using h'.1⟩
    | succ k' =>
      have := pairsOK_get C T c ps cs h'.2 k' (by simp only [List.length_cons] at hk; omega)
      simpa using this

theorem degSum_cons (C : Cls) (c i j : ℕ) (js : List ℕ) :
    degSum C c i (j :: js) = if j = i then degSum C c i js
      else nb c (C.P - 1 - upos C.v i j) + degSum C c i js := by
  show (bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)) = _
  cases h : Nat.beq j i with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [if_neg (Nat.ne_of_beq_eq_false h)]; rfl

theorem lapSum_cons (C : Cls) (c : ℕ) (ys : List ℕ) (i j : ℕ) (js : List ℕ) :
    lapSum C c ys i (j :: js) = if j = i then lapSum C c ys i js
      else nb c (C.P - 1 - upos C.v i j) * ys.getD j 0 + lapSum C c ys i js := by
  show (bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)) = _
  cases h : Nat.beq j i with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [if_neg (Nat.ne_of_beq_eq_false h)]; rfl

theorem lap_list {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hw : Symm w)
    (hc : IsCode C w e c) (ys : List ℕ) {i : ℕ} (hi : i < C.v) :
    ∀ J : List ℕ, (∀ k ∈ J, k < C.v) →
      ((degSum C c i J : ℕ) : ℤ) * (ys.getD i 0 : ℤ) - ((lapSum C c ys i J : ℕ) : ℤ) =
        (J.map (fun k => (w (e i) (e k) : ℤ) * ((ys.getD i 0 : ℤ) - (ys.getD k 0 : ℤ)))).sum
  | [], _ => by simp [degSum, lapSum]
  | j :: js, h => by
    have ih := lap_list hw hc ys hi js (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [degSum_cons, lapSum_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases hji : j = i
    · rw [if_pos hji, if_pos hji, hji]; ring
    · rw [if_neg hji, if_neg hji,
        code_upos hw hc hi (h j List.mem_cons_self) (Ne.symm hji)]
      push_cast
      ring

theorem pairOK_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    {c T a b : ℕ} {cert : ℕ × ℕ × List ℕ} (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c)
    (ha : a < C.v) (hb : b < C.v) (hab : a ≠ b) (hok : pairOK C T c a b cert = true) {r : ℚ}
    (hr : IsRes w A (e a) (e b) r) : r.den ≤ T := by
  obtain ⟨D, q, ys⟩ := cert
  unfold pairOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hD, hq⟩, hqT⟩, hyab⟩, hdiv⟩, hrows⟩ := hok
  have hD' : 0 < D := lt_of_blt hD
  have hq' : 0 < q := lt_of_blt hq
  have hqT' : q ≤ T := Nat.le_of_ble_eq_true hqT
  have hyab' : ys.getD b 0 ≤ ys.getD a 0 := Nat.le_of_ble_eq_true hyab
  have hdiv' : (q * (ys.getD a 0 - ys.getD b 0)) % D = 0 := Nat.eq_of_beq_eq_true hdiv

  classical
  let ι : V → ℕ := fun x => if h : ∃ k, k < C.v ∧ e k = x then Classical.choose h else 0
  have hι : ∀ k, k < C.v → ι (e k) = k := by
    intro k hk
    have hex : ∃ k', k' < C.v ∧ e k' = e k := ⟨k, hk, rfl⟩
    have hspec := Classical.choose_spec hex
    show (if h : ∃ k', k' < C.v ∧ e k' = e k then Classical.choose h else 0) = k
    rw [dif_pos hex]
    exact hl.inj _ hspec.1 _ hk hspec.2
  let y : V → ℤ := fun x => (ys.getD (ι x) 0 : ℤ)
  have hy : ∀ k, k < C.v → y (e k) = (ys.getD k 0 : ℤ) := by
    intro k hk
    show ((ys.getD (ι (e k)) 0 : ℕ) : ℤ) = _
    rw [hι k hk]
  have hA : A = (Finset.range C.v).image e := by
    ext x
    rw [hl.mem, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  have hsum : ∀ i, i < C.v → (∑ x ∈ A, (w (e i) x : ℤ) * (y (e i) - y x)) =
      ((degSum C c i (List.range C.v) : ℕ) : ℤ) * (ys.getD i 0 : ℤ) -
        ((lapSum C c ys i (List.range C.v) : ℕ) : ℤ) := by
    intro i hi
    rw [lap_list hw hc ys hi (List.range C.v) (fun k hk => List.mem_range.mp hk), hA,
      Finset.sum_image (fun x hx z hz hxz =>
        hl.inj x (Finset.mem_range.mp hx) z (Finset.mem_range.mp hz) hxz),
      ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    refine List.map_congr_left ?_
    intro k hk
    rw [hy i hi, hy k (List.mem_range.mp hk)]
  have hpot : ∀ x ∈ A, x ≠ e b →
      (∑ z ∈ A, (w x z : ℤ) * (y x - y z)) = if x = e a then (D : ℤ) else 0 := by
    intro x hx hxb
    obtain ⟨i, hi, rfl⟩ := (hl.mem x).mp hx
    have hib : i ≠ b := fun h => hxb (by rw [h])
    rw [hsum i hi]
    rcases hrows i hi with h | h
    · exact absurd (Nat.eq_of_beq_eq_true h) hib
    · have h' := Nat.eq_of_beq_eq_true h
      have h'' : degSum C c i (List.range C.v) * ys.getD i 0 =
          lapSum C c ys i (List.range C.v) + (bif Nat.beq i a then D else 0) := h'
      by_cases hia : i = a
      · subst hia
        have : Nat.beq i i = true := by simp
        rw [this] at h''
        simp only [cond_true] at h''
        rw [if_pos rfl]
        have hz : ((degSum C c i (List.range C.v) * ys.getD i 0 : ℕ) : ℤ) =
            ((lapSum C c ys i (List.range C.v) + D : ℕ) : ℤ) := by rw [h'']
        push_cast at hz
        linarith
      · have hne : e i ≠ e a := fun h => hia (hl.inj i hi a ha h)
        have hbeq : Nat.beq i a = false := by
          cases hh : Nat.beq i a with
          | true => exact absurd (Nat.eq_of_beq_eq_true hh) hia
          | false => rfl
        rw [hbeq] at h''
        simp only [cond_false, Nat.add_zero] at h''
        rw [if_neg hne]
        have hz : ((degSum C c i (List.range C.v) * ys.getD i 0 : ℕ) : ℤ) =
            ((lapSum C c ys i (List.range C.v) : ℕ) : ℤ) := by rw [h'']
        push_cast at hz
        linarith
  have hea : e a ∈ A := hl.memA ha
  have heb : e b ∈ A := hl.memA hb
  have hne : e a ≠ e b := fun h => hab (hl.inj a ha b hb h)
  have hmain := res_of_potential hw hea heb hne y (D : ℤ) hpot hr
  rw [hy a ha, hy b hb] at hmain
  obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero hdiv'
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have hzq : (q : ℚ) * r = ((z : ℤ) : ℚ) := by
    have h1 : ((q * (ys.getD a 0 - ys.getD b 0) : ℕ) : ℚ) = ((D * z : ℕ) : ℚ) := by rw [hz]
    rw [Nat.cast_mul, Nat.cast_sub hyab', Nat.cast_mul] at h1
    have h2 : (D : ℚ) * r = (ys.getD a 0 : ℚ) - (ys.getD b 0 : ℚ) := by
      rw [show ((D : ℤ) : ℚ) = (D : ℚ) from by norm_cast] at hmain
      rw [hmain]; push_cast; ring
    have h3 : (D : ℚ) * ((q : ℚ) * r) = (D : ℚ) * (z : ℚ) := by
      rw [← h1, ← h2]; ring
    have := mul_left_cancel₀ hDq h3
    rw [this]; norm_cast
  have hdvd := den_dvd_of_mul_eq_int hq' hzq
  exact le_trans (Nat.le_of_dvd hq' hdvd) hqT'

theorem excOK_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    {c T : ℕ} {certs : List (ℕ × ℕ × List ℕ)} (hw : Symm w) (hl : Lab C w A e)
    (hc : IsCode C w e c) (hok : excOK C T c certs = true) {s t : V} (hs : s ∈ A) (ht : t ∈ A)
    (hst : s ≠ t) {r : ℚ} (hr : IsRes w A s t r) : r.den ≤ T := by
  obtain ⟨i, hi, rfl⟩ := (hl.mem s).mp hs
  obtain ⟨j, hj, rfl⟩ := (hl.mem t).mp ht
  have hij : i ≠ j := fun h => hst (by rw [h])
  have key : ∀ a b, a < b → b < C.v → ∀ r', IsRes w A (e a) (e b) r' → r'.den ≤ T := by
    intro a b hab hb r' hr'
    obtain ⟨h1, h2⟩ := hwf.posOK a b hab hb
    obtain ⟨cert, hcert⟩ := pairsOK_get C T c C.pairs certs hok (pos C.v a b)
      (by rw [hwf.plen]; exact h1)
    rw [h2] at hcert
    exact pairOK_sound hwf hw hl hc (lt_trans hab hb) hb (by omega) hcert hr'
  by_cases h : i < j
  · exact key i j h hj r hr
  · exact key j i (by omega) hi r (hr.swap hst)

end Enum

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

def ExcOK (C : Cls) (Bmax T c : ℕ) : Prop :=
  tauLe C Bmax c = true ∧ ∃ certs, excOK C T c certs = true

theorem excs_nil {P : ℕ → Prop} : ∀ c ∈ ([] : List ℕ), P c :=
  fun _ h => absurd h List.not_mem_nil

theorem excs_cons {P : ℕ → Prop} {a : ℕ} {l : List ℕ} (h : P a) (ht : ∀ c ∈ l, P c) :
    ∀ c ∈ a :: l, P c :=
  List.forall_mem_cons.mpr ⟨h, ht⟩

theorem class_sb {C : Cls} (hwf : wf C = true) {B Bmax T S : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hB : B ≤ S) (hBm : Bmax ≤ S) (w : V → V → ℕ) (A : Finset V) (g : V) (hw : Symm w)
    (hs : Simple w A) (hg : g ∈ A) (hd : degs w A = (C.degs : Multiset ℕ)) :
    tau w A g ≤ (S : ℤ) := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd hg with h | ⟨e, c, hl, hc, hmem⟩
  · have : (B : ℤ) ≤ (S : ℤ) := by exact_mod_cast hB
    exact le_trans h this
  · have h := exc_tau (WF.of_wf hwf) hw hl hc (hexc c hmem).1 hg
    have : (Bmax : ℤ) ≤ (S : ℤ) := by exact_mod_cast hBm
    exact le_trans h this

theorem class_den {C : Cls} (hwf : wf C = true) {B Bmax T : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hBT : B ≤ T) {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) (hsA : s ∈ A) (htA : t ∈ A)
    (hst : s ≠ t) (hc : Conn w A) (hr : IsRes w A s t r) : r.den ≤ T := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd htA with h | ⟨e, c, hl, hcode, hmem⟩
  · exact le_trans (den_le_of_tau_le hw hsA htA hst hc hr h) hBT
  · obtain ⟨_, certs, hok⟩ := hexc c hmem
    exact excOK_sound (WF.of_wf hwf) hw hl hcode hok hsA htA hst hr

end Enum

end A340708F

namespace A340708F.Enum

def fld (x i4 : Nat) : Nat := Nat.mod (Nat.shiftRight x i4) 16

def packL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (Nat.mul 16 (packL l))

def swp (s a4 b4 : Nat) : Nat :=
  Nat.add (Nat.sub s (Nat.add (Nat.shiftLeft (fld s a4) a4) (Nat.shiftLeft (fld s b4) b4)))
    (Nat.add (Nat.shiftLeft (fld s b4) a4) (Nat.shiftLeft (fld s a4) b4))

def expd : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | fuel + 1, sw, s =>
    bif Nat.beq sw 0 then s
    else expd fuel (Nat.shiftRight sw 8)
      (swp s (Nat.mul 4 (Nat.mod sw 16)) (Nat.mul 4 (Nat.mod (Nat.shiftRight sw 4) 16)))

def idp : Nat := 18364758544493064720

def enc (v i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul 4 i) (Nat.shiftLeft (Nat.mul 4 j) 6))
    (Nat.shiftLeft (bif Nat.beq (Nat.add j 1) v then Nat.sub (Nat.sub v 1) i else 0) 12)

def fpL (v : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (i, j) :: rest => enc v i j :: fpL v rest

def bitsF (c : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => nb c k :: bitsF c n (Nat.sub k 1)

def mixRow (S : Nat) : List Nat → List Nat → List Nat
  | x :: xs, a :: as => Nat.add (Nat.mul S x) a :: mixRow S xs as
  | _, _ => []

def zeros : Nat → List (List Nat)
  | 0 => []
  | n + 1 => List.replicate n 0 :: zeros n

inductive St where
  | start
  | run (fuel acc S : Nat) (mus : List Nat) (A : List (List Nat))
  | done (r : Bool)

def stepBits (v B : Nat) (bits : List Nat) : St → St
  | St.start => St.run v 1 1 bits (zeros (Nat.sub v 1))
  | St.run (fuel + 1) acc S (m0 :: ms) (a :: as) =>
    bif Nat.beq (Nat.add m0 (sumL (mixRow S bits a))) 0 then St.done (Nat.blt 0 acc) else
    match ms with
    | [] => St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))
    | _ :: _ =>
      St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S bits a))) (Nat.sub ms.length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S bits a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S bits a))) m0 ms (mixRow S bits a))
        (elimRows (Nat.add m0 (sumL (mixRow S bits a))) (mixRow S bits a) as)
  | St.run _ _ _ _ _ => St.done false
  | St.done r => St.done r

def resOf : St → Bool
  | St.done r => r
  | _ => false

def stepE (v B b' e : Nat) (st : St) : St :=
  bif Nat.beq (Nat.shiftRight e 12) 0 then st
  else stepBits v B (bitsF b' (Nat.shiftRight e 12) (Nat.sub (Nat.shiftRight e 12) 1)) st

def leafG (C : Cls) (B : Nat) (exc : List Nat) (b : Nat) (st : St) : Bool :=
  resOf (stepBits C.v B [] st) || exc.contains b

def certStep (C : Cls) (p b : Nat) : List Nat → Step
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 4096) 0 then
      (bif symCheck C (expd 16 (Nat.div c 4096) idp) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def nodeG (C : Cls) (p b : Nat) (certs : List Nat) (k : List Nat → Option (List Nat)) :
    Option (List Nat) :=
  match certStep C p b certs with
  | Step.stop r => some r
  | Step.fail => none
  | Step.cont certs' => k certs'

def kids (dl dh : Bool) (k0 k1 : List Nat → Option (List Nat)) (certs : List Nat) :
    Option (List Nat) :=
  match (bif dl then some certs else k0 certs) with
  | none => none
  | some c1 => bif dh then some c1 else k1 c1

def visitG (C : Cls) (B : Nat) (exc : List Nat) :
    List Nat → Nat → Nat → Nat → Nat → St → List Nat → Option (List Nat)
  | [], p, b, _, _, st, certs =>
    nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none)
  | e :: rest, p, b, hr, lr, st, certs =>
    nodeG C p b certs (kids
      (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
        (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        (stepE C.v B (Nat.mul 2 b) e st) cs)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
        (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs))

def stW (v B p b : Nat) : List Nat → Nat → St → St
  | [], _, st => st
  | e :: es, q, st =>
    bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
    else st

def roomH (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (C.degs.getD k 0) (ones p b (C.inc.getD k [])))

def roomL (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (Nat.sub (Nat.sub C.v 1) (C.degs.getD k 0))
    (Nat.sub (decd p (C.inc.getD k [])) (ones p b (C.inc.getD k []))))

def visitRoot (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) (p b : Nat)
    (certs : List Nat) : Option (List Nat) :=
  bif (List.range C.v).any (fun i => ovr C p b i) then some certs
  else visitG C B exc (fp.drop p) p b (packL (roomH C p b)) (packL (roomL C p b))
    (stW C.v B p b fp 0 St.start) certs

def runG (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) : List Nat → List Nat → Nat → Nat
  | [], certs, nxt => bif certs.isEmpty then nxt else 0
  | r :: rest, certs, nxt =>
    bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq (Nat.shiftLeft (Nat.sub r (Nat.pow 2 (Nat.log2 r))) (Nat.sub C.P (Nat.log2 r))) nxt then
      match visitRoot C B exc fp (Nat.log2 r) (Nat.sub r (Nat.pow 2 (Nat.log2 r))) certs with
      | some c1 => runG C B exc fp rest c1
          (Nat.shiftLeft (Nat.add (Nat.sub r (Nat.pow 2 (Nat.log2 r))) 1) (Nat.sub C.P (Nat.log2 r)))
      | none => 0
    else 0

def ckG (C : Cls) (B : Nat) (exc : List Nat) (lo : Nat) (roots certs : List Nat) : Nat :=
  bif C.degs.all (fun d => Nat.blt d 16) then runG C B exc (fpL C.v C.pairs) roots certs lo else 0

def wf2 (C : Cls) : Bool :=
  Nat.beq (C.pairs.getD 0 (Nat.sub C.v 1, 0)).1 0 &&
  (List.range C.P).all (fun q =>
    Nat.beq (C.pairs.getD (Nat.add q 1) (Nat.sub C.v 1, 0)).1
      (bif Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v then Nat.add (C.pairs.getD q (0, 0)).1 1
       else (C.pairs.getD q (0, 0)).1))

def rowPairs (i : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | n + 1, j, acc => (i, j) :: rowPairs i n (Nat.add j 1) acc

def allPairs (v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => rowPairs i (Nat.sub (Nat.sub v 1) i) (Nat.add i 1) (allPairs v n (Nat.add i 1))

def mkCls (v : Nat) (degs : List Nat) : Cls where
  v := v
  P := Nat.div (Nat.mul v (Nat.sub v 1)) 2
  pairs := allPairs v v 0
  inc := (List.range v).map (fun i =>
    ((List.range v).filter (fun j => !(Nat.beq j i))).map (fun j => upos v i j))
  degs := degs

end A340708F.Enum

namespace A340708F.Enum

theorem nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem nbeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  cases hb : Nat.beq a b with
  | true => rfl
  | false => exact absurd h (Nat.ne_of_beq_eq_false hb)

theorem packL_cons (a : ℕ) (l : List ℕ) : packL (a :: l) = a + 16 * packL l := rfl

theorem fld_eq (x i4 : ℕ) : fld x i4 = x / 2 ^ i4 % 16 := by
  show (x >>> i4) % 16 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem pack_add (f g h : ℕ → ℕ) : ∀ (n s : ℕ), (∀ k, s ≤ k → k < s + n → f k + g k = h k) →
    packL ((List.range' s n).map f) + packL ((List.range' s n).map g) =
      packL ((List.range' s n).map h)
  | 0, _, _ => rfl
  | n + 1, s, hk => by
    have ih := pack_add f g h n (s + 1) (fun k h1 h2 => hk k (by omega) (by omega))
    have h0 := hk s (le_refl _) (by omega)
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons, packL_cons, packL_cons,
      packL_cons]
    omega

theorem pack_ind (i : ℕ) : ∀ (n s : ℕ),
    packL ((List.range' s n).map (fun k => if k = i then 1 else 0)) =
      if s ≤ i ∧ i < s + n then 16 ^ (i - s) else 0
  | 0, s => by
    have : ¬(s ≤ i ∧ i < s + 0) := by omega
    rw [if_neg this]
    rfl
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, packL_cons, pack_ind i n (s + 1)]
    by_cases h1 : s = i
    · subst h1
      have h2 : ¬(s + 1 ≤ s ∧ s < s + 1 + n) := by omega
      have h3 : s ≤ s ∧ s < s + (n + 1) := by omega
      rw [if_pos rfl, if_neg h2, if_pos h3, Nat.sub_self]
      rfl
    · rw [if_neg h1]
      by_cases h2 : s + 1 ≤ i ∧ i < s + 1 + n
      · have h3 : s ≤ i ∧ i < s + (n + 1) := by omega
        rw [if_pos h2, if_pos h3]
        have : i - s = (i - (s + 1)) + 1 := by omega
        rw [this, pow_succ]
        omega
      · have h3 : ¬(s ≤ i ∧ i < s + (n + 1)) := by omega
        rw [if_neg h2, if_neg h3]

theorem fld_pack (f : ℕ → ℕ) (hf : ∀ k, f k < 16) : ∀ (n s i : ℕ), s ≤ i → i < s + n →
    fld (packL ((List.range' s n).map f)) (4 * (i - s)) = f i
  | 0, s, i, h1, h2 => by omega
  | n + 1, s, i, h1, h2 => by
    rw [List.range'_succ, List.map_cons, packL_cons, fld_eq]
    have hs := hf s
    by_cases h : i = s
    · subst h
      rw [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one]
      omega
    · have ih := fld_pack f hf n (s + 1) i (by omega) (by omega)
      rw [fld_eq] at ih
      have e : 4 * (i - s) = 4 + 4 * (i - (s + 1)) := by omega
      rw [e, pow_add, ← Nat.div_div_eq_div_mul]
      have e2 : (f s + 16 * packL ((List.range' (s + 1) n).map f)) / 2 ^ 4 =
          packL ((List.range' (s + 1) n).map f) := by
        norm_num
        omega
      rw [e2]
      exact ih

theorem room_fld {v : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k < 16) {i : ℕ} (hi : i < v) :
    fld (packL ((List.range' 0 v).map f)) (4 * i) = f i := by
  have := fld_pack f hf v 0 i (Nat.zero_le _) (by omega)
  rwa [Nat.sub_zero] at this

theorem shl_one (i : ℕ) : 1 <<< (4 * i) = 16 ^ i := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  norm_num

theorem room_sub {v : ℕ} {f : ℕ → ℕ} {i j : ℕ} (hi : i < v) (hj : j < v) (hij : i ≠ j)
    (h1 : 1 ≤ f i) (h2 : 1 ≤ f j) :
    packL ((List.range' 0 v).map f) - (1 <<< (4 * i) + 1 <<< (4 * j)) =
      packL ((List.range' 0 v).map
        (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))) := by
  have a1 := pack_add (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) f v 0 (by
        intro k _ _
        show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
          ((if k = i then 1 else 0) + (if k = j then 1 else 0)) = f k
        by_cases e1 : k = i
        · subst e1
          rw [if_pos rfl, if_neg hij]
          omega
        · by_cases e2 : k = j
          · subst e2
            rw [if_neg e1, if_pos rfl]
            omega
          · rw [if_neg e1, if_neg e2]
            omega)
  have a2 := pack_add (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) v 0 (fun _ _ _ => rfl)
  have hi' : 0 ≤ i ∧ i < 0 + v := by omega
  have hj' : 0 ≤ j ∧ j < 0 + v := by omega
  rw [pack_ind i v 0, pack_ind j v 0, if_pos hi', if_pos hj', Nat.sub_zero, Nat.sub_zero] at a2
  rw [shl_one, shl_one]
  omega

theorem shr_two (b x m : ℕ) (hx : x < 2) : (2 * b + x) >>> (m + 1) = b >>> m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, Nat.mul_comm (2 ^ m) 2,
    ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem pb_succ (p b x q : ℕ) (hx : x < 2) (hq : q < p) :
    pb (p + 1) (2 * b + x) q = pb p b q := by
  show ((2 * b + x) >>> (p + 1 - 1 - q)) % 2 = (b >>> (p - 1 - q)) % 2
  have e : p + 1 - 1 - q = (p - 1 - q) + 1 := by omega
  rw [e, shr_two b x _ hx]

theorem pb_last (p b x : ℕ) (hx : x < 2) : pb (p + 1) (2 * b + x) p = x := by
  show ((2 * b + x) >>> (p + 1 - 1 - p)) % 2 = x
  have e : p + 1 - 1 - p = 0 := by omega
  rw [e, Nat.shiftRight_zero]
  omega

theorem ones_step (p b x : ℕ) (hx : x < 2) : ∀ L : List ℕ,
    ones (p + 1) (2 * b + x) L = ones p b L + x * L.count p
  | [] => by
    show 0 = 0 + x * 0
    omega
  | q :: qs => by
    have ih := ones_step p b x hx qs
    rw [ones_cons, ones_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, pb_succ p b x q hx h1, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, pb_last q b x hx, List.count_cons_self, Nat.mul_succ]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem decd_step (p : ℕ) : ∀ L : List ℕ, decd (p + 1) L = decd p L + L.count p
  | [] => rfl
  | q :: qs => by
    have ih := decd_step p qs
    rw [decd_cons, decd_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, List.count_cons_self]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem ones_step0 (p b : ℕ) (L : List ℕ) : ones (p + 1) (2 * b) L = ones p b L := by
  have h := ones_step p b 0 (by omega) L
  simpa using h

theorem ones_le_decd (p b : ℕ) : ∀ L : List ℕ, ones p b L ≤ decd p L
  | [] => le_rfl
  | q :: qs => by
    have ih := ones_le_decd p b qs
    have := pb_le p b q
    rw [ones_cons, decd_cons]
    split_ifs <;> omega

theorem mem_inc_left {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD i [] := by
  rw [hwf.incOK i (by omega), List.mem_map]
  refine ⟨j, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨hj, ?_⟩
    rw [nbeq_false (by omega : j ≠ i)]
    rfl
  · unfold upos
    rw [blt_true hij]
    rfl

theorem mem_inc_right {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD j [] := by
  rw [hwf.incOK j hj, List.mem_map]
  refine ⟨i, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    rw [nbeq_false (by omega : i ≠ j)]
    rfl
  · unfold upos
    rw [blt_false (by omega : ¬j < i)]
    rfl

def RoomH (C : Cls) (p b hr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ hr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.degs.getD k 0 ≤ f k + ones p b (C.inc.getD k [])

def RoomL (C : Cls) (p b lr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ lr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
      f k + decd p (C.inc.getD k [])

section step

variable {C : Cls} (hwf : WF C) {p b i j : ℕ} (hpP : p < C.P)
  (hpair : C.pairs.getD p (0, 0) = (i, j))

include hwf hpP hpair

theorem pair_facts : i < j ∧ j < C.v ∧ 1 ≤ (C.inc.getD i []).count p ∧
    1 ≤ (C.inc.getD j []).count p := by
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK p hpP
  rw [hpair] at h1 h2 h3
  have h1' : i < j := h1
  have h2' : j < C.v := h2
  have h3' : pos C.v i j = p := h3
  refine ⟨h1', h2', ?_, ?_⟩
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_left hwf h1' h2')
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_right hwf h1' h2')

theorem dead_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b + 1) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step p b 1 (by omega) (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step p b 1 (by omega) (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)

theorem dead_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step0 p b (C.inc.getD i [])
    have h3 := decd_step p (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD i 0 <
      decd (p + 1) (C.inc.getD i []) - ones (p + 1) (2 * b) (C.inc.getD i [])
    omega
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step0 p b (C.inc.getD j [])
    have h3 := decd_step p (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD j 0 <
      decd (p + 1) (C.inc.getD j []) - ones (p + 1) (2 * b) (C.inc.getD j [])
    omega

theorem roomH_non {hr : ℕ} (hH : RoomH C p b hr) : RoomH C (p + 1) (2 * b) hr := by
  obtain ⟨f, hf, he, hle⟩ := hH
  refine ⟨f, hf, he, fun k hk => ?_⟩
  rw [ones_step0]
  exact hle k hk

theorem roomL_edge {lr : ℕ} (hL : RoomL C p b lr) : RoomL C (p + 1) (2 * b + 1) lr := by
  obtain ⟨f, hf, he, hle⟩ := hL
  refine ⟨f, hf, he, fun k hk => ?_⟩
  have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
  have h3 := decd_step p (C.inc.getD k [])
  have h4 := hle k hk
  omega

theorem roomH_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = false) :
    RoomH C (p + 1) (2 * b + 1) (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
    have h4 := hle k hk
    show C.degs.getD k 0 ≤ f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
      ones (p + 1) (2 * b + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

theorem roomL_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = false) :
    RoomL C (p + 1) (2 * b) (lr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step0 p b (C.inc.getD k [])
    have h3 := decd_step p (C.inc.getD k [])
    have h4 := hle k hk
    show C.v - 1 - C.degs.getD k 0 + ones (p + 1) (2 * b) (C.inc.getD k []) ≤
      f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
        decd (p + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

end step

theorem enc_i (v i j : ℕ) (hi : i < 16) : Nat.mod (enc v i j) 64 = 4 * i := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) % 64 = 4 * i
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_j (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.mod (Nat.shiftRight (enc v i j) 6) 64 = 4 * j := by
  show ((4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 6) % 64
    = 4 * j
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_n (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.shiftRight (enc v i j) 12 = (bif Nat.beq (j + 1) v then v - 1 - i else 0) := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 12 = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem stepE_enc (v B b' i j : ℕ) (st : St) (hi : i < 16) (hj : j < 16) (hij : i < j)
    (hjv : j < v) :
    stepE v B b' (enc v i j) st =
      if j + 1 = v then stepBits v B (bitsF b' (v - 1 - i) (v - 1 - i - 1)) st else st := by
  show (bif Nat.beq (Nat.shiftRight (enc v i j) 12) 0 then st
    else stepBits v B (bitsF b' (Nat.shiftRight (enc v i j) 12)
      (Nat.sub (Nat.shiftRight (enc v i j) 12) 1)) st) = _
  rw [enc_n v i j hi hj]
  by_cases h : j + 1 = v
  · rw [if_pos h, nbeq_true h]
    simp only [cond_true]
    rw [nbeq_false (by omega : v - 1 - i ≠ 0)]
    rfl
  · rw [if_neg h, nbeq_false h]
    rfl

theorem fpL_drop (v : ℕ) : ∀ (l : List (ℕ × ℕ)) (p : ℕ), (fpL v l).drop p = fpL v (l.drop p)
  | [], p => by cases p <;> rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: rest, p + 1 => fpL_drop v rest p

theorem drop_getD {α : Type} (d : α) : ∀ (l : List α) (p : ℕ), p < l.length →
    l.drop p = l.getD p d :: l.drop (p + 1)
  | [], p, h => by simp at h
  | a :: l, 0, _ => rfl
  | a :: l, p + 1, h => by
    have := drop_getD d l p (by simpa using h)
    show l.drop p = (a :: l).getD (p + 1) d :: l.drop (p + 1)
    rw [List.getD_cons_succ]
    exact this

theorem getD_default {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d d' : α) :
    l.getD i d = l.getD i d' := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem stW_done (v B p b : ℕ) : ∀ (es : List ℕ) (q : ℕ) (st : St), p ≤ q →
    stW v B p b es q st = st
  | [], _, _, _ => rfl
  | e :: es, q, st, h => by
    show (bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
      else st) = st
    rw [blt_false (by omega)]
    rfl

theorem stW_succ (v B p b x e : ℕ) (rest : List ℕ) (hx : x < 2) :
    ∀ (es : List ℕ) (q : ℕ) (st : St), q ≤ p → es.drop (p - q) = e :: rest →
      stW v B (p + 1) (2 * b + x) es q st = stepE v B (2 * b + x) e (stW v B p b es q st)
  | [], q, st, _, hd => by simp at hd
  | e0 :: es, q, st, hq, hd => by
    have hL : stW v B (p + 1) (2 * b + x) (e0 :: es) q st = (bif Nat.blt q (p + 1) then
        stW v B (p + 1) (2 * b + x) es (q + 1)
          (stepE v B ((2 * b + x) >>> (p + 1 - (q + 1))) e0 st) else st) := rfl
    have hR : stW v B p b (e0 :: es) q st = (bif Nat.blt q p then
        stW v B p b es (q + 1) (stepE v B (b >>> (p - (q + 1))) e0 st) else st) := rfl
    rw [hL, hR]
    by_cases h : q < p
    · have e1 : p - q = (p - (q + 1)) + 1 := by omega
      rw [e1, List.drop_succ_cons] at hd
      have ih := stW_succ v B p b x e rest hx es (q + 1)
        (stepE v B (b >>> (p - (q + 1))) e0 st) (by omega) hd
      have e2 : (2 * b + x) >>> (p + 1 - (q + 1)) = b >>> (p - (q + 1)) := by
        have : p + 1 - (q + 1) = (p - (q + 1)) + 1 := by omega
        rw [this, shr_two b x _ hx]
      rw [blt_true h, blt_true (by omega : q < p + 1), e2]
      exact ih
    · have hqp : q = p := by omega
      subst hqp
      rw [Nat.sub_self, List.drop_zero] at hd
      injection hd with h1 h2
      subst h1
      rw [blt_false h, blt_true (by omega : q < q + 1), stW_done v B (q + 1) _ es (q + 1) _ (le_refl _),
        Nat.sub_self, Nat.shiftRight_zero]
      rfl

theorem nb_shr (c s k : ℕ) : nb (c >>> s) k = nb c (s + k) := by
  show ((c >>> s) >>> k) % 2 = (c >>> (s + k)) % 2
  rw [← Nat.shiftRight_add]

theorem bitsF_row (v P c i s : ℕ) : ∀ (n j0 k : ℕ),
    (∀ m, m < n → s + (k - m) = P - 1 - pos v i (j0 + m)) →
    bitsF (c >>> s) n k = (List.range' j0 n).map (fun j => nb c (P - 1 - pos v i j))
  | 0, _, _, _ => rfl
  | n + 1, j0, k, h => by
    have h0 := h 0 (by omega)
    rw [Nat.sub_zero, Nat.add_zero] at h0
    have ih := bitsF_row v P c i s n (j0 + 1) (k - 1) (fun m hm => by
      have := h (m + 1) (by omega)
      rw [show j0 + 1 + m = j0 + (m + 1) by omega, ← this]
      omega)
    show nb (c >>> s) k :: bitsF (c >>> s) n (k - 1) = _
    rw [List.range'_succ, List.map_cons, nb_shr, h0, ih]

theorem row_bits {C : Cls} {q i j : ℕ} (hq : q < C.P) (hpos : pos C.v i j = q) (hij : i < j)
    (hjv : j + 1 = C.v) (c : ℕ) :
    bitsF (c >>> (C.P - (q + 1))) (C.v - 1 - i) (C.v - 1 - i - 1) = rowOf C.v C.P c i := by
  unfold rowOf
  apply bitsF_row
  intro m hm
  subst hpos
  unfold pos at hq ⊢
  omega

structure WF2 (C : Cls) : Prop where
  row0 : (C.pairs.getD 0 (C.v - 1, 0)).1 = 0
  rowS : ∀ q, q < C.P → (C.pairs.getD (q + 1) (C.v - 1, 0)).1 =
    if (C.pairs.getD q (0, 0)).2 + 1 = C.v then (C.pairs.getD q (0, 0)).1 + 1
    else (C.pairs.getD q (0, 0)).1

theorem WF2.of_wf2 {C : Cls} (h : wf2 C = true) : WF2 C := by
  unfold wf2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, fun q hq => ?_⟩
  have h3 := Nat.eq_of_beq_eq_true (h2 q hq)
  by_cases hc : (C.pairs.getD q (0, 0)).2 + 1 = C.v
  · rw [if_pos hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = true := nbeq_true hc
    rw [hb] at h3
    exact h3
  · rw [if_neg hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = false := nbeq_false hc
    rw [hb] at h3
    exact h3

def stF (v B : ℕ) (rows : List (List ℕ)) (st : St) : St :=
  rows.foldl (fun st x => stepBits v B x st) st

theorem path_state {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) : ∀ q, q ≤ C.P →
    stW C.v B q (c >>> (C.P - q)) (fpL C.v C.pairs) 0 St.start =
      stF C.v B ((List.range (C.pairs.getD q (C.v - 1, 0)).1).map (rowOf C.v C.P c)) St.start
  | 0, _ => by
    rw [stW_done _ _ _ _ _ _ _ (le_refl 0), hw2.row0]
    rfl
  | q + 1, hq => by
    have ih := path_state hwf hw2 B c q (by omega)
    have hqP : q < C.P := by omega
    have hpl : q < C.pairs.length := by rw [hwf.plen]; exact hqP
    obtain ⟨hij, hjv, hpos⟩ := hwf.pairOK q hqP
    have hrow := hw2.rowS q hqP
    rw [getD_default hpl (C.v - 1, 0) (0, 0)] at ih
    have hdrop : (fpL C.v C.pairs).drop (q - 0) =
        enc C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 ::
          fpL C.v (C.pairs.drop (q + 1)) := by
      rw [Nat.sub_zero, fpL_drop, drop_getD (0, 0) C.pairs q hpl]
      rfl
    generalize C.pairs.getD q (0, 0) = pr at hij hjv hpos hrow ih hdrop
    obtain ⟨i, j⟩ := pr
    have hij' : i < j := hij
    have hjv' : j < C.v := hjv
    have hpos' : pos C.v i j = q := hpos
    have hv16 := hwf.vlt
    have hx : c >>> (C.P - (q + 1)) =
        2 * (c >>> (C.P - q)) + (c >>> (C.P - (q + 1))) % 2 := by
      have e : C.P - q = (C.P - (q + 1)) + 1 := by omega
      rw [e, Nat.shiftRight_succ]
      omega
    have hs := stW_succ C.v B q (c >>> (C.P - q)) ((c >>> (C.P - (q + 1))) % 2) (enc C.v i j)
      (fpL C.v (C.pairs.drop (q + 1))) (Nat.mod_lt _ (by norm_num)) (fpL C.v C.pairs) 0 St.start
      (Nat.zero_le _) hdrop
    rw [← hx, ih, stepE_enc C.v B _ i j _ (by omega) (by omega) hij' hjv'] at hs
    rw [hs, hrow]
    show _ = stF C.v B ((List.range (if j + 1 = C.v then i + 1 else i)).map (rowOf C.v C.P c))
      St.start
    by_cases h : j + 1 = C.v
    · rw [if_pos h, if_pos h, row_bits hqP hpos' hij' h c, List.range_succ, List.map_append]
      show _ = List.foldl _ _ _
      rw [List.foldl_append]
      rfl
    · rw [if_neg h, if_neg h]

def detLe (B : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ) → Bool
  | 0, _, _, _ => false
  | fuel + 1, acc, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc else
    match ms with
    | [] => Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)
    | _ :: _ =>
      detLe B fuel (Nat.mul acc (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
        (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)
  | _ + 1, _, _, _ => false

def mixRows (S : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | x :: xs, a :: as => mixRow S x a :: mixRows S xs as
  | _, _ => []

def fin (B : ℕ) : St → List (List ℕ) → Bool
  | St.start, _ => false
  | St.run fuel acc S mus A, X => detLe B fuel acc mus (mixRows S X A)
  | St.done r, _ => r

theorem zipW_mix (p ci S : ℕ) : ∀ (x a c' : List ℕ),
    zipW p ci (mixRow S x a) c' = mixRow (p * S) x (zipW p ci a c')
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x0 :: xs, a0 :: as, cj :: cs => by
    show (p * (S * x0 + a0) + ci * cj) :: zipW p ci (mixRow S xs as) cs =
      (p * S * x0 + (p * a0 + ci * cj)) :: mixRow (p * S) xs (zipW p ci as cs)
    rw [zipW_mix p ci S xs as cs]
    congr 1
    ring

theorem elimRows_mix (p S : ℕ) : ∀ (c : List ℕ) (X A : List (List ℕ)),
    elimRows p c (mixRows S X A) = mixRows (p * S) X (elimRows p c A)
  | [], X, A => by cases X <;> cases A <;> rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | ci :: c', x :: xs, a :: as => by
    show zipW p ci (mixRow S x a) c' :: elimRows p c' (mixRows S xs as) =
      mixRow (p * S) x (zipW p ci a c') :: mixRows (p * S) xs (elimRows p c' as)
    rw [zipW_mix, elimRows_mix p S c' xs as]

theorem stepBits_ne (v B : ℕ) (x : List ℕ) : ∀ st, stepBits v B x st ≠ St.start
  | St.start => fun h => by cases h
  | St.done _ => fun h => by cases h
  | St.run 0 _ _ _ _ => fun h => by cases h
  | St.run (_ + 1) _ _ [] _ => fun h => by cases h
  | St.run (_ + 1) _ _ (_ :: _) [] => fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel _ _ _ _) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h

theorem fin_step (v B : ℕ) (x : List ℕ) (X : List (List ℕ)) : ∀ st, st ≠ St.start →
    fin B (stepBits v B x st) X = fin B st (x :: X)
  | St.start, h => absurd rfl h
  | St.done _, _ => rfl
  | St.run 0 _ _ _ _, _ => rfl
  | St.run (_ + 1) _ _ [] _, _ => rfl
  | St.run (_ + 1) _ _ (_ :: _) [], _ => rfl
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> rfl
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else detLe B fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) (mixRows S X as)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 with
    | true => rfl
    | false =>
      show detLe B fuel _ _ (mixRows (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S) X
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) = _
      rw [elimRows_mix]
      rfl

theorem detLe_nil (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ), detLe B fuel acc mus [] = false
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, _ :: _ => rfl

theorem resOf_fin (B : ℕ) : ∀ st, resOf st = fin B st []
  | St.start => rfl
  | St.done _ => rfl
  | St.run fuel acc S mus A => by
    show false = detLe B fuel acc mus (mixRows S [] A)
    rw [show mixRows S [] A = [] from rfl, detLe_nil]

theorem fin_fold (v B : ℕ) : ∀ (rows : List (List ℕ)) (st : St), st ≠ St.start →
    resOf (stF v B rows st) = fin B st rows
  | [], st, _ => resOf_fin B st
  | x :: rows, st, h => by
    show resOf (stF v B rows (stepBits v B x st)) = _
    rw [fin_fold v B rows _ (stepBits_ne v B x st), fin_step v B x rows st h]

def decr : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: decr n

theorem mixRow_zero : ∀ (x : List ℕ) (n : ℕ), x.length = n →
    mixRow 1 x (List.replicate n 0) = x
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | x0 :: xs, n + 1, h => by
    show (1 * x0 + 0) :: mixRow 1 xs (List.replicate n 0) = x0 :: xs
    rw [mixRow_zero xs n (by simpa using h)]
    simp

theorem mix_zeros : ∀ (n : ℕ) (X : List (List ℕ)), X.map List.length = decr n →
    mixRows 1 X (zeros n) = X
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [decr] at h
  | _ + 1, [], h => by simp [decr] at h
  | n + 1, x :: xs, h => by
    have h' : x.length :: xs.map List.length = n :: decr n := h
    injection h' with h1 h2
    show mixRow 1 x (List.replicate n 0) :: mixRows 1 xs (zeros n) = x :: xs
    rw [mixRow_zero x n h1, mix_zeros n xs h2]

theorem rows_len (v P c : ℕ) : ∀ (n s : ℕ), s + n = v →
    ((List.range' s n).map (rowOf v P c)).map List.length = decr n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rw [List.range'_succ, List.map_cons, List.map_cons, rows_len v P c n (s + 1) (by omega)]
    show (rowOf v P c s).length :: decr n = n :: decr n
    congr 1
    unfold rowOf
    rw [List.length_map, List.length_range']
    omega

theorem detLe_detQ (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ) (rows : List (List ℕ)),
    detLe B fuel acc mus rows = (Nat.blt 0 (acc * (detQ fuel mus rows).2) &&
      Nat.ble (detQ fuel mus rows).1 (B * (acc * (detQ fuel mus rows).2)))
  | 0, acc, _, _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, [], _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, _ :: _, [] => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | fuel + 1, acc, m0 :: [], c :: rs => by
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      show (Nat.blt 0 acc && Nat.ble m0 (B * acc)) =
        (Nat.blt 0 (acc * 1) && Nat.ble m0 (B * (acc * 1)))
      rw [Nat.mul_one]
  | fuel + 1, acc, m0 :: m1 :: ms, c :: rs => by
    have ih := detLe_detQ B fuel
      (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
      (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else detLe B fuel (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
        (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      rw [ih]
      show _ = (Nat.blt 0 (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
          (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1))) &&
        Nat.ble (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1
          (B * (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
            (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1)))))
      rw [Nat.mul_assoc, Nat.mul_comm ((m0 + sumL c) ^ ((m1 :: ms).length - 1))]
      rfl

theorem range_last (n : ℕ) (h : 0 < n) : List.range n = List.range (n - 1) ++ [n - 1] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ]
  rfl

theorem range_first (n : ℕ) (h : 0 < n) : List.range n = 0 :: List.range' 1 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_eq_range', List.range'_succ]
  rfl

theorem leaf_tau {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) :
    resOf (stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start)) = tauLe C B c := by
  have hv := hwf.vgt
  have h1 := path_state hwf hw2 B c C.P (le_refl _)
  rw [Nat.sub_self, Nat.shiftRight_zero,
    getD_nil_of_le (by rw [hwf.plen] : C.pairs.length ≤ C.P)] at h1
  have hrows : rowsOf C.v C.P c =
      rowOf C.v C.P c 0 :: (List.range' 1 (C.v - 1)).map (rowOf C.v C.P c) := by
    unfold rowsOf
    rw [range_first C.v (by omega), List.map_cons]
  have hlast : rowOf C.v C.P c (C.v - 1) = [] := by
    unfold rowOf
    rw [Nat.sub_self]
    rfl
  have h2 : stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start) =
      stF C.v B (rowsOf C.v C.P c) St.start := by
    rw [h1]
    unfold rowsOf
    rw [range_last C.v (by omega), List.map_append]
    show _ = List.foldl _ _ _
    rw [List.foldl_append, List.map_cons, hlast]
    rfl
  rw [h2, hrows]
  show resOf (stF C.v B ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c))
    (St.run C.v 1 1 (rowOf C.v C.P c 0) (zeros (C.v - 1)))) = _
  rw [fin_fold C.v B _ _ (fun h => by cases h)]
  show detLe B C.v 1 (rowOf C.v C.P c 0)
    (mixRows 1 ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c)) (zeros (C.v - 1))) = _
  rw [mix_zeros (C.v - 1) _ (rows_len C.v C.P c (C.v - 1) 1 (by omega)), detLe_detQ]
  unfold tauLe
  rw [hrows, Nat.one_mul]
  rfl

theorem certStep_stop {C : Cls} (hwf : WF C) {p b c : ℕ} {certs r : List ℕ} (h : Pre C p b c)
    (hs : certStep C p b certs = Step.stop r) : SymLt C c := by
  cases certs with
  | nil => cases hs
  | cons c' cs =>
    have hs' : (bif Nat.beq (Nat.mod c' 4096) 0 then
        (bif symCheck C (expd 16 (Nat.div c' 4096) idp) p b then Step.stop cs else Step.fail)
        else Step.cont (Nat.sub c' 1 :: cs)) = Step.stop r := hs
    cases hm : Nat.beq (Nat.mod c' 4096) 0 with
    | false => rw [hm] at hs'; cases hs'
    | true =>
      rw [hm] at hs'
      cases hsym : symCheck C (expd 16 (Nat.div c' 4096) idp) p b with
      | false => rw [hsym] at hs'; cases hs'
      | true => exact sym_lt hwf h hsym

theorem visitG_nil (C : Cls) (B : ℕ) (exc : List ℕ) (p b hr lr : ℕ) (st : St) (certs : List ℕ) :
    visitG C B exc [] p b hr lr st certs =
      nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none) := rfl

theorem visitG_cons (C : Cls) (B : ℕ) (exc : List ℕ) (e : ℕ) (rest : List ℕ) (p b hr lr : ℕ)
    (st : St) (certs : List ℕ) :
    visitG C B exc (e :: rest) p b hr lr st certs =
      nodeG C p b certs (kids
        (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
          (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          (stepE C.v B (Nat.mul 2 b) e st) cs)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
          (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs)) := rfl

theorem nodeG_some {C : Cls} {p b : ℕ} {certs certs' : List ℕ}
    {k : List ℕ → Option (List ℕ)} (h : nodeG C p b certs k = some certs') :
    (∃ r, certStep C p b certs = Step.stop r) ∨
      ∃ certs1, certStep C p b certs = Step.cont certs1 ∧ k certs1 = some certs' := by
  unfold nodeG at h
  cases hn : certStep C p b certs with
  | stop r => exact Or.inl ⟨r, rfl⟩
  | fail => rw [hn] at h; cases h
  | cont c1 =>
    rw [hn] at h
    exact Or.inr ⟨c1, rfl, h⟩

theorem kids_some {dl dh : Bool} {k0 k1 : List ℕ → Option (List ℕ)} {certs certs' : List ℕ}
    (h : kids dl dh k0 k1 certs = some certs') :
    ∃ c1, (bif dl then some certs else k0 certs) = some c1 ∧
      (bif dh then some c1 else k1 c1) = some certs' := by
  unfold kids at h
  cases h0 : (bif dl then some certs else k0 certs) with
  | none => rw [h0] at h; cases h
  | some c1 =>
    rw [h0] at h
    exact ⟨c1, rfl, h⟩

theorem visitG_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) {B : ℕ} {exc : List ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (p b hr lr : ℕ) (st : St) (certs certs' : List ℕ),
      visitG C B exc (fpL C.v ps) p b hr lr st certs = some certs' →
      C.pairs.drop p = ps → p + ps.length = C.P → RoomH C p b hr → RoomL C p b lr →
      st = stW C.v B p b (fpL C.v C.pairs) 0 St.start →
      ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro ps
  induction ps with
  | nil =>
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hpP : p = C.P := by simpa using hlen
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    rw [show fpL C.v [] = [] from rfl, visitG_nil] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · cases hl : leafG C B exc b st with
      | false =>
        have hk' : (bif leafG C B exc b st then some certs1 else none) = some certs' := hk
        rw [hl] at hk'
        cases hk'
      | true =>
        have hcb : c = b := by
          rw [← hpre, hpP, Nat.sub_self]; rfl
        have hl' : (resOf (stepBits C.v B [] st) || exc.contains b) = true := hl
        rw [hst, hpP, ← hcb, leaf_tau hwf hw2] at hl'
        exact Or.inr (Or.inr hl')
  | cons ij rest ih =>
    obtain ⟨i, j⟩ := ij
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hlen' : p + 1 + rest.length = C.P := by
      simp only [List.length_cons] at hlen; omega
    have hpP : p < C.P := by omega
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    have hpl : p < C.pairs.length := by rw [hwf.plen]; exact hpP
    have hdg := drop_getD (0, 0) C.pairs p hpl
    rw [hdrop] at hdg
    injection hdg with hg1 hg2
    have hpair : C.pairs.getD p (0, 0) = (i, j) := hg1.symm
    have hdrop' : C.pairs.drop (p + 1) = rest := hg2.symm
    obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
    have hv16 := hwf.vlt
    have hi16 : i < 16 := by omega
    have hj16 : j < 16 := by omega
    rw [show fpL C.v ((i, j) :: rest) = enc C.v i j :: fpL C.v rest from rfl, visitG_cons] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · obtain ⟨c1, h0, h1⟩ := kids_some hk
      rw [enc_i C.v i j hi16, enc_j C.v i j hi16 hj16] at h0 h1
      have hd : c >>> (C.P - (p + 1)) = 2 * b ∨ c >>> (C.P - (p + 1)) = 2 * b + 1 := by
        have e : C.P - p = (C.P - (p + 1)) + 1 := by omega
        rw [e, Nat.shiftRight_succ] at hpre
        omega
      have hfd : (fpL C.v C.pairs).drop (p - 0) = enc C.v i j :: fpL C.v rest := by
        rw [Nat.sub_zero, fpL_drop, hdrop]
        rfl
      have hst0 : stepE C.v B (2 * b) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b) (fpL C.v C.pairs) 0 St.start := by
        have := stW_succ C.v B p b 0 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd
        simp only [Nat.add_zero] at this
        rw [hst, this]
      have hst1 : stepE C.v B (2 * b + 1) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b + 1) (fpL C.v C.pairs) 0 St.start := by
        rw [hst, stW_succ C.v B p b 1 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd]
      rcases hd with hd | hd
      · cases hdl : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_non hwf hpP hpair hL hdl
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdl] at h0
          have h0' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b) hr
              (lr - (1 <<< (4 * i) + 1 <<< (4 * j)))
              (stepE C.v B (2 * b) (enc C.v i j) st) certs1 = some c1 := h0
          exact ih (p + 1) (2 * b) _ _ _ certs1 c1 h0' hdrop' hlen'
            (roomH_non hwf hpP hpair hH) (roomL_non hwf hpP hpair hL hdl) hst0 c hd
      · cases hdh : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_edge hwf hpP hpair hH hdh
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdh] at h1
          have h1' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b + 1)
              (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) lr
              (stepE C.v B (2 * b + 1) (enc C.v i j) st) c1 = some certs' := h1
          exact ih (p + 1) (2 * b + 1) _ _ _ c1 certs' h1' hdrop' hlen'
            (roomH_edge hwf hpP hpair hH hdh) (roomL_edge hwf hpP hpair hL) hst1 c hd

theorem getD_mem_or {l : List ℕ} {d : ℕ} : ∀ {k : ℕ}, l.getD k d ∈ l ∨ l.getD k d = d := by
  induction l with
  | nil => intro k; right; rfl
  | cons a l ih =>
    intro k
    cases k with
    | zero => left; exact List.mem_cons_self
    | succ k =>
      rw [List.getD_cons_succ]
      rcases ih (k := k) with h | h
      · left; exact List.mem_cons_of_mem _ h
      · right; exact h

theorem visitRoot_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} {p b : ℕ} {certs certs' : List ℕ} (hp : p ≤ C.P)
    (hv : visitRoot C B exc (fpL C.v C.pairs) p b certs = some certs') :
    ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro c hpre
  have hv' : (bif (List.range C.v).any (fun i => ovr C p b i) then some certs
      else visitG C B exc ((fpL C.v C.pairs).drop p) p b (packL (roomH C p b))
        (packL (roomL C p b)) (stW C.v B p b (fpL C.v C.pairs) 0 St.start) certs) =
      some certs' := hv
  cases ha : (List.range C.v).any (fun i => ovr C p b i) with
  | true =>
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp ha
    exact Or.inl ⟨k, over_bad hwf ⟨hp, hpre⟩ hk⟩
  | false =>
    rw [ha, fpL_drop] at hv'
    refine visitG_sound hwf hw2 (C.pairs.drop p) p b _ _ _ certs certs' hv' rfl ?_ ?_ ?_ rfl c hpre
    · rw [List.length_drop, hwf.plen]
      omega
    · refine ⟨fun k => C.degs.getD k 0 - ones p b (C.inc.getD k []), fun k => ?_, rfl,
        fun k _ => ?_⟩
      · have := h16 k
        show C.degs.getD k 0 - ones p b (C.inc.getD k []) < 16
        omega
      · show C.degs.getD k 0 ≤ C.degs.getD k 0 - ones p b (C.inc.getD k []) +
          ones p b (C.inc.getD k [])
        omega
    · have hv16 := hwf.vlt
      refine ⟨fun k => C.v - 1 - C.degs.getD k 0 -
        (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])), fun k => ?_, rfl, fun k _ => ?_⟩
      · show C.v - 1 - C.degs.getD k 0 -
          (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) < 16
        omega
      · have := ones_le_decd p b (C.inc.getD k [])
        show C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
          C.v - 1 - C.degs.getD k 0 - (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) +
            decd p (C.inc.getD k [])
        omega

def Cov (C : Cls) (B : ℕ) (exc : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ c, lo ≤ c → c < hi → Closed C B exc c

theorem runG_cov {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} : ∀ (roots certs : List ℕ) (nxt hi : ℕ),
      runG C B exc (fpL C.v C.pairs) roots certs nxt = hi → Cov C B exc nxt hi
  | [], certs, nxt, hi, h => by
    have h' : (bif certs.isEmpty then nxt else 0) = hi := h
    intro c h1 h2
    cases he : certs.isEmpty with
    | true =>
      rw [he] at h'
      have h3 : nxt = hi := h'
      omega
    | false =>
      rw [he] at h'
      have h3 : 0 = hi := h'
      omega
  | r :: rest, certs, nxt, hi, h => by
    have h' : (bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt then
        match visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
        | some c1 => runG C B exc (fpL C.v C.pairs) rest c1
            ((r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r))
        | none => 0
        else 0) = hi := h
    intro c h1 h2
    cases hg : (Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt) with
    | false =>
      rw [hg] at h'
      rw [← h'] at h2
      exact absurd h2 (by show ¬c < 0; omega)
    | true =>
      rw [hg] at h'
      simp only [cond_true] at h'
      rw [Bool.and_eq_true] at hg
      have hpP : Nat.log2 r ≤ C.P := Nat.le_of_ble_eq_true hg.1
      have hlo : (r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r) = nxt := Nat.eq_of_beq_eq_true hg.2
      cases hv : visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
      | none =>
        rw [hv] at h'
        rw [← h'] at h2
        exact absurd h2 (by show ¬c < 0; omega)
      | some c1 =>
        rw [hv] at h'
        simp only at h'
        by_cases hlt : c < (r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r)
        · refine visitRoot_sound hwf hw2 h16 hpP hv c ?_
          rw [Nat.shiftRight_eq_div_pow]
          rw [Nat.shiftLeft_eq] at hlo hlt
          exact Nat.div_eq_of_lt_le (by omega) hlt
        · exact runG_cov hwf hw2 h16 rest c1 _ hi h' c (not_lt.mp hlt) h2

theorem ckG_cov {C : Cls} (hwf : WF C) (hw2 : wf2 C = true) {B : ℕ} {exc : List ℕ}
    {lo hi : ℕ} {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) :
    Cov C B exc lo hi := by
  have h' : (bif C.degs.all (fun d => Nat.blt d 16) then
      runG C B exc (fpL C.v C.pairs) roots certs lo else 0) = hi := h
  cases ha : C.degs.all (fun d => Nat.blt d 16) with
  | false =>
    rw [ha] at h'
    intro c _ h2
    rw [← h'] at h2
    exact absurd h2 (by show ¬c < 0; omega)
  | true =>
    rw [ha] at h'
    have h16 : ∀ k, C.degs.getD k 0 < 16 := by
      intro k
      rcases getD_mem_or (l := C.degs) (d := 0) (k := k) with hm | hm
      · exact lt_of_blt (List.all_eq_true.mp ha _ hm)
      · rw [hm]; norm_num
    exact runG_cov hwf (WF2.of_wf2 hw2) h16 roots certs lo hi h'

theorem Cov.trans {C : Cls} {B : ℕ} {exc : List ℕ} {a b c : ℕ} (h1 : Cov C B exc a b)
    (h2 : Cov C B exc b c) : Cov C B exc a c := by
  intro x hx1 hx2
  by_cases h : x < b
  · exact h1 x hx1 h
  · exact h2 x (not_lt.mp h) hx2

theorem Cov.closed {C : Cls} {B : ℕ} {exc : List ℕ} (h : Cov C B exc 0 (2 ^ C.P)) :
    ∀ c, c < 2 ^ C.P → Closed C B exc c :=
  fun c hc => h c (Nat.zero_le c) hc

theorem cv {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi top : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) (h2 : Cov C B exc hi top) :
    Cov C B exc lo top := by
  rw [Bool.and_eq_true] at hw
  exact (ckG_cov (WF.of_wf hw.1) hw.2 h).trans h2

theorem ce {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) : Cov C B exc lo hi := by
  rw [Bool.and_eq_true] at hw
  exact ckG_cov (WF.of_wf hw.1) hw.2 h

theorem wf_left {C : Cls} (hw : (wf C && wf2 C) = true) : wf C = true := by
  rw [Bool.and_eq_true] at hw
  exact hw.1

end A340708F.Enum

namespace A340708F

open Finset

def SBH (L : List (ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → g ∈ A → ∀ p ∈ (L : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → Matrix.det (fun a b : V => if a ∈ A.erase g ∧ b ∈ A.erase g then (if a = b then ((∑ c ∈ A.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ)) else if a = b then 1 else 0) ≤ (p.2 : ℤ)

def DENH (L : List (ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → s ∈ A → t ∈ A → s ≠ t → (∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ 0 < w x y) a b) → (∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A, (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)) → ∀ p ∈ (L : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → r.den ≤ p.2

theorem sbh_nil : SBH [] := by
  intro V _ _ w A g hw hs hg p hp hd
  exact absurd hp List.not_mem_nil

theorem sbh_cons {d : List ℕ} {s n : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V),
      Symm w → Simple w A → g ∈ A → degs w A = (d : Multiset ℕ) → tau w A g ≤ (s : ℤ))
    (hn : Nat.digits 10 n = d) (ht : SBH l) : SBH ((n, s) :: l) := by
  intro V _ _ w A g hw hs hg p hp hd
  rcases List.mem_cons.mp hp with rfl | hp
  · subst hn
    exact h V w A g hw hs hg hd
  · exact ht V w A g hw hs hg p hp hd

theorem SBH.get {L : List (ℕ × ℕ)} (h : SBH L) {V : Type} [Fintype V] [DecidableEq V]
    {d : List ℕ} {s n : ℕ} (hmem : (n, s) ∈ L) (hn : Nat.digits 10 n = d) (w : V → V → ℕ)
    (A : Finset V) (g : V) (hw : Symm w) (hs : Simple w A) (hg : g ∈ A)
    (hd : degs w A = (d : Multiset ℕ)) : tau w A g ≤ (s : ℤ) := by
  subst hn
  exact h V w A g hw hs hg (n, s) hmem hd

theorem SBH.append {L1 L2 : List (ℕ × ℕ)} (h1 : SBH L1) (h2 : SBH L2) : SBH (L1 ++ L2) := by
  intro V _ _ w A g hw hs hg p hp hd
  rcases List.mem_append.mp hp with hp | hp
  · exact h1 V w A g hw hs hg p hp hd
  · exact h2 V w A g hw hs hg p hp hd

theorem denh_nil : DENH [] := by
  intro V _ _ w A s t r hw hs hsA htA hst hc hr p hp hd
  exact absurd hp List.not_mem_nil

theorem denh_cons {d : List ℕ} {T n : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ),
      Symm w → Simple w A → degs w A = (d : Multiset ℕ) → s ∈ A → t ∈ A → s ≠ t → Conn w A →
      IsRes w A s t r → r.den ≤ T)
    (hn : Nat.digits 10 n = d) (ht : DENH l) : DENH ((n, T) :: l) := by
  intro V _ _ w A s t r hw hs hsA htA hst hc hr p hp hd
  rcases List.mem_cons.mp hp with rfl | hp
  · subst hn
    exact h V w A s t r hw hs hd hsA htA hst hc hr
  · exact ht V w A s t r hw hs hsA htA hst hc hr p hp hd

theorem DENH.get {L : List (ℕ × ℕ)} (h : DENH L) {V : Type} [Fintype V] [DecidableEq V]
    {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hw : Symm w) (hs : Simple w A) (hsA : s ∈ A)
    (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w A) (hr : IsRes w A s t r) {d : List ℕ} {n T : ℕ}
    (hmem : (n, T) ∈ L) (hn : Nat.digits 10 n = d) (hd : degs w A = (d : Multiset ℕ)) :
    r.den ≤ T := by
  subst hn
  exact h V w A s t r hw hs hsA htA hst hc hr (n, T) hmem hd

end A340708F

namespace A340708F
open Finset
namespace Enum
namespace D3x10_4x1
def cls : Cls := mkCls 11 [3,3,3,3,3,3,3,3,3,3,4]
def bound : Nat := 6020
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [256,514,1030,65984,263940,527882] [483347,274437,274433,106180613,483332,344068,344065,413711,479233,274436,274433,274433,105197573,413700,483329,344065,409601,475137,204807,270343,274433,413703,344072,344065,274439,40926126081,106180614,40926126084,344068,344065,274451,274433,339974,339969,106180610,344071,344075,344066,344082,344065,274436,274433,274433,106180610,106180609,344069,344086,344065,413697,274437,274433,413711,413728,413710,274452,274433,274434,105197574,413700,274451,274433,274433,105197573,344080,409601,274437,274433,339973,622609,204805,204801,123936770,274437,274433,339972,339969,106180610,344069,344073,344086,344065,413697,274437,274433,413709,466963,105197577,413710,274451,274433,274433,105197573,344078,409601,274437,274433,339973,466953,483329,204806,204801,270341,270337,10412662849537,622593,27182505986,10412662849538,344067,10412662849538,622606,483329,10412662849537,270339,270337,274434,335875,27182505986,344069,344085,124076034,483329,344068,622593,106110978,274436,106110977,106110990,106110990,622610,106110988,622602,274450,274434,274434,401416,124006418,31242657802,40926195737,31242657803,622630,483329,274436,274433,274433,622625,344065,274438,344074,401411,31512010754,401412,31512010754,483338,622593,344069,401412,31512010757,483340,274434,274436,344069,401412,483339,344069,401412,123084808,124076035,483339,622593,274436,274434,339973,622617,344069,124006401,483329,204804,204801,204802,270340,270337,274433,27182505986,27182505986,483329,344068,106110978,106110978,274435,40908300289,124006402,2083945062932487,483342,274436,274433,274433,2083945062932487,344076,31512010756,274435,274435,344069,401412,10476872474629,483337,274436,274434,339973,123084807,344076,124006401,483329,622593,413697,479233,204805,204801,204801,270340,270337,270337,88285206,483329,274437,274433,335876,106180610,88285189,483345,413697,479233,344065,409601,475137,274433,339969,405505] = 247046518865920 := by decide +kernel
theorem c1 : K 247046518865920 [8446128,33784516] [135169,141623297,200710,204801,159518721,266244,413700,344069,274442,31744790530,141623299,339971,344065,141623303,344068,344075,344066,141623311,159518721,274435,274434,36309106690,106180611,9304311660546,344069,344086,344065,141623297,159518721,413697,274437,274433,45037178279710793334787,413706,141623307,159518738,141623297,274434,274433,274435,105197574,413700,141623312,159518721,141623297,344065,409601,274437,274433,339973,141623314,159518721,200709,204801,204801,274439,274434,339972,344065,106180611,344069,344073,344086,344065,141623297,274436,274433,106180610,344069,413712,274437,274433,45037178279710793334787,105197577,413710,141623312,274435,274433,274434,105197574,141623310,344065,409601,274437,274433,339973,204824,123867137,141623297,270340,274433,274433,335875,344073,123867140,141623311,344068,31763599362,123867137,141623297,274439,2682148358393858,123867171,123867177,141623297,274435,274434,274433,31745773595,31745773604,141623297,123867137,141623297,344065,274438,344074,36326932497,123867146,141623297,123867137,274435,274435,339973,123867153,344069,36309106689,31763599380,36309106689,123867137,141623297,123867137] = 247051887575040 := by decide +kernel
theorem c2 : K 247051887575040 [33784517] [204805,40926056449,270341,274433,36291280897,40926056449,27182505987,40926056449,344068,9299730432002,40926056449,36291280911,344068,10477124063235,40926056461,36291280897,270339,274433,274434,335875,27182505987,686631079546851329,344069,344085,344084,344067,344068,40926056449,106110979,40926056449,274434,274435,9304310611971,40926056449,40926056485,274436,9304293834753,9304293834766,9304293834767,9304293834832,274434,274434,274434,401417,10477106237458,10477106237476,274484,274434,274433,10477106237443,10477106237475,40926056496,274436,274433,274433,40926056481,344065,274438,344074,401412,401416,40926056487,344069,401413,10477124063253,10477124063242,40926056465,274434,274436,344069,401413,10477106237451,344069,401413,344114,10477155520523,40926056449,274436,274434,339973,344102,10477106237441,40926056449,204804,204802,204801,36291280898,270340,274433,274433,27182505987,2381903837593602,344069,344068,106110979,106110977,9304293834754,274435,274434,274433,274521,274433,45037178279710793334787,274510,274433,274434,274467,274433,274433,344095,274438,401422,36341612546,401413,401409,36341612546,344102,401413,36341612546,344089,401413,401409,2630337395097610,344094,274451,274435,344069,401413,344092,274446,274434,339973,344091,274456,274433,339973] = 247052961316864 := by decide +kernel
theorem c3 : K 247052961316864 [16892259,4223065] [141623297,204805,204801,204801,270340,270337,27182505986,344069,344066,106110978,106110977,274435,106110977,106111001,274482,274433,45037178279710793334787,141623329,141623342,274434,274433,274435,141623327,274435,274433,274434,141623326,344065,274438,401420,401409,401420,401409,141623297,141623325,344069,401411,401409,141623297,2630337395097610,141623312,344069,401412,2630337395097610,141623320,344069,141623314,274440,274436,344069,401412,141623320,344069,274454,274435,344069,344090,141623315,274437,274433,339973,413697,204806,204801,687212803321364483,270338,270337,274435,141623316,270339,270337,274434,36309106728,141623303,88285186,274438,335878,335875,141623297,88285194,2647998787092489,2647998787092484,141623303,2647998787092489,2647998787092481,88285189,2647998787092488,2647998787092484,2647998787092489,2647998787092489,9299730432001,2647998787092489,2647998787092481,141623302,88285189,274435,274435,335875,141623297,106180612,105193481,141623382,141623328,274436,274434,335875,335876,106180611,105193481,106180623,2683260804136966,106180612,105193506,9304311660559,9304311660567,9304311660559,9304311660571,159846438,9248525385751,141623308,413697,274437,274433,141623322,204803,204801,204803,270339,270337,274434,141623333,88285186,88285187,274436,274434,335875,335876,106180611,105193478,106180612,105193497,9304311660548,9304311660557,105193506,141623323,413697,274437,274433,204825,204801,204802,270339,270337,270338,270362,270337,274433,36291280897,88285186,88285186,274436,274434,335876,106180611,88285189,6963286384645,88285207,274437,274433,335876,106180610,105193478,105193475,9299730432021,413697,274437,274433,159846422,141623300] = 247063698735104 := by decide +kernel
theorem c4 : K 247063698735104 [2111533,1055767,263942,4223088] [344065,409601,204805,204801,204801,87302150,344069,413697,274433,339969,405505,622592,135170,135169,135169,200709,200705,31728013314,274437,274433,106180610,45018803874706098421763,413697,274437,274433,45037178279710793334787,105197577,274449,274433,274433,344065,409601,274437,274433,339973,123867151,622593,204804,123867137,270341,274433,682405514357964802,27182505987,45018803874706098421762,123867137,344068,106110979,274436,274434,174696410974187094018,174769031518178443267,11524813792790150181617675,123867150,274436,274433,274433,344082,274438,401420,401416,123867147,344069,401413,11529536159273011236765703,123867145,274436,274434,339973,344082,31745773569,123867137,204806,204801,10412662849538,270339,270337,27182505986,10412662849538,344067,622593,106110978,686932432151248898,274434,274434,175854702635586289667,11524813792790150181617674,622606,686932432151248899,274434,274433,274435,622653,274436,274433,274433,344065,274438,401420,622605,401412,11529536159273011236765703,622603,344080,401411,401422,11529536159273011236765703,622612,344069,11529536159273011236765703,622601,344069,2630337395097612,622601,274434,274436,344069,401412,687195137382940682,344077,344091,173394571614781636620,622597,274436,274434,344069,152567821,274438,274433,339973,204804,204801,204802,270340,270337,27182505986,344069,106110978,106110978,274435,40908300289,11524813792790150181617676,274450,274433,45037178279710793334787,156322005969492180994,274465,274433,274434,274453,274433,274433,344065,274438,401419,401410,401420,401410,401412,11529536159273011236765703,344088,401412,11529536159273011236765703,344077,11529536159273011236765703,344076,2630337395097610,274439,274435,344069,344082,274449,274434,344069,274448,274433,339973,622593] = 247261267230720 := by decide +kernel
theorem c5 : K 247261267230720 [4223089,2111545,1055773,527887,65986] [413697,204806,204801,687212803321364483,687212803321364481,622593,270340,270337,274433,10343674937345,88285186,2647998787092483,274435,274435,335875,335876,106180612,105193481,10343742046213,40908369924,462865,105193481,6971689795628,2645791258116115,462866,462849,462855,2647998535434249,622597,274437,274433,335876,106180610,105193481,106180612,622600,152567821,2647998535434256,622598,2647998535434247,622597,2647998535434249,413697,274437,274433,462862,462849,204806,204801,204803,270339,270337,274434,270357,270337,274433,88285201,88285187,274436,274434,335876,106180611,40890474501,6963286384646,40890474514,274437,274433,335876,106180610,105193479,40907382787,105193491,413718,274437,274433,462862,462849,622593,204805,204801,204801,270340,270337,270337,88285186,88285185,274437,274433,106180610,88285189,413697,274437,274433,173394571614781636625,622595,344065,409601,204805,204801,204801,87302150,344069,413697,274433,339969,405505,483328] = 247939872063488 := by decide +kernel
theorem c6 : K 247939872063488 [263948] [135173,135169,40674328577,622593,106041346,40674328578,204803,204802,204802,270338,270338,40674328578,2664482955722767,270346,270338,31745908739,159588377,40674328578,270339,274433,40926126081,40674328577,40674328577,88285187,88285186,274436,40674328578,88285187,88285186,397334,397315,40674328578,88285189,397315,40674328600,274437,8131517358083,40890474498,31762685954,40890474510,40890474499,397333,397314,397315,31511023622,40890474510,397315,31477600264,40890474509,397314,40890474522,11524813864282612456030221,40674328579,274436,274434,335876,335874,40674328587,31511023628,10477124132868,40674328588,31511023622,31511023620,682411171098198023,31511023620,40134508551,40674328578,40674328578,10477124132869,30939680775,682107620057022483,10477124132896,10476300144647,2385275638579231,40674328578,40674328578,40674328577,274438,397323,40674328590,397322,31512006658,682411171349856262,397320,31512006657,682411171349856262,40674328578,40674328578,274434,274436,397320,397338,31191339021,10412746670086,10412746670083,274442,274435,397320,10412681658386,10476551802893,10412681658373,10468012265481,10412681658378,40674328579,40674328578,622593,483329,40674328577,344065,204806,204801,31511941121,483329,204802,204801,204804,87302150,344069,397315,397326,483346,344069,397316,123080712,124076035,10412746670083,483336,397323,10412746670090,483331,10412746670083,87302151,87302148,397315,397326,44722497682414052114440,483336,159588353,344069,2665650852003842,123080712,124076035,159588357,2665650852003847,483330,397323,174697237832767963150,159588353,483331,159588357,87302152,87302147,397316,123080712,31762685955,10412746670083,40889491467,2665651103662082,123080712,10477123149827,10477123149832,2665651103662090,10412663832579,10412663832578,397323,10412663832597,483330,622593,40674328578,483329,274433,339969,204806,204801,270342,397323,622606,483331,40674328581,622594] = 248077311016960 := by decide +kernel
theorem c7 : K 248077311016960 [263949,131975,16497,8249,4125,2063] [135173,135169,135170,200708,200705,200706,266244,6958721798146,27164610562,27164610562,274435,274434,124006402,533489936111046662,483329,274436,274433,344065,8067074953220,274435,274435,339973,2064076241244166,483329,344069,483340,274436,274434,344069,483329,200709,200705,204801,159518721,27164610562,27164610562,274434,274434,124006403,533489936111046662,159518721,483329,274436,274433,344065,8067074953220,274434,274436,344069,2064076241244166,483329,344069,483340,159518721,274436,274434,344069,483329,106041346,106041346,204803,106041345,123936771,270339,274433,2682152653361153,270355,274433,274433,88285187,88285186,274437,8131517358083,335876,124067843,106041345,2682148106735624,106041348,31763669006,274436,274434,335876,335874,335877,27182370819,10476585160710,27182370820,533207357294317578,10476585160711,8062798008325,10476585160723,10476585160707,274447,274433,27182370818,2083945061879816,106041354,274437,274433,533207357294317583,204806,40908230657,123936770,40908230657,270340,274433,274433,88285187,88285185,40908230657,31763668994,274436,274434,335877,10472542834692,31763668997,10472542834692,533207357294317578,31763668997,31763669009,274447,274433,10472542834690,2083945061879816,40908230674,274437,274433,533207357294317583,40908230658,483329,204805,204801,204801,270340,270337,88285186,483329,274437,2065175769518084,88285189,88285198,8067074953229,274434,274436,2064076241244170,40922124290,2064076241244177,483334,274435,274435,2064076241244170,119934977,2064076241244177,483338,274436,274434,483345,344065,31511941124,204802,204801,31511941121,483329,204803,204801,10476872404993,483329,204804,204801,204802,87302150,344069,397334,87302151,87302148,123936780,8062798008333,30939680769,10476300144642,483335,274433,339969,204806,204801,270342,397323,397314,462851,483333,159780865,622593,413697,479233,135174,135169,135169,200709,200705,200705,266244,22601207810,483329,274437,106180610,413697,479233,88215554,483329,204804,88215553,106110978,1783705087774726,88215557,106110977,483329,413697,479233,274433,26930712579,204804,204803,270342,331781,331777,413697,274438,123936769,26930712582,123936769,413697,483329,413697,344065,409601,475137,274433,339969,405505,204801,270337,335873] = 281474976710656 := by decide +kernel
theorem c8 : K 281474976710656 [129,65,33,17,9,5,3] [552961,618497,65543,65537,65537,131078,131073,131073,196613,8122371604482,413697,2365406582079491,344065,409601,274437,274433,339973,31710117898,622593,204804,204802,141762562,106110979,36344897538,2365406582079491,274436,274433,274433,344065,156249950643180208132,274436,274434,344069,274445,274433,339973,552961,618497,413697,9239851565059,204803,204801,204803,270339,270337,274434,552973,88285186,88285187,274436,274434,335876,106180611,40890474501,40890474509,552961,413697,274437,274433,622606,552961,344065,409601,204805,204801,204801,87302150,344069,413697,274433,339969,405505,123797506,622593,135173,123797505,141692930,200708,204801,141692929,266244,6958721798147,27164610563,27164610561,141692929,274435,274434,31745703938,123797505,141692929,344065,156249950643180208132,274435,274435,344069,123797513,141692929,123797505,622593,106041347,622593,204803,106041345,123797505,270340,274433,274433,45018803874706098421762,88285188,2381908384354306,123797505,274437,274433,335878,27182370818,44740945272003563290631,123797513,106041345,123797505,36344827906,204803,36344827905,31727878147,270339,274433,10477088342017,36344827917,88285187,36344827905,274437,2081668443734019,36344827905,40890474501,8131499327499,274436,274434,335877,9304311730179,2682143778078725,2682143778078734,274444,274433,9304311730179,44740945272003563290630,44740945272003563290640,36344827911,274437,274433,622606,123797505,204805,204801,204801,686932432151248898,88285186,88285185,274437,45018732103058366529540,88285189,622599,175854422277552734212,274434,274436,175917435138130378762,175917435138130378766,123797507,622593,274436,274434,123797518,344065,610351369682026500,204802,204801,610351369698803715,682408963736731650,175926197288512389123,123797505,622593,204804,204801,204802,682691538225070082,87302151,87302148,31727878153,156317769555518947341,622594,123797508,274433,339969,204806,204801,270342,397324,397313,141955075,622594,552961,618497,413697,36093100035,135172,135169,36093100033,552961,88215554,36093100034,204803,40890404865,36093100034,1783705087774728,26661359620,26661359619,36344897544,40890404880,10472021823490,686929056039636994,687210526721314822,36344897546,36093100034,36344897537,36093100033,552961,413697,36093100033,274433,26930712581,204802,204805,274438,331779,26930712578,413700,331783,26930712578,26930712579,141832196,331781,26930712578,413710,552961,36093100034,413697,204803,204804,270342,331780,331779,10472291176450,175853838355023532033,175853838355023532034,331781,331779,413709,274438,141762561,331781,10472291176449,141762561,413697,274438,9239869325314,9239869325314,413697,552961,36093100034,413697,622593,552961,344065,409601,135174,135169,135169,10343745126401,70389762,413697,10343745126402,344065,409601,274433,339969,405505,204801,270337,335873,483329,548865,614401,413697,479233,544769,344065,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (ce w c8)))))))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 6020 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6020 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x10_4x1

namespace D3x8_4x1
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,3,4]
def bound : Nat := 1200
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [344091,274436,204808,270341,274433,274439,274439,274447,274433,483329,204803,204801,88285186,274436,344075,204804,204801,344074,483335,8067073835015,87302154,344073,483339,204802,204801,204802,87302149,483337,274433,339969,204804,204801,270340,135185,105971713,200708,204801,123867137,266242,105971722,123867146,274435,27182301186,105971713,123867137,200707,204801,204801,274439,105971723,274435,204805,88215553,105971713,88215570,105971713,204803,31763599361,31763599370,31763599370,27164475398,31763599394,204802,204802,204801,27164475394,105971734,204803,204801,204801,274452,204805,105971738,274436,105971723,274436,7998119477264,27182301189,105971719,204802,204803,274436,105971731,204803,204802,270340,274449,27164475393,105971713,483329,135172,135169,135169,200707,200705,22601207810,274436,88215554,483329,204802,88215553,533472270641004553,204812,204801,8067073835010,483348,204802,204801,204802,483340,274433,204805,331785,331777,331783,331777,483329,7998119477253,483334,274436,331779,7998119477253,483333,274436,7998119477255,204803,204803,274436,274444,483335,204804,204801,270340,344065,135173,135169,31511871489,483329,70389762,31511871490,204803,204802,266242,266243,31511871490,87298055,31763669001,31763669000,31511871498,31511871490,483329,344065,31511871489,135171,135169,135170,200706,200705,200706,200716,200705,204801,123867137,70389762,70389762,204803,204802,266243,88285187,70389764,31761567748,70389770,204804,204801,266243,88285186,31745773573,87298050,31745773578,344065,204804,204801,483339,274433,339969,135172,135169,135169,69406725,274436,344065,204801,270337,335873,413697,479233,65541,65537,65537,131076,131073,131073,196611,5785909395458,22583312386,483329,204802,204802,106110978,413697,479233,274433,6894262550531,204802,204803,274436,413700,483329,413697,88145922,483329,135171,88145921,106041346,200706,204801,106041345,483335,70389763,483329,204804,6958704955394,88145921,70389764,27182370821,204803,204802,266244,22601072643,27182370820,27182370824,483331,88145921,204804,204801,413704,479233,274433,26930642947,135170,135169,26930642945,413697,483329,413697,204801,270337,135173,135169,200709,344073,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1200 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1200 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x8_4x1

namespace D3x8_4x3
def cls : Cls := mkCls 11 [3,3,3,3,3,3,3,3,4,4,4]
def bound : Nat := 11760
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [256,514,1030,131968,263938,527878,8446064] [483346,413700,479233,344068,344065,409604,274448,344079,344065,344065,413697,344071,344066,413700,344078,344065,409604,622593,688129,483329,274437,274433,339973,339969,344066,622606,106180610,344070,344066,405507,124076035,45471772676,45471772686,622593,483329,344068,344065,692240,622593,413697,479233,274436,274433,274433,105197573,413700,483329,344065,409601,475137,204807,270342,344079,344065,413697,344071,344066,409604,413710,344068,344065,270341,274433,159588353,335875,159588360,344066,344066,344072,344065,159588353,413697,344070,344067,413700,413710,159588353,344068,344065,692225,274438,123936769,339974,344065,344065,344090,344065,31763668999,123936801,344068,344065,274447,40926126081,339973,344065,344066,40926126094,106180611,40926126081,344068,40926126084,45471772676,344080,344066,405508,10477124132867,344100,344065,10477124132867,40926126111,344068,344065,692240,274437,274433,339973,339969,339971,339969,106180610,344070,45471772680,344077,344102,344067,344093,344066,344097,344065,692225,274436,274433,274433,339971,339969,106180610,106180609,344068,692241,344069,692272,344067,344066,344082,344065,413697,274437,274433,413710,413716,45470789661,413716,413711,45470789671,413707,413721,692245,274435,274433,274434,105197573,413700,105197599,105197571,413710,692241,274442,274433,274433,105197573,344080,409601,274437,274433,339973,692244,622593,688129] = 246775935926272 := by decide +kernel
theorem c1 : K 246775935926272 [8446065,4223033,2111517,1055759,263940,527882,16892256,33784514] [483329,204806,204801,270341,270337,335877,622593,27182505986,344070,124076035,622616,483329,344068,270339,270337,274434,177414145,335875,27182505986,344069,177414172,344068,124076034,483342,344068,622593,106110978,274436,106110977,106110990,106110998,106111001,622613,106110988,622608,274447,45471703041,124006403,45471703041,31242657802,31242657794,40926195722,11644834226198,763790489680093186,40926195732,45471703044,40926195713,31242657803,45471703077,2983556044627970,622608,483329,274436,274433,274433,622622,344065,274438,344074,401410,31512010754,483331,401417,31512010754,31512010754,159727623,401412,31512010754,483344,622593,344069,401412,31512010757,483337,274434,274436,339973,401411,11645103579140,195530365366980386817,195530365366980386818,401412,483345,344069,159657985,401412,11645103579137,159657985,483329,344069,401412,11645103579141,483339,622593,274436,274434,339973,622614,344069,124006401,483329,692225,622593,413697,479233,204805,204801,204801,270340,270337,270337,88285205,483329,274437,274433,335876,106180610,88285189,483344,413697,479233,344065,409601,475137,274433,339969,405505,135168,200710,266246,413702,344071,344066,409604,266254,344072,344066,344065,413697,344070,344067,413700,344076,344066,409604,692225,274438,339979,344065,344077,344090,344066,344094,344065,274436,274434,339972,339970,344065,339989,344065,339971,344065,106180611,344070,344065,45471772678,45471772680,45471772686,344070,344087,344102,344067,344093,344066,344097,344065,692225,274437,274433,106180610,344070,344067,344077,344066,692239,274436,274433,106180610,344069,692252,344067,344066,413710,274437,274433,413710,413718,45470789654,413718,413721,45470789662,413700,692244,274435,274433,274434,105197573,413700,413710,692241,105197580,105197571,274451,274433,274433,344065,409601,274437,274433,339973] = 247049740091392 := by decide +kernel
theorem c2 : K 247049740091392 [33784515] [200710,204801,159518721,266244,344069,2081668460711938,159518723,177414145,413697,344069,413704,159518730,177414145,159518721,274438,31744790530,339972,11645336358913,339989,344065,339971,344065,344075,344065,344114,344087,344102,344067,344093,344066,344097,344065,159518721,274435,274434,274433,2984656058388481,339972,344065,339970,344065,159518721,106180611,106180609,344068,106180612,106180630,344069,159518739,344067,159518751,344069,159518739,344081,344067,159518748,344068,344065,274437,274433,106180610,344070,344067,159518744,274435,274433,106180610,344069,344093,344067,344080,344066,159518734,413697,274437,274433,413710,413718,413721,159518741,413708,159518736,274447,274433,274435,105197573,413700,413719,105197592,105197571,40872579092,413700,40872579094,105197575,105197570,10472291176451,159518736,274436,274433,274433,344065,409601,274437,274433,339973,159518739,692225] = 247050813833216 := by decide +kernel
theorem c3 : K 247050813833216 [33784516,135138068] [204805,123867137,270341,274433,335877,335875,344075,344065,123867155,344081,31763599363,344078,31763599362,123867151,344068,692225,270340,274433,274433,335875,123867166,344080,123867185,692240,344069,692252,344068,31763599362,123867150,344068,274438,106110977,123867137,106110988,123867139,106110993,123867137,274435,2682148358393858,123867297,123867152,123867158,123867145,123867170,692225,274436,274434,11645337342053,11645337341979,692383,274435,274434,274433,692246,692254,31745773579,31745773582,31745773577,692236,692239,692250,31745773578,692252,692239,123867161,274436,274433,274433,692238,344078,274438,344074,123867149,123867160,344069,123867146,123867142,123867145,123867174,344069,31763599390,123867148,692225,274435,274435,339973,692244,692251,692236,123867146,344069,692246,692245,31763599363,123867153,274436,274434,339973,692234,344078,31745773569,123867137] = 247052156010496 := by decide +kernel
theorem c4 : K 247052156010496 [270276138] [204802,40926056449,270341,274433,335877,40926056449,27182505987,40926056449,344068,344065,40926056495,344085,10477124063235,344091,10477124063235,10477124063246,40926056449,344068,270339,274433,274434,335874,335875,27182505987,686631079546851329,344068,344065,344142,344094,344093,344110,344066,344067,344068,40926056449,106110979,40926056449,274434,45471703041,40926056449,40926056463,40926056458,763790489662132250,40926056468,45471703044,40926056449,274436,274434,401420,401414,401451,401422,274738,274434,274434,401416,401414,401447,177610755,401411,401421,10477106237476,10477106237554,10477106237450,10477106237490,10477106237473,274526,274434,274433,401417,401411,10477106237463,10477106237453,10477106237450,10477106237490,10477106237473,10477106237441,40926056539,274436,274433,274433,40926056478] = 247052290228224 := by decide +kernel
theorem c5 : K 247052290228224 [270276139,67569035] [344065,274438,344074,401411,401428,10477124063243,10477124063242,401418,10477155520554,10477155520518,40926056469,344069,401413,10477124063254,10477124063245,10477124063239,40926056457,274434,274436,339973,401412,401438,10477155520550,10477155520517,344082,10477106237441,401413,177610763,10477106237469,344069,401413,177610763,344131,10477155520525,40926056454,274436,274434,339973,344099,10477106237441,40926056449,692225] = 247052961316864 := by decide +kernel
theorem c6 : K 247052961316864 [33784518] [204805,204801,270341,270337,27182505986,344070,344067,270339,270337,27182505986,344069,177414145,344067,270340,270337,27182505986,344069,344066,344067,106110978,274436,106110977,106110990,106110986,106111006,106110995,274453,45471703041,45471703091,45471703088,274459,274434,274678,274433,274558,274433,274435,274582,274433,274434,274554,274433,274433,344065,274438,344074,401410,401420,401430,344100,401411,401430,344112,344086,274447,274436,339973,401411,401428,344097,401411,177610764,401421,344131,344089,274450,274435,339973,401411,401427,344130,344099,274460,274434,344069,274446,274433,339973,692225] = 247054035058688 := by decide +kernel
theorem c7 : K 247054035058688 [33784519] [204805,204801,204801,270340,270337,27182505986,344069,692225,344067,106110978,106110977,274435,106110977,106111008,106110997,692240,692248,274449,274433,177483855,177483791,692363,274435,274433,274434,692245,692255,274446,274433,274433,344065,274438,401420,401409,401421,401409,401418,344112,177483777,401411,401409,401421,177483797,177483787,344085,401411,401409,401412,344130,344099,692249,274435,274435,339973,401412,692242,344076,692240,344075,692240,274439,274434,344069,274452,274433,339973] = 247055108800512 := by decide +kernel
theorem c8 : K 247055108800512 [4223065,2111533,1055767,131971,65986,527896] [413697,204806,204801,270341,270337,270396,270337,274435,177414145,177414167,270358,270337,274434,159846421,45150048257,270368,270337,274433,88285199,274438,335878,335875,335876,88285194,88285288,88285287,88285218,274435,274435,335874,335875,335876,106180612,105193481,106180625,195530065131317170182,106180625,45453877269,45453877265,45453877269,45453877344,45453877257,45453877277,274436,274434,335875,335876,106180611,105193481,45470785559,106180643,106180624,159846428,105193486,45470785546,45453025318,11567473561699,159846411,45470785537,159846416,11567473561601,274460,274433,335876,106180610,105193481,45470785538,106180612,413775,274437,274433,692248,204804,204801,204802,270339,270337,270338,692262,270343,270337,274433,88285205,88285186,274436,274434,335875,335876,106180611,88285189,106180612,88285211,6963286384645,692246,88285192,274437,274433,335876,106180610,105193478,105193475,105193494,692238,413714,274437,274433,159846422,692225,204805,204801,204801,270340,270337,270337,88285186,88285185,274437,274433,106180610,88285189,413697,274437,274433,344085,409601,204805,204801,204801,87302150,344069,413697,274433,339969,405505,622593,688129,483328] = 248008591540224 := by decide +kernel
theorem c9 : K 248008591540224 [4223176] [135169,135169,200710,200705,266245,6958721798146,266243,6958721798146,622593,27164610562,274436,274434,622620,274434,274434,124006403,40926195771,622593,483329,274436,274433,344065,274438,344074,483341,483348,159727626,483353,622593,344069,483338,274434,274436,339973,483340,483359,483337,45217091586,483358,344069,159657985,159658005,483329,344069,483338,622593,274436,274434,344069,483329,200708,200705,204802,177344513,266244,6958721798146,27164610562,274436,274434,11645337341990,177344567,274435,274434,124006402,177344531,483339,274436,274433,344065,274438,483351,11654513692674,483341,45485527041,483338,11654513692674,483353,344069,45435981825,119934984,45435981834,483331,11654513692674,45435981843,483338,344069,119934984,40922124296,483331,45485527041,2963614242115586,483331,483368,344069,483338,177344513,274435,274435,339973,119934984,177344518,177344534,483335,344069,483344,274436,274434,344069,483329,622593] = 248017181474816 := by decide +kernel
theorem c10 : K 248017181474816 [8446354] [106041345,204805,106041345,270341,274433,123936769,270351,274433,2981219816116225,622606,270340,274433,274433,88285187,274438,88285190,88285187,622610,106041345,88285189,274445,335878,31762685955,335892,335904,106041383,763191109309632526,106041355,763191113587822593,195602421792517591042,106041348,622611,274438,335879,31763668994,622610,335877,31763669002,31763669005,10477124132884,10477124132877,10477124132871,622630,31763668997,31763669007,274443,274435,335875,335903,159658009,335877,27182370820,27182370853,27182370836,11571835506705,27182370830,50055773535050802663467,50055773535050802663431,10472542834700,11644816265218,11644816265218,11644816265219,10472542834689,10472542834703,50074220276916915933194,10472542834689,10472542834689,10472542834702,10472542834707,11644816265311,622623,274437,274433,27182370818,622613,106041345,274437,274433,204818,45471633409,123936771,45471633409,270339,274433,40926126081,270359,274433,274433,88285187,88285186,45471633409,274437,8131517358083,40890474498,31762685954,40890474513,40890474499,40890474510,45471633409,40890474501,31763669010,274435,274435,335875,335874,335886,31763668993,335891,31511023629,31763669000,2983555741650946,195377223115122872325,11640773939204,11640773939211,194224020144129380354,11640773939214,11640773939216,31763668997,10476300144648,194224020144129380359,31763668995,11576383115266,11576383115266,11576383115296,31763669021,31763669007,274444,274434,335876,335874,10477124132878,335877,11640773939203,10477124132870,50055773535050802663431,11640773939201,50055773535050802663425,11640773939201,50074219996541400256514,10477124132876,11640773939204,11640773939216,10477124132872,10477124132885,274451,274433,11640773939202,45471633442,274437,274433,622613] = 248021476442112 := by decide +kernel
theorem c11 : K 248021476442112 [8446355,2111589,1055795,263949,131975,16497,8249,4125,2063,516,1034,66240,264964,529930,8478896] [483329,204805,204801,204801,270340,270337,88285186,483329,274437,622614,88285189,622612,274438,45485527055,622593,119934990,45485527041,11654513692674,622597,622608,483329,274434,274436,119934986,45485527041,11654513692674,119934991,45485527041,159657985,483363,622593,274436,274434,483343,344065,204806,204801,31511941121,483329,204802,204801,11645103509505,483329,622593,204804,204801,204802,87302150,344069,397332,87302151,87302148,123936778,30939680782,11644531249153,622593,483333,274433,339969,204806,204801,270342,397323,622606,692225,622593,413697,479233,135174,135169,135169,200709,200705,200705,266244,22601207810,483329,274437,106180610,413697,479233,88215554,483329,204804,88215553,106110978,1783705087774726,88215557,106110977,483329,413697,479233,274433,26930712579,204804,204803,270342,331781,331777,413697,274438,123936769,26930712582,123936769,413697,483329,413697,344065,409601,475137,274433,339969,405505,204801,270337,335873,65536,131073,196615,274438,344082,344066,274446,274434,339972,339970,344065,106180611,344070,344065,45471772680,344079,344067,344077,344066,692239,413697,274437,274433,413710,45470789654,413706,692244,274435,274433,274434,105197573,413700,344089,409601,274437,274433,339973,196620,274438,339976,344066,344065,344075,344065,344089,344067,344077,344066,274450,274434,339972,339970,344065,106180623,344070,344065,405507,344102,344067,344090,344066,274445,274434,274433,339970,339970,339969,106180611,106180609,344068,344065,106180629,344069,344093,344067,344080,344066,413710,274437,274433,413710,413706,413726,413715,274453,274433,274435,105197573,413700,105197592,105197571,413709,274459,274433,274434,105197573,413700,344080,409601,274437,274433,339973,692234] = 387788302188544 := by decide +kernel
theorem c12 : K 387788302188544 [33915588,135662356] [204805,270342,31726895105,335878,344077,8131498344450,31726895115,344068,270340,274434,335876,335877,335875,344075,344065,344118,344082,344097,344067,344068,692225,270341,274433,344075,344065,344084,344067,692225,270340,274433,344094,692268,344069,692225,344067,274438,106110977,106110991,106110998,106111000,274447,274435,692585,274436,274434,692301,274435,274434,692275,692251,692239,274461,274433,692310,274435,274433,274434,692248,692239,692258,274449,274433,274433,344065,274438,344074,344105,344150,344078,692231,274435,274435,339973,692250,692236,692255,692245,692235,344085,692234,344078,274451,274434,344069,274443,274433,339973] = 387789644365824 := by decide +kernel
theorem c13 : K 387789644365824 [542649428] [204801,204802,270340,10477087358977,335877,10477087358977,27182505987,10477087358977,344068,344065,10477087359023,344085,2682143777095683,344091,2682143777095683,2682143777095694,10477087358977,344068,270339,270338,274433,177414145,335876,177414145,335875,27182505987,344069,177414240,344069,177414172,344068,177414161,344082,177414145,344067,344068,270341,274433,27182505987,344070,344065,344111,344067,270339,274433,27182505987,344069,344111,344065,344094,344066,344067,270340,274433,27182505987,344069,344110,344065,344122,344066,344067] = 387789711474688 := by decide +kernel
theorem c14 : K 387789711474688 [542649429] [106110979,274435,106110977,106110990,106110998,106111001,106111007,106111011,106110987,106111008,106110995,274453,45471703041,45471703152,45471703119,45471703054,45471703057,45471703095,274460,274434,274546,274434,274619,274434,274678,274433,274558,274433,274435,274582,274433,274434,274554,274433,274433] = 387789778583552 := by decide +kernel
theorem c15 : K 387789778583552 [271324715,67831179,16957795] [344065,274438,344074,401411,401423,401443,344107,401412,401442,344123,344086,274447,274436,339973,401412,401440,344103,401412,177610763,401441,177610763,344131,344089,274450,274435,339973,401412,401428,344144,344099,274460,274434,344069,274446,274433,339973,692225,204806,204801,106110978,274437,274433,274478,274433,274435,274481,274433,274434,344106,274438,344074,401410,401411,344078,401411,344086,274440,274436,339973,401411,344078,401411,344089,274441,274435,339973,401411,344099,274446,274433,339973,692225,204805,204801,106110978,274437,274433,177483814,692279,274435,274433,274434,692243,344075,274438,401420,401411,344086,177483777,401411,177483786,344078,401411,344099,692234,274435,274435,339973,401411,692240,344075,274452,274433,339973] = 387792597155840 := by decide +kernel
theorem c16 : K 387792597155840 [4239449,2119725,1059863,529932,8478928,67831432,135662866] [413697,204806,204801,270341,270337,270376,270337,274435,177414145,270367,270337,274434,270380,270337,274433,88285186,274438,335878,335875,335876,88285194,88285242,88285259,88285195,274435,274435,335874,335875,335876,106180612,106180627,106180628,45453877259,45453877267,45453877259,45453877303,45453877259,274436,274434,335875,335876,106180611,105193481,45470785561,45470785547,106180628,106180633,105193505,45470785538,274534,274433,106180610,413718,274437,274433,692236,204804,204801,204802,270339,270337,270338,692243,270362,270337,274433,88285186,88285186,274436,274434,335875,335876,106180611,88285189,106180612,106180619,692240,88285192,88285204,274437,274433,106180610,105193479,413710,274437,274433,204825,204801,204801,88285186,88285185,413697,274437,274433,344076,409601,204805,204801,204801,87302150,344069,413697,274433,339969,405505,131073,135169,159449089,196613,274438,2080495648309250,339971,344066,40872509441,177344525,106180627,344078,10472542765070,10472542765070,177344521,344069,177344540,344067,344066,159449102,177344513,413697,274437,274433,413709,159449104,105197590,45435981840,413700,763789243566850050,159449104,177344513,159449089,344065,409601,274437,274433,339973] = 387926546448384 := by decide +kernel
theorem c17 : K 387926546448384 [542651468] [204801,31726895106,270340,31726895105,335877,40854683649,40854683654,344068,344065,40854683681,31726895105,344085,8131498344451,40854683672,31726895105,344068,270339,11645318463489,335876,11645318463489,335875,11645318463518,344080,11645318463584,344069,344094,344093,2981210939850754,11645318463502,344068,270341,274433,344075,344065,344111,344067,270339,274433,344094,344111,344065,344094,344066,344067,270340,274433,344122,344110,344065,344122,344066,344067] = 387926613557248 := by decide +kernel
theorem c18 : K 387926613557248 [1085302938] [274437,106110977,106110990,106110998,106110999,106110998,106111001,106111008,106110986,274454,10472524939265,10472524939377,10472524939276,10472524939284,10472524939274,274447,274435,274433,50074219994269093134337,40905015422,274950,274434,274546,274434,274619,274434] = 387926647111680 := by decide +kernel
theorem c19 : K 387926647111680 [1085302939,271325735] [274437,274433,274558,274433,274435,274582,274433,274434,274554,274433,274433,344065,274438,344074,344165,344165,344086,274447,274436,339973,344141,10463448465425,344196,344089,274450,274435,339973,40905015342,344138,344099,274460,274434,344069,274446,274433,339973] = 387926814883840 := by decide +kernel
theorem c20 : K 387926814883840 [33915717] [159449089,204804,204802,204801,2984656040493057,270341,274433,27182505987,27182505985,344068,344065,159449129,344069,344066,159449089,270339,274433,27182505987,27182505985,344068,344065,344095,344066,344067,159449089,106110979,106110977,274434,106110977,159449112,106110991,159449108,106110980,159449110,106111018,106110988,159449108,159449117,106110980,159449096,274452,274434,159449118,159449191,274434,274434,159449326,274437,274433,159449115,159449177,159449118,274434,274433,274435,40872509513,40872509457,159449146,274436,274433,274433,344065,274438,401421,401409,159449117,401413,401409,159449119,344077,401411,401409,401428,401409,40890335260,401413,401409,159449159,344069,159449110,344069,159449107,274434,274436,339973,401412,401409,401430,401409,344107,40872509441,401413,401409,40872509468,40872509453,344080,344099,159449113,274436,274434,344069,274452,274433,339973] = 387927888625664 := by decide +kernel
theorem c21 : K 387927888625664 [16957859] [204806,204801,106110978,274437,274433,159449116,274434,274433,274435,40872509499,159449089,344065,274438,344074,401410,401411,159449106,344069,274443,274436,339973,401410,401411,344089,40872509441,40872509462,344069,159449098,274437,274433,339973,204804,204801,106110978,274437,274433,274531,274433,274435,274497,274433,274434,344106,274438,401420,401411,344086,401410,401411,344089,401411,344099,274443,274436,339973,401411,344084,401411,344099,274444,274435,339973,401411,344099,274452,274433,339973,159449089] = 387930036109312 := by decide +kernel
theorem c22 : K 387930036109312 [4239465,2119733,1059867,264967,264968,529938,8479024,16958050] [413697,204806,204801,270341,270337,159449108,270351,270337,274435,40872509479,159449102,270340,270337,274433,88285186,274438,335878,159449089,335876,88285194,10467961536560,159449126,88285189,88285198,274435,274435,335874,335875,335876,106180612,105193481,106180635,106180628,106180643,105193496,10472542765082,10472542765083,10472542765071,10472542765071,10472542765057,10472542765070,10472542765075,105193481,159449203,274437,274433,106180610,159449109,413697,274437,274433,204818,204801,204803,270338,270337,270339,270393,270337,274434,40854683649,270359,270337,274433,88285186,88285187,274435,274435,335874,335875,335876,106180612,88285189,106180612,106180632,88285201,6963286384645,10472004845582,6963286384657,88285228,88285198,274436,274434,335875,335876,106180611,105193478,105193475,10467961536513,10467961536524,106180612,10467961536541,10467961536532,274437,274433,106180610,105193480,413716,274437,274433,159449109,204805,204801,204801,88285186,88285185,413697,274437,274433,344079,409601,204805,204801,204801,87302150,344069,413697,274433,339969,405505,692225,135168,123797504] = 388340205486080 := by decide +kernel
theorem c23 : K 388340205486080 [33916102] [200709,204801,266245,344075,344065,266252,344080,177414156,266244,344090,344083,344065,274450,27181387778,11640772956173,123797565,274453,175777274884756013058,123797616,274459,50074219994269093134338,123797688,274468,274434,274478,274434,31745703939,274481,274434,31745703938,123797546,274436,274433,344065,274438,344074,123797528,123797524,344069,123797513,123797516,123797532,344069,123797511,274434,274436,339973,123797517,123797523,344069,123797525,123797513,123797540,344069,123797511,274435,274435,339973,123797525,123797518,123797544,344069,123797514,274436,274434,344069,123797505,692225] = 388341279227904 := by decide +kernel
theorem c24 : K 388341279227904 [33916103] [200709,204801,204801,266244,692257,344069,692247,274438,27181387778,27181387777,692251,27181387780,123797529,692238,274448,175777274884756013058,123797745,692267,274436,274434,11645337272358,692279,274435,274434,31745703938,692243,123797515,274436,274433,344065,274438,123797527,123797524,123797516,123797532,344069,177483777,177483795,123797507,177483801,123797514,344069,123797525,123797518,123797544,344069,123797514,692225,274435,274435,339973,692240,692246,123797511,344069,123797520,274436,274434,344069,123797505] = 388342352969728 := by decide +kernel
theorem c25 : K 388342352969728 [33916104,135664420,271328842] [204804,106041345,123797505,270340,274433,274433,88285214,88285185,106041347,8131499327490,106041348,8131499327491,106041361,123797505,88285188,88285185,106041350,123797505,274438,106041359,106041345,123797514,106041348,106041367,106041352,106041366,106041356,106041345,106041361,106041347,106041352,106041366,106041369,123797505,123797522,123797553,106041353,123797505,692225,274438,106041362,106041362,106041345,106041352,106041354,11645337272357,106041491,106041367,106041366,692231,274437,274433,106041360,692235,692248,106041348,31745703947,31745703950,31745703958,31745703945,692236,692247,692239,31745703946,692278,692234,106041358,692261,106041348,692235,106041364,123797520,274437,274433,692242,27182370818,692238,27182370820,123797520,106041345,123797505,204801,2682148340498434,270340,274434,270484,274434,274434,31745703987,31745703953,270438,274434,274433,10476869255189,31745703946,31745703962,31745703950,123797549,270340,274433,274433] = 388343829364736 := by decide +kernel
theorem c26 : K 388343829364736 [2170630744] [88285185,274438,335878,88285185,2682079352586255,2682079352586257,123797516,123797514,123797513,88285201,88285186,2682079352586242,2682079352586243,8131499327491,2682079352586244,8131499327491,2682079352586258,2680984119214083,2682079352586250,2682079352586262,88285203,88285185,2682079352586243,8131499327490,2682079352586245,8131499327491,2682079352586258,2682079352586250,123797505,88285188,88285185,88285206,2682079352586242,2682079352586242,123797507,2682079352586249,2682079352586242,123797507,123797513,2682079352586244,2682079352586242,123797520,88285189,2682079352586243,2682079352586242,123797507,2682079352586249,2682079352586242,2682079352586250,123797505,88285189,2682079352586244,2682079352586245,123797513,274437,274433,335876,123797548,123797523,45453877263,2981210940833829,45453877323,2981210940833825,45453877319,45453877249,2981210940833807,123797569,45453877252,45453877249,123797540,195602403087682306063,123797510,123797513,123797542,123797521,10476869255181,123797519,10476869255176,123797521,45453877253,45453877268,10476869255186,123797541,45453877253,45453877270,2981210940833826,123797521] = 388343846141952 := by decide +kernel
theorem c27 : K 388343846141952 [8682522980] [274436,335879,335921,335942,2981206410985482,335964,336011] = 388343850336256 := by decide +kernel
theorem c28 : K 388343850336256 [8682522981] [274436,274434,335876,335917,177545233,31745704011,335876,31745703945,31745703982,335885,177545254,336023,177545238,2682070544548115,2682070544547881] = 388343854530560 := by decide +kernel
theorem c29 : K 388343854530560 [4341261491] [274437,274433,335877,31745704027,335877,31745703945,177545242,31745704017,335892,177545251,2682070544548076,2682070544547881,2682070544548028,2682070544547922] = 388343862919168 := by decide +kernel
theorem c30 : K 388343862919168 [1085315373,542657687,67832211,135664424,271328850] [123797505,274437,274433,335878,123797550,123797524,123797516,123797532,123797522,123797527,123797535,123797513,123797540,123797518,123797516,123797535,123797513,123797541,123797518,123797544,123797580,274438,123797523,123797505,123797515,123797526,123797505,123797515,123797516,123797547,274434,274436,10476869255179,123797514,10476869255191,123797506,123797505,123797522,123797513,10476869255192,123797531,274435,274435,10476869255191,123797506,123797522,123797518,10476869255194,123797550,274436,274434,31745703993,123797515,692225,204801,204802,270340,270338,270373,270338,177414159,177414157,270348,270338,270418,274433,31727878145,270348,274433,11645319446529,270349,274433,274434,270380,274433,274433] = 388344903106560 := by decide +kernel
theorem c31 : K 388344903106560 [1085315404] [88285185,274438,88285190,88285187,88285197,88285186,88285205,88285216,88285223,274442,45453877253,8131247669251,45453877260,45453877264,45453877250,45453877333,45453877269,45453877273,274443,335878,8131247669250,335886,2981210689175554,335889] = 388344936660992 := by decide +kernel
theorem c32 : K 388344936660992 [1085315405] [274438,335879,8131499327490,335886,8131499327489,335888,8131499327498,8131499327546,8131499327497,8131499327500,8131499327533,8131499327500,274440,274435,335875,335888,2981210940833793,335890,2981210940833915,2981210940833824,2981210940833847,2981210940833804,274441,274434,335876,335914,275049,274433] = 388344970215424 := by decide +kernel
theorem c33 : K 388344970215424 [542657703,67832213] [274438,274529,274436,274544,274435,274594,274434,274451,274433,692236] = 388345574195200 := by decide +kernel
theorem c34 : K 388345574195200 [33916107,8479027,4239514] [204804,204802,204801,270339,270338,8126952701954,692243,31727878152,270339,274433,31727878145,270359,274433,274433,88285187,88285185,274437,2081668443734018,88285187,88285186,45453877303,692283,88285189,692253,88285195,8131499327505,274436,274434,335876,335873,335887,8131499327505,8131499327500,2981210940833834,692353,8131499327493,692240,692246,692246,8131499327496,8131499327509,274451,274433,692302,692258,692238,692260,274451,177483846,177483781,692392,274435,274435,692244,692242,692235,692259,692254,692234,274449,274434,692239,274446,274433,123797525,204805,204801,204801,270340,270337,88285186,88285185,274437,692247,88285189,274451,123797569,123797528,692225,274435,274435,692252,123797507,692251,123797514,274436,274434,123797516,344064] = 388359532838912 := by decide +kernel
theorem c35 : K 388359532838912 [16958060] [204804,204801,344080,123797526,123797505,123797515,123797528,344069,123797514,123797505,123797515,123797516,123797542,344069,123797528,123797521,87302165,123797526,123797505,123797515,123797528,177414145,344069,123797517,177414152,177414160,123797507,177414176,177414149,123797514,344069,177414153,123797521,177414164,87302165,123797514,123797505,123797515,123797516,123797542,45452894212,123797517,45452894216,45452894224,123797507,123797562,344069,123797523,123797506,123797522,123797518,123797583,344069,31763529775,123797515,123797526,123797514,123797505,123797528,87302161,45452894234,45452894217,344085,344212,344078,123797542,692225,204803,204801,204803,87302150,344069,692250,692240,692242,692235,123797511,344069,692248,692249,31763529731,123797518,692250,123797507,40921071618,692230,692244,123797507,87302154,87302148,692248,692249,8131247669251,344082,692234,344078,692279,692229,123797514] = 388361680322560 := by decide +kernel
theorem c36 : K 388361680322560 [16958061,8479031,1059879,529940,8479056,16958114,67832460] [204804,204801,204802,87302150,344069,692246,87302151,87302148,31727878151,123797527,274433,339969,204806,204801,270342,692249,135178,40925986816,200708,204801,266245,6958721798147,40925986817,344068,344065,266256,6958721798147,175777556364027559937,344068,344065,40925986829,27164610563,40925986817,274434,11640772956162,11640772956269,40925986930,40925986846,274436,274434,274486,274434,10477106167811,10477106167867,274435,274434,10477106167811,10477106167836,10477106167809,40925986817,274436,274433,344065,274438,344074,10477123993637,10477123993613,10477123993607,40925986854,344069,40925986826,274434,274436,339973,344188,10477106167809,10477106167838,344069,344078,40925986817,274436,274434,344069,40925986817] = 388478181310464 := by decide +kernel
theorem c37 : K 388478181310464 [67832461,33916231,33916232,67832466,271329868,2170638952] [200708,204801,204802,266243,6958721798147,175777556364027559937,344068,344065,266244,6958721798147,10477088342017,344068,344065,27164610573,686631074965553153,274434,11640772956162,11640772956209,11640772956185,195530365357817659486,11576348442659,195530365357817659405,274478,274434,274531,274434,274530,274434,274561,274433,274434,274433,274435,274433,274436,274433,344065,274438,344177,344188,344181,344078,274434,274436,339973,344131,344182,344078,274435,274435,339973,344155,344084,274436,274434,344069,274437,274433,40925986817,106041344,40925986816,204801,45471633409,40925986817,270340,274433,274433,88285204,88285185,45471633409] = 388481553530880 := by decide +kernel
theorem c38 : K 388481553530880 [4341277906] [274437,335878,335873,397315,11640806445059,335921,335873,397315,11640773939254,335886,335873,397315,335950,335873,10477106167816,10477106167818,10477106167869,335888,335873,336055,335873,336052,335873,397393,11640806445059,397334,11640806445059,397335,11640806445059,195602421852595683372,397321,11640806445059,397333,11640806445067,397344,397332,11640806445063,11576349425669,397332,11640806445059,397315,11640806445067,397316,11640806445063,45471633658] = 388481561919488 := by decide +kernel
theorem c39 : K 388481561919488 [4341277907,1085319477,542659739,135664935,135664936,271329874] [274437,274433,335877,45471633441,10477106167811,335876,335873,10477106167899,10477106167824,335878,335873,45471633465,45471633443,45471633449,45471633415,45471633435,45471633419,45471633424,40925986820,274437,274433,335878,335873,11640773939215,11640773939247,11640773939214,40925986838,45471633409,40925986817,204801,204802,270340,270338,270382,270338,270416,270338,270421,274433,10477088342017,270351,274433,274435,270396,274433,274434,270373,274433,274433] = 388482342060032 := by decide +kernel
theorem c40 : K 388482342060032 [1085319500] [88285185,274438,88285190,88285187,88285204,88285186,88285202,397315,397323,88285217,397316,88285214,274445,335878,2682143526420483,335892,335904,397363,397323,397348,397322,397322,397359,11636192972803,397315,11636192972811,397316,274557,335878,2682143526420483,2682143526420491,335875,335914,2682139248230404,397345,397327,397345,397326,397334,397365,397322,397330] = 388482375614464 := by decide +kernel
theorem c41 : K 388482375614464 [4341278004] [274436,335879,2682143778078722,335893,2682143778078722,2682143778078731,335877,2682143778078730,2682143778078757,2682143778078733,2682143778078727,2682143778078763,2682143778078728,2682143778078733,2682143778078727,2682143778078729,2682143778078756,2682143778078735,274443,274435,335875,335903,335914] = 388482384003072 := by decide +kernel
theorem c42 : K 388482384003072 [4341278005,2170639003,542659751] [274436,274434,335876,335906,275061,274433,274666,397325,397348,397350,274473,274436,397320,397361,397381,274498,274435,397321,397355,274499,274434,274457,274433] = 388482476277760 := by decide +kernel
theorem c43 : K 388482476277760 [271329876,1085319508] [204801,204802,204802,270338,270338,2682139231453187,270389,270338,2682139231453187,10477088342084,270338,274433,274435,10477105119248,270352,274433,10477088342017,270359,274433,274433,88285185,88285186,274436,686628811804049411,88285186,88285187,88285197,88285186,397338,177606659,397315,397322,177606667,88285209,397316,88285213,397316,177606666,88285219,274446,686628811804049411,335875,10477121896451,335899,2682143526420483,2682143526420494,397324,177606659,397315,177606667,397316,177606663,397350,177606667,397315,397325,177606666,397351,177606663,397315,177606666,397316] = 388482644049920 := by decide +kernel
theorem c44 : K 388482644049920 [1085319509] [2682143778078723,274435,274435,335875,335874,335886,335874,335900,275029,274434,335876,335874,2682143778078734,335877,2682143778078737,2682143778078733,2682143778078727,2682143778078904,2682143778078783,2682143778078728,2682143778078793,2682143778078747,2682143778078728,2682143778078735,2682143778078778,2682143778078741,274451,274433] = 388482677604352 := by decide +kernel
theorem c45 : K 388482677604352 [542659755,135664939,271329880] [274438,397324,177606659,397332,177606671,397336,177606671,397347,177606664,274482,274436,397320,397343,177606678,397347,177606666,274482,274435,397321,177606668,397347,177606666,274510,274434,274462,274433,204821,204802,204801,270339,270338,2682139231453187,2682139231453217,10477088342019,270338,274433,10477088342017,10477088342036,270340,274433,274433] = 388483147366400 := by decide +kernel
theorem c46 : K 388483147366400 [542659762] [88285186,88285185,274437,686628811804049411,88285186,88285187,2682143526420494,686628811804049409,397324,397322,397330,88285211,397315,177606666,397316,88285219,88285204,2682143778078733,274435,274435,335875,335873,686628811804049423,335877,2682143778078737,2682143778078733,2682143778078727,2682143778078904,2682143778078783,2682143778078728,2682143778078793,2682143778078747,2682143778078728,2682143778078735,2682143778078778,2682143778078741,2682143778078735,274437,274433] = 388483214475264 := by decide +kernel
theorem c47 : K 388483214475264 [542659763,135664941,67832471,8479059,4239530] [274438,397324,397348,45436243992,397352,397355,274497,274436,397320,177606678,397346,177606668,397347,177606666,274509,274435,397321,397332,274494,274434,274464,274433,40925986838,204805,204801,204801,270340,270337,88285186,88285185,274437,40925986838,88285189,40925986836,274438,40925986894,40925986836,274434,274436,10477106167882,10477106167821,10477106167815,40925986871,274436,274434,40925986831,344064] = 388496971792384 := by decide +kernel
theorem c48 : K 388496971792384 [67832496] [204802,204801,344080,397315,10477154402310,397338,10477123993605,10477123993601,11658807607297,10477123993606,10477123993613,10477123993607,397317,10477154402342,10477154402312,40925986831,344069,397317,40925986851,397324,40925986821,40925986817,11658807607297,87302172,397315,10477154402310,397338,2682143526420485,2682143526420481,11658807607297,2682143526420486,2682143526420493,2682143526420487,397317,10477154402342,10477154402312,344083,397315,10477154402309,397335,10477154402310,45418418182,397364,45418418191,10477154402329,10477154402309,10477154402311,344084,397316,397376,45418418200,10477154402347,10477154402316,10477154402320,344093,397317,344127,10477154402314,397329,10477154402310,10477154402316,45418418177,40925986851,87302155,397317,344103,397315,11635941314575,397331,11635941314575,397342,344127,397316,397350,344127,344084,397334,40925986852] = 388497508663296 := by decide +kernel
theorem c49 : K 388497508663296 [67832497,33916249,16958125,8479063,1059883,264971,529944] [204802,204801,204804,87302150,344069,397316,10477154402309,397343,10477154402336,10477154402309,344076,397316,177606666,2682143526420505,2682143526420488,397320,177606678,10477154402342,195530363021422559233,10477154402308,10477154402314,195530363021422559233,344088,397317,177606666,344111,10477154402314,397326,10477154402311,177606662,87302184,87302148,397316,177606666,2682143778078745,2682143778078728,397320,177606678,10477154402342,763790471742947329,10477154402308,10477154402314,763790471742947329,10477088342036,344069,397317,177606666,2682143778078747,2682143778078733,2682143778078727,10477088342027,397324,10477088342027,763790471742947329,177606657,10477088342038,10477088342029,10477088342023,87302152,87302147,397317,177606666,2682143526420526,397317,177606666,2682143526420507,2682143526420493,2682143526420487,344079,344089,397339,177606675,87302168,87302146,10477154402314,2682143526420486,2682143526420506,2682143526420493,2682143526420487,2682143526420491,344069,344103,10477154402320,10477154402312,10477154402316,176619521,40925986827,204804,204801,204802,87302150,344069,397333,87302163,87302148,10477088342026,40925986855,274433,339969,204806,204801,270342,397324,40925986832,40925986817,177606657,692248] = 388746079895552 := by decide +kernel
theorem c50 : K 388746079895552 [4239560,16958244] [135169,135169,200710,200705,27164610562,274437,274433,274434,274433,274435,274433,344065,274438,344074,344096,344094,274434,274436,339973,344099,344106,274435,274435,339973,344099,274437,274433,200708,200705,27164610562,274437,274433,177344513,274435,274433,344065,274438,344106,45435981825,45435981832,344084,344106,177344513,274435,274435,339973,177344526,344090,274437,274433,200709,200705,27164610562,274437,274433,274434,274433,274435,274433,344065,274438,344118,344123,344099,274434,274436,339973,344118,344112,274435,274435,339973,344092,274437,274433,106041344] = 388756817313792 := by decide +kernel
theorem c51 : K 388756817313792 [33916490] [204804,106041345,270341,274433,270362,274433,274435,270359,274433,274434,88285200,274438,335879,335876,274538,274435,335875,335876,27182370820,27182370837,274546,274434,335876,27182370819,27182370841,27182370837,106041387,274437,274433,204814,45471633409,270341,274433,45471633440,270339,274433,274434,88285205,274438,335878,335875,335876,11640773939258,274545,274435,335875,335876,11640773939225,11640773939216,274529,274434,335876,11640773939203,11640773939246,11640773939214,45471633463,274437,274433] = 388757891055616 := by decide +kernel
theorem c52 : K 388757891055616 [33916491] [204804,204802,270341,274433,270376,274433,274435,270368,274433,274434,88285200,274438,335878,335875,335876,274663,274435,335875,335876,274720,274434,335876,274731,397323,397319,397320,274454,274436,397319,397320,274460,274435,397320,274464,274433] = 388758964797440 := by decide +kernel
theorem c53 : K 388758964797440 [67832984] [204803,204801,270341,270337,270338,270337,270339,270337,270340,270337,88285186,274438,88285194,88285208,88285209,274435,274572,274622,274502,274508,274436,274523,274435,274519,274434,274448,274433] = 388759501668352 := by decide +kernel
theorem c54 : K 388759501668352 [67832985,33916493] [204803,204801,204803,270338,270337,270339,270337,270340,270337,88285186,88285187,274435,88285222,88285204,88285219,274436,274670,274509,274542,274436,274519,274435,274552,274434,274448,274433,204804,204801,204802,270339,270337,270340,270337,88285186,88285186,274436,88285253,88285246,88285208,274437,274530,274594,274436,274595,274435,274530,274434,274451,274433] = 388761112281088 := by decide +kernel
theorem c55 : K 388761112281088 [16958247,4239562,67833008] [204805,204801,204801,88285186,88285185,274438,274489,274436,274480,274435,274476,274433,344064,204802,204801,344080,397314,397319,397328,344083,397315,397329,344095,344078,397329,87302159,397314,397319,397328,344083,397314,397319,45418418181,397325,344085,397315,397341,344112,344078,397329,87302159,397315,397329,344095,397314,11635941314565,397324,397341,344112,397315,397333,344115,344084,397333,87302165,344078,397314,397315,344078,397315,344084,397329,87302155,344075,344137,344137,344075] = 388772386570240 := by decide +kernel
theorem c56 : K 388772386570240 [67833009,33916505,16958253,8479127,1059891,264973,4239584] [204802,204801,204804,87302150,344069,397315,397326,344082,397315,177606667,397326,344111,344078,397329,87302155,87302148,397315,177606667,397326,344111,397315,177606667,397322,344138,344089,397338,177606661,87302161,87302147,344078,397315,344089,397329,87302153,87302146,344075,344170,344075,204825,204801,204803,87302150,344069,397315,397326,344113,344091,397339,87302168,87302148,344091,397332,87302152,87302147,344085,344078,204842,204801,204802,87302151,344069,204820,204801,204801,87302150,274445,339969,204806,204801,270342,397323,692229,135169,135169,135169,200709,200705,27164610562,274437,274433,692225,274435,274433,344065,274438,344150,177483777,177483790,344090,344092,692225,274435,274435,339973,344079,274437,274433] = 388960828260352 := by decide +kernel
theorem c57 : K 388960828260352 [8479170] [106041345,106041345,204804,106041345,270341,274433,692270,270339,274433,274434,88285200,274438,335878,335875,335876,27182370844,27182370837,11640773939259,11640773939214,692356,274436,274434,335876,27182370819,692243,692250,106041353,274437,274433] = 388965123227648 := by decide +kernel
theorem c58 : K 388965123227648 [16958342] [204805,204801,270341,270337,270338,270337,270339,270337,270340,270337,88285186,274438,88285229,88285231,88285212,274435,45453877327,45453877283,45453877262,45453877270,274436,274677,274530,274594,274436,274595,274435,274530,274434,274451,274433,692225,204804,204801,204802,270339,270337,270340,270337,88285186,88285186,274436,45453877283,692247,88285189,88285198,274437,692261,692238,274446,177483855,177483786,692332,274435,274435,692240,692244,274457,274434,274452,274433] = 388967270711296 := by decide +kernel
theorem c59 : K 388967270711296 [16958343,2119793,1059897,529949,264975,33122,529968] [204805,204801,204801,88285186,88285185,274438,177483809,692273,274435,274435,692238,274456,274433,344065,204806,204801,397330,397313,397322,397313,397320,344095,397314,397313,397324,397313,397325,344112,397315,397313,397320,344115,344084,397333,397313,87302159,397314,397313,397324,397313,397325,177414188,344069,397315,397313,397322,177414169,177414154,344082,177414154,344078,397338,397313,87302164,397315,397313,397320,45452894258,397315,397313,397322,344138,397315,397313,397316,344113,344091,397339,397313,87302159,45452894226,344089,397315,344091,397332,87302155,45452894220,344084,344148,344078,692263,204803,204801,204803,87302150,344069,397316,692237,344074,692235,344073,397335,397313,87302155,87302148,692235,344073,397333,87302152,87302147,344081,344079,692247,204815,204801,204802,87302151,344069,692240,204809,204801,204801,87302150,274449,339969,204806,204801,270342,397323,397313,413700] = 390395347337216 := by decide +kernel
theorem c60 : K 390395347337216 [2119876,8479508] [135169,135169,200710,200705,266245,266242,266243,266244,22601207810,274438,274474,106180612,274475,106180611,274473,106180610,413707,274437,200707,200705,204803,177344513,266243,266244,22601207810,274438,177344564,274436,106180611,177344537,274456,106180610,413707,274437,200708,200705,204802,266243,266244,22601207810,274438,159842336,274476,106180612,159842317,159842326,45132218369,274455,106180611,45132218388,274457,106180610,413710,274437,200709,200705,204801,266244,22601207810,274438,274478,106180612,274472,106180611,274469,106180610,413697,274437,88215552] = 390416822173696 := by decide +kernel
theorem c61 : K 390416822173696 [67836072] [204802,88215553,88215568,106110991,106111001,88215564,106110980,106110997,88215574,106110980,88215563,106110977,88215632,88215632,763789174612885550,2962312563982337,88215636,88215571,762892037852041260,88215651,11640252928003,159842312,11640252928001,159842338,11635974737921,159842316,194147440185516163073,159842376,88215562,159842327,2962312563982337,88215638,88215581,159842327,88215643,11640252928002,11635974737933,88215593,88215625,88215563,88215608,88215581,88215583] = 390417359044608 := by decide +kernel
theorem c62 : K 390417359044608 [67836073] [204802,45453807617,106110980,45453807617,26661359628,26661359619,45453807630,22383169551,10472525332509,11571767476225,22383169561,11640252928056,195530065118129225736,45453807617,45453807627,11635974737938,11635974737921,195530065118129225739,195602121612638748673,11635974737954,45453807660,10472525332496,195602121612638748673,45453807617,45453807636,10472525332568,45453807627,45453807625,45453807645,10472525332497,195602121612638748673,45453807617,10472525332491,45453807617,26661359639,26661359618,22383169542,22383169537,11640252928043,45453807618,11635974737926,11635974737921,45453807657,45453807639,45453807626,45453807668,45453807627,26661359652,45453807649,45453807641,763789174612885519,45453807617,45453807635] = 390417895915520 := by decide +kernel
theorem c63 : K 390417895915520 [33918037,16959019,4239755] [204803,204802,204802,331785,331778,331779,331780,11567455731733,159842318,45470781441,11567455731727,331801,331778,331779,331780,106111029,26661359627,106110980,106110997,11567455731732,11640252928004,106110980,106111008,159842331,11567455731713,26644647945,11640236216340,106111008,106110987,11567455731734,1783700826427402,762892037852041234,106111008,106110991,11567455731748,159842318,11567455731713,11567455731727,106110992,26661359628,26661359619,22383169546,11640252928018,11640252928003,11635974737935,26644647968,11640236216327,1782605576278032,762890942601891841,1783700826427450,1783700826427394,762892037852041219,762892037852041218,26661359745,11640252928030,159842319,11640252928001,159842354,11640236216321,11567455731727,204888,204802,204801,331786,331778,331779,106111000,26661359627,11640252928009,26644647949,11640236216321,106110980,106111011,26661359628,11640252928008,26644647948,11640236216321,413751,204805,204801,204801] = 390429707075584 := by decide +kernel
theorem c64 : K 390429707075584 [1059939,264985] [274433,204807,331790,413715,413721,331780,413704,413727,413717,331784,413715,413712,331781,413720,274438,331778,26930712579,45418352641,413700,413728,331780,26930712579,26930712579,11640521297934,413710,40872902668,2962312563982337,413719,331784,26930712579,26930712578,413701,413722,331781,26930712579,413721,274438,331779,26930712578,413700,413717,331785,26930712578,26930712579,413705,331781,26930712578,413723,274438,331780,26930712577,331781,26930712577,413702,274438,331781,26930712582,413703,204802,204805,270342,331778,413713,413717,331780,11640522280966,50055696672513339097096,11640522280961,11640522280971,413700,50055696672513339097099,50074143136215844978689,413719,331784,11640522280965,11640522280962,413700,413722,331781,11640522280967,413717,274438,331779,11640522280962,413700,413728,331790,11640522280962,11640522280963,413710,331781,11640522280962,40855076879,11640522280961,413711,274438,331780,11640522280961,331781,11640522280961,413702,274438,331781,11640522280966,413703,204803,204804,270342,331779,159842329,2962381518340097,413717,177541121,177541140,413703,413707,331785,413746,177541121,177541130,413713,413711,331781,159842337,177541121,2962381518340111,413712,274438,331780,413715,177541121,413709,331785,413741,274438,331781,105189386,45470781441,106180612,2962381518340107,106180623,413716,204804,204803,270342,331781,413713,274438,331781,105189386,45470781441,106180612,106180626,413703,204805,204802,270342,274471,106110977,413697,692225] = 390601505767424 := by decide +kernel
theorem c65 : K 390601505767424 [132493,66247,8281,4141,2071,259,130,1048,33568,67138] [135173,135169,135170,200708,200705,200706,266243,266244,22601207810,22601207810,274436,106180611,274468,106180610,413711,274437,200709,200705,204801,266244,22601207810,22601207810,274436,106180611,274466,106180610,413697,274437,88215554,88215554,204803,88215553,106110979,1783705087774726,88215557,106110980,88215574,106110980,88215569,106110977,1783705087774727,88215557,26661359619,22383169546,88215573,88215567,1782601264533516,1783705087774739,88215557,88215578,204836,204802,204801,1783705087774727,331779,105189384,106110986,1783705087774727,26661359620,26914131985,106110985,1783705087774728,26661359620,26914131983,413721,204805,204801,204801,1783705087774728,274467,26930712580,204803,204804,270342,331779,331778,413700,331785,331778,26930712579,413705,331781,331778,413718,274438,331780,26930712577,331781,26930712577,413706,274438,331781,26930712582,413714,204804,204803,270342,331781,331778,413705,274438,331781,105189384,105189378,106180612,413707,204805,204802,270342,105189384,274462,106110977,413697,135174,135169,135169,200709,200705,200705,22601207810,22601207809,413697,274437,88215554,88215553,204804,88215553,106110978,1783705087774727,413709,204805,204801,204801,1783705087774727,274443,26930712579,204804,204803,274438,331781,26930712582,413703,204805,204802,270342,105189383,274443,106110977,413697,344065,409601,135174,135169,135169,200709,200705,200705,70389779,413697,204806,204801,266245,88285186,70389766,413709,344065,409601,274433,339969,405505,204801,270337,335873,622593,688129,483328,65536,65536] = 881258569662464 := by decide +kernel
theorem c66 : K 881258569662464 [268556] [131077,131073,196614,6954140499970,344065,274438,344074,622603,274434,274436,339973,344079,159657985,622593,196612,6954140499970,344065,274438,344089,344079,274442,274436,339973,344079,274448,274435,339973,622601,27146715138,204805,204802,270341,274433,270338,274433,622593,88285187,274438,31763669002,622603,274435,622657,274438,622609,274445,274436,159658010,622604,274437,274433,204803,204802,123936771,270338,274433,270339,274433,88285187,31763668995,274435,31763669019,31763669007,274449,10477124132898,10477124132889,10477124132877,274438,274489,274436,274480,274435,274476,274433,622593,483329,204805,204801,88285186,274438,622613,274434,274436,622613,344065,204806,204801,344080,8067073835024,159727623,483341,622593,344069,483335,8067073835019,87302156,40889491480,483341,344069,483363,483347,344069,483343,483342,483349,344069,483335,622610,87302155,344075,159727632,622599,344069,483342,204802,204801,204804,87302150,344069,2981146515341336,483331,45216038914,483341,344069,2981146515341316,40889491457,2981146515341327,483338,344069,483335,2981146515341323,87302152,87302148,40890474513,483331,45484474369,40890474504,483358,159588353,344069,483338,159588377,87302156,87302147,40889491466,344078,483344,622593,204804,204801,204802,87302151,483341,274433,339969,204806,204801,270342] = 881396008615936 := by decide +kernel
theorem c67 : K 881396008615936 [268557,134279,67140,537128] [131077,131073,135170,177274881,196613,6954140499970,344065,274438,159518742,344069,45435912193,159518734,177274881,159518721,27146715138,204805,204802,270341,274433,270338,274433,270339,274433,88285187,274438,31763669017,31763669007,274443,2981210940833823,2981210940833804,274449,274530,274489,274436,274480,274435,274476,274433,177274881,204804,204802,123936770,270339,274433,88285187,31763668994,274436,177274917,31763668997,274446,45435912225,177274929,274435,274435,177274894,274456,274433,483329,204805,204801,88285186,274438,177274913,274435,274435,344078,204806,204801,8067073835012,87302155,11654512640008,483351,195529767094660169730,483341,45418086401,344069,50055768730107393605634,8067073835013,483338,344069,483335,8067073835019,87302156,483343,45484474369,483337,483349,11635940982788,2682079352586245,11635940982785,483331,2682079352586241,2682079352586256,483340,344069,50055768730107393605634,2682079352586246,2682079352586249,483329,344069,483338,2682079352586251,87302159,11635940982793,344075,50055768730107393605634,344078,483344,177274881,204803,204801,204803,763790416378200066,87302151,87302148,344079,177274896,483333,204804,204801,204802,87302151,483341,274433,339969,204806,204801,270342,622610,105971712] = 882426800766976 := by decide +kernel
theorem c68 : K 882426800766976 [2148516,8594068] [135169,105971713,200710,204801,123867137,266244,22601207811,274438,622613,105971713,274447,31745773571,10477106237477,105971713,622604,123867137,274437,27182301186,105971713,123867137,200707,204801,2981219798220801,266244,22601207811,274438,105971776,274447,105971783,274448,105971804,274452,274478,27182301188,274472,27182301187,274469,27182301186,105971713,274437,622593,200709,204801,204801,22601207811,274438,622613,274435,27182301188,622613,105971713,274437,88215553,204804,88215553,105971713,622614,88215563,105971722,40890404865,622599,88215557,105971713,204802,2980042708746242,31763664900,763191178246094849,331786,331802,331808,10477088608260,331802,195602421779363135510,105971742,105971742,105971743,105971749,105971727,763790278436061186,105971743,622593] = 882448275603456 := by decide +kernel
theorem c69 : K 882448275603456 [8594069,4297035] [204805,31763599361,31763599376,27164475407,27164475408,622599,31763599365,31763599372,27164475398,31763599426,31763599433,31763599375,31763599374,31763599395,31763599372,622615,622613,622635,622607,31763599374,204802,204802,763192277757722625,331787,331779,331780,27164475418,27164475431,763789170368118798,27164475400,27164475430,11644781592586,2962308319215618,27164475400,11644781592609,12814277952635031717675010,27164475400,11644781592580,11644781592579,11644781592578,27164475400,763790278436061186,27164475406,27164475430,11644781592601,11644781592578,11644781592579,27164475398,7929131696144,10472524939286,10472524939285,10472524939273,10472524939276,10472524939265,10472524939273,49721421212296464957487,2981008573202449,50016569118588163915781,764071753412771841,764071753412771842,12819000319117901362888739,12819000319117901362888706,2962308319215633,10472524939309,10472524939287,10472524939280,10472524939273,10472524939323,763790278436061322,49721421213408811090061,622634,204804,204802,204801,27164475394,622613,622611,105971725,204805,204801,204801,622618] = 882461160505344 := by decide +kernel
theorem c70 : K 882461160505344 [1074259] [274433,204807,331791,393221,393219,105971731,105971728,622593,331781,622603,331782,622602,622600,105971718,274438,331779,393220,393218,393219,105971743,105971738,331780,393220,393218,159657985,159657999,105971720,10472542765077,159657989,105971716,331781,105971731,331786,124063775,105971729,622593,274438,331782,622602,105971713,274438,331782,622601,7998119477259,622602,27182301188,105971719,204802,204805,270342,331779,393220,393218,393219,105971742,45215973389,105971720,331780,393220,393218,393219,124063768,2963627679547394,105971720,45484408847,2963627679547394,105971720,45215973393,105971726,331781,105971731,331791,124063780,105971734,274438,159588353,331781,159588364,105971716,159588364,331782,195300644264627798025,159588353,195300644264627798023,159588362,124063748,159588365,105971721,274438,331782,105971729,274438,331782,2981077560983586,27182301189,27182301202,105971719,622593,204804,204803,274438,331782,622612,105971719,204805,204802,270342,622608,274443,27164475393,105971713] = 882495520243712 := by decide +kernel
theorem c71 : K 882495520243712 [1074260] [135170,45471563777,123867139,45471563777,200708,204801,40926056449,266244,22601207811,22601207810,45471563777,274437,10477106237443,10477106237466,10477106237441,45471563777,40926056464,274437,11640773869570,45471563777,40926056449,200709,204801,204801,22601207811,8131499462659,274435,11640773869581,274448,11640773869571,45471563790,274437,88215555,88215554,45471563777,204803,40890404865,45471563777,533472270641004558,7929131696131,763789312554827790,763789312554827785,45471563786,40890404870,45471563789,40890404865,40890404865,40890404879,45471563777,31763599363,204802,31763599361,533472270641004559,763788083691126792,2681941410447366,195376942730798235649,12814278024410059823710222,11640756043795,31763599365,50055773516281509314562,11640756043780,31763599380,31763599372,11640756043782,11640756043777,533472270641004556,7929131696132,50016569118588163915791,11576384094210,2681941410447369,2978813828268041,2962459095924738,2681941410447364,11576384094209,2681941410447361,136573705123716661264,31763599391,195377206549198143489,5734386761736,2962459095924740,764071753412771841,11576384094210,50016569680434344230927,11576384094210,31763599376,50055773516281509314562,11576384094223,11576384094210,31763599383,31763599375,11576384094227,533472270641004561,2681941410447371,195377206549198143517,764071753412771848,763790278436061211,2963416387158026,50055773516281509314562,31763599406,204803,10477124063233,11640756043779,10477124063233,533472270641004557,7929131696131,2681941410447374,2681941410447369,2981008573202449,195377206549198143498,764071753412771854,764071753412771842,763790278436061203,763790278436061188,763790278436061185,2963416387158029,2963416387158018,50055773516281509314562,10477124063292,204804,204802,204801,11640756043778,533472270641004558,195377206549198143507,50055773516281509314587,45471563789,204805,204801,204801,45471563794] = 882529879982080 := by decide +kernel
theorem c72 : K 882529879982080 [1074261,537131,134283] [274433,204807,331790,331778,393218,393219,124063747,763790489728450568,2981215553519624,331799,331778,393218,393219,124063747,763790489728450568,11654512574474,2981215553519617,11654512574478,331792,331778,393218,159715330,124063747,2682152702836744,2981215553519617,124063747,763790489728450562,40926253062,2981215553519625,331785,124063747,2981215553519630,331786,331778,456909986070659083,159715331,124063747,124063745,40926253058,7998119477262,393218,393223,11640805326853,393224,274449,11640756043777,331780,331778,393218,393219,124063747,11640756043789,124063747,11576348639234,11640756043784,10477106434052,11640756043777,10477106434049,11640756043790,331781,124063747,11640756043786,331791,331778,195602385439661686789,456909986070659077,763154760731918337,124063756,124063745,11654512574473,11640756043782,274438,331780,331778,393218,159715330,124063747,123076615,45484408833,2682152702836738,2981215553519617,11576331862018,40926253068,2981215553519626,11576331862018,331781,124063747,2981215553519623,40926253067,331782,331778,456909986070659076,2981073215946753,195530327845623758850,159715330,124063747,124063745,40926253058,7998119477265,393218,7998119477249,195530328932233707531,393220,123076616,2981215553519617,11576331862018,274442,331782,124063747,7998119477267,393218,393219,274447,331782,331778,7998119477267,7998119477250,2682010398228484,274456,393227,45471563781,204803,204804,270342,331780,331778,393218,159715330,124063747,123076615,45471563777,11658807541762,45471563777,764071960393089026,40926253064,45471563780,331781,124063747,45471563789,764071960393089026,40926253058,331782,331778,194147722760020951053,50055696953996938969090,159715330,124063747,124063745,40926253058,45471563786,274438,331782,124063747,40926253064,45471563777,274438,331782,331778,159715336,763790347423842314,2963485374939138,763790347423842310,11640773869572,45471563787,204804,204803,274438,331782,11640773869593,45471563787,204805,204802,270342,274466,11640756043777,45471563777,622593] = 882907837104128 := by decide +kernel
theorem c73 : K 882907837104128 [33571,8393,4197,2099,525,263,33,17,9,5,3] [483329,135174,135169,135169,200709,200705,22601207810,274438,274434,622593,88215554,483329,204804,88215553,533472270641004557,195377206549198143491,622593,533472270641004565,195377206549198143491,50055773516281509314564,622605,204806,204801,8067073835010,622621,483340,204802,204801,2981146515341314,2981146515341351,763790278436061186,483340,622593,204804,204801,204802,622618,483329,274433,204807,331789,331777,331783,331777,622598,331780,331777,483329,7998119477255,483335,274438,331778,331777,331784,331777,331788,331777,483329,7998119477255,483337,622593,274438,331781,7998119477255,483335,274438,7998119477259,204803,204805,270342,331778,331777,331784,331777,331788,331777,483329,2981077560983559,483337,274438,159588353,331780,331777,483329,2981077560983559,159588363,483329,274438,331781,2981077560983559,483335,274438,2981077560983563,622594,204804,204803,274438,622608,274438,483342,204806,204801,270342,344065,135175,135169,31511871489,483329,70389762,31511871490,204805,204802,266244,266245,31511871490,87298059,195377224141384187913,2981142002401284,622599,31763668997,31763669004,31511871504,31511871490,483329,344065,31511871489,135171,135169,11645103439873,483329,70389762,11645103439874,204805,204802,266244,266245,11645103439874,87298057,87298050,40889487369,31763669007,31763669004,11645103439888,11645103439874,483329,344065,11645103439873,622593,135173,135169,135170,200708,200705,200706,200727,200705,204801,123867137,70389762,70389762,204805,204802,266245,88285187,70389766,31761567750,70389779,204806,204801,266245,88285186,31745773575,87298052,31745773586,344065,204806,204801,393233,483331,274433,339969,135174,135169,135169,69406727,274438,344065,204801,270337,335873,692225,622593,413697,479233,65543,65537,65537,131078,131073,131073,196613,5785909395458,22583312386,483329,204804,204802,106110978,413697,479233,274433,6894262550531,204804,204803,274438,413709,483329,413697,88145922,483329,135173,88145921,106041346,200708,204801,106041345,483346,70389763,483329,204806,6958704955394,88145921,70389766,27182370830,204805,204802,266246,22601072643,27182370822,27182370835,483340,88145921,204806,204801,7929131696145,413698,479233,274433,26930642947,135172,135169,26930642945,413697,483329,413697,204801,270337,135175,135169,200711,327693,327681,393220,344066,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (cv w c12 (cv w c13 (cv w c14 (cv w c15 (cv w c16 (cv w c17 (cv w c18 (cv w c19 (cv w c20 (cv w c21 (cv w c22 (cv w c23 (cv w c24 (cv w c25 (cv w c26 (cv w c27 (cv w c28 (cv w c29 (cv w c30 (cv w c31 (cv w c32 (cv w c33 (cv w c34 (cv w c35 (cv w c36 (cv w c37 (cv w c38 (cv w c39 (cv w c40 (cv w c41 (cv w c42 (cv w c43 (cv w c44 (cv w c45 (cv w c46 (cv w c47 (cv w c48 (cv w c49 (cv w c50 (cv w c51 (cv w c52 (cv w c53 (cv w c54 (cv w c55 (cv w c56 (cv w c57 (cv w c58 (cv w c59 (cv w c60 (cv w c61 (cv w c62 (cv w c63 (cv w c64 (cv w c65 (cv w c66 (cv w c67 (cv w c68 (cv w c69 (cv w c70 (cv w c71 (cv w c72 (ce w c73))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 11760 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((11760 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x8_4x3

namespace D3x8_6x1
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,3,6]
def bound : Nat := 1728
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [344091,274436,204815,270341,274433,274439,274446,274452,274433,483329,204803,204801,88285186,274436,344073,204804,204801,483349,344067,483333,8067073835015,87302152,344071,483335,204802,204801,204802,87302149,483332,274433,339969,204804,204801,270340,135177,105971713,200708,204801,123867137,266242,105971729,123867144,274435,27182301186,105971713,123867137,200707,204801,204801,274439,105971721,274435,204805,88215553,105971713,88215572,105971713,204803,31763599361,27164475409,31763599369,31763599368,27164475396,31763599390,204802,204802,204801,27164475394,105971727,204803,204801,204801,274443,204805,105971733,124063764,105971716,274436,105971721,274436,7998119477262,105971717,204802,204803,274436,105971718,204803,204802,270340,274439,27164475393,105971713,483329,135172,135169,135169,200707,200705,22601207810,274436,88215554,483329,204802,88215553,533472270641004553,204807,204801,8067073835010,483339,204802,204801,204802,483331,274433,204805,331785,331777,331781,331777,483329,7998119477253,483330,274436,483334,274436,204805,204803,483334,204804,204801,344068,135173,135169,31511871489,483329,70389762,31511871490,204803,204802,266242,266243,31511871490,87298055,31511871497,483329,344065,31511871489,135171,135169,135170,200706,200705,200706,200709,200705,204801,123867137,70389762,70389762,204803,204802,88285189,204809,204801,88285188,344070,204804,204801,483332,274433,339969,135172,135169,135169,69406725,344068,204801,270337,335873,413697,479233,65541,65537,65537,131076,131073,131073,22583312387,483329,413698,479233,274433,6894262550531,483330,413697,88145922,483329,135171,88145921,106041346,483330,70389763,483329,27182370819,483330,88145921,413700,479233,274433,26930642947,135170,135169,26930642945,413697,483329,413697,204801,270337,135173,135169,344069,409601,475137,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1728 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1728 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x8_6x1

namespace D3x7_4x2_5x1
def cls : Cls := mkCls 10 [3,3,3,3,3,3,3,4,4,5]
def bound : Nat := 6552
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [128,258,518,16608,66436,132874] [413718,344068,274440,339973,344065,344071,344071,344079,344065,552961,274435,274433,106180610,344068,413707,274436,274433,413706,552967,105197586,413705,552971,274434,274433,274434,105197573,552969,344065,409601,274436,274433,339972,204817,270341,335877,344071,344082,344067,270340,274433,141762561,335874,141762582,344067,344078,344066,141762561,270339,274433,274433,344071,344078,344067,274437,106110977,106110986,106111007,274445,36344897537,36344897546,36344897546,36344897586,274434,274434,274433,274492,274433,274505,274433,274434,274455,274433,274433,344084,274437,344108,344091,344099,274444,274435,344068,344086,274442,274434,339972,344081,274447,274433,339972,552961,204804,204801,204801,270339,270337,27182505986,344068,106110978,552961,274434,106110977,274458,274433,552984,552980,274434,274433,274434,552972,344065,274437,401417,401409,401415,401409,552961,552977,344068,401411,552975,344068,274445,274435,344068,344076,552967,274436,274433,339972,413697,204805,204801,270340,270337,552985,270338,270337,274434,552984,88285186,274437,335876,335874,552961,106180619,552970,88285196,36327071771,552971,88285188,274435,274434,335874,335875,106180611,105193479,106180617,105193490,36344967177,36344967176,553004,413697,274436,274433,204817,204801,204802,270338,270337,270338,270348,270337,274433,141762561,88285186,88285186,274435,274434,335875,106180611,88285188,36342865924,88285194,274436,274433,335875,106180610,36327071749,105193474,36327071754,413697,274436,274433,552971,344065,409601,204804,204801,204801,87302149,344068,413697,274433,339969,405505] = 483989127168 := by decide +kernel
theorem c1 : K 483989127168 [1063000] [135169,200710,266245,344071,266246,344077,344077,344065,266243,344071,274446,274494,274434,9304310747145,9304310747146,274554,274434,274433,274476,274433,274434,274433,274435,274433,344065,274437,344099,344084,344099,274434,274435,344068,344088,274435,274434,339972,344091,274436,274433,200709,204801,141692929,266243,141692945,344067,274437,27181387778,27181387785,36309176327,141693044,274434,274434,274433,141692972,141692948,274436,274433,274434,274433,141692929,344065,274437,141692950,344076,36327002139,141692939,344068,274434,274435,339972,344088,36309176321,344079,141692929,274436,274433,200708,204801,204801,266243,344071,274437,27181387778,27181387777,274475,274434,9304310747137,274524,274434,274433,274468,274433,274434,274433,274435,274433,344065,274437,344130,344088,344091,274434,274435,344068,344081,274435,274434,339972,344074,274436,274433] = 484022681600 := by decide +kernel
theorem c2 : K 484022681600 [4252004] [204804,106041345,270340,274433,270365,274433,274434,270349,274433,274433,88285211,106041352,88285194,88285196,88285185,106041354,88285188,274441,106041354,106041350,106041353,106041351,106041359,9304059088941,9304059088937,106041386,106041366,106041353,274452,274433,106041409,106041364,274448,27182370884,274550,274434,27182370833,274486,274433,27182370846,27182370844,27182370823,106041385,274436,274433] = 484031070208 := by decide +kernel
theorem c3 : K 484031070208 [4252005] [204804,36344827905,270340,274433,36344827929,270338,274433,274434,36344827928,88285187,36344827905,274436,274433,335875,335887,335921,335902,36344827921,36344827933,36344827912,274451,335877,335886,335894,9304311730201,9304311730189,9304311730183,274590,274434,335875,335885,9304311730194,9304311730239,9304311730184,274479,274433,335876,9304311730179,9304311730203,9304311730184,9304311730191,36344827934,274436,274433,204817,204802,204801,270338,270338,270337,270369,274433,270375,274433,274434,270348,274433,274433,88285196,88285185,274436,274433,88285188,88285204,88285185,88285222,88285196,274443,335877,335873,335883,335873,335876,335873,274627,274434,335876,335873,274520,274433,335876,274580,141955124,274460,274435,274460,274434,274465,274433] = 484039458816 := by decide +kernel
theorem c4 : K 484039458816 [2126003] [204805,204801,270340,270337,270338,270337,270339,270337,88285186,274437,88285205,88285199,274444,274496,274522,274489,274435,274474,274434,274472,274433,204803,204801,204802,270338,270337,270339,270337,88285186,88285186,274435,88285203,274441,274504,274488,274435,274455,274434,274463,274433,204804,204801,204801,270339,270337,88285186,88285185,274436,88285218,88285197,274437,274515,274435,274473,274434,274457,274433] = 484056236032 := by decide +kernel
theorem c5 : K 484056236032 [531501,265751] [344065,204805,204801,344108,344101,141955084,344092,87302175,344101,344085,344105,87302174,141955084,344092,141955077,141955083,344090,344096,141955099,87302159,344072,344095,344096,204817,204801,204803,87302149,344068,344085,87302166,87302147,344085,344089,87302177,87302146,344072,344087,204814,204801,204802,87302149,344068,344076,141955096,87302151,87302147,344074,204822,204801,204801,87302149,274442,339969,204805,204801,270341] = 484257562624 := by decide +kernel
theorem c6 : K 484257562624 [33219] [552961,135173,135169,135169,200708,200705,200705,266243,6958721798146,27164610562,552961,274434,274434,274448,274433,274434,274433,552961,344065,274437,552982,552973,344079,552974,344068,274434,274435,344068,344071,552961,274436,274433,106041346,552961,204803,106041345,270340,274433,552984,270338,274433,274434,552967,88285187,552961,274436,88285188,106041353,88285188,274440,335877,335873,335881,335873,552961,552982,27182370819,552965,553001,552980,274435,274434,335876,27182370819,552987,106041345,274436,274433,204812,204801,270340,270337,270338,270337,552961,88285186,274437,552982,88285188,552976,274435,553028,274437,552979,552982,274448,274435,141832219,552971,274436,274433,204803,204801,204802,270338,270337,270339,270337,88285186,88285186,274435,88285205,274438,36327071773,36327071751,274438,274496,274435,274448,274434,274449,274433,552961,344065,204805,204801,397326,397313,397320,397313,552966,552974,344068,397314,397313,397315,397313,552983,344068,397331,397313,87302159,397314,397313,397315,397313,344090,397315,397313,344077,397315,344082,397327,397313,552962,87302153,344078,141901843,552967,344068,552977,204802,204801,204803,87302149,344068,344073,87302161,87302147,141762566,344068,87302162,87302146,36326088710,344071,552969,204804,204801,204801,87302149,274441,339969,204805,204801,270341] = 485331304448 := by decide +kernel
theorem c7 : K 485331304448 [8305,4153,2077,1039,260,522,16736,66948,133898] [413697,135174,135169,200709,200705,266244,266242,552961,22601207810,274437,552976,274435,106180611,552980,413697,274436,200707,200705,204802,266242,266243,22601207810,274437,274463,106180611,274451,106180610,413706,274436,552961,88215554,204804,88215553,552980,88215560,106110987,36327002113,552965,88215556,106110977,88215601,88215583,88215584,552976,552976,88215556,552972,204811,204802,204802,331783,331778,331779,331800,331778,141762561,141762580,106110979,26661359625,106110984,106110999,9303774007310,106110988,106110981,106111000,26661359626,26661359618,36344897547,36344897543,26644647952,1782605576278027,36344897558,36344897560,26661359627,553016,413697,204804,204801,204801,552980,274433,204806,331787,552970,331778,413715,552967,331780,552967,413697,274437,331778,26930712578,413704,331786,26930712578,26930712578,141832200,331780,26930712578,413708,552961,274437,331780,26930712581,413701,204802,204804,270341,331778,413706,331781,413718,413701,331782,413708,274437,141762561,331780,141762575,413697,274437,331780,105189384,106180615,413703,552961,204804,204802,270341,552972,274437,106110977,413697,135172,135169,135170,200707,200705,200706,266242,266243,22601207810,22601207810,274435,106180611,274442,106180610,413703,274436,200708,200705,204801,141692929,22601207810,22601207810,274435,106180611,141692940,413697,274436,88215554,88215554,204802,88215553,106110979,1783705087774725,88215556,88215561,106110977,1783705087774726,88215556,88215561,88215561,1783705087774735,88215556,88215558,204813,36327002113,106110978,36327002113,1783705087774727,26661359619,36327002119,36327002114,413705,204804,204801,204801,1783705087774727,274444,26930712580,204802,204804,270341,331779,331778,331782,331778,413699,274437,331779,26930712577,331782,26930712577,413699,274437,331780,26930712581,413700,204803,204803,270341,331779,331778,331781,331778,9304060071938,413697,274437,331780,9304060071941,413700,204804,204802,270341,105189383,274440,106110977,413697,552961,344065,409601,135173,135169,135169,200708,200705,200705,70389774,413697,204805,204801,266244,88285186,70389765,413705,344065,409601,274433,339969,405505,204801,270337,335873,65536] = 758867034112 := by decide +kernel
theorem c8 : K 758867034112 [1071192,4284772] [131073,196614,274437,274450,274434,274473,274434,274433,344065,274437,344083,274443,274435,344068,274441,274434,339972,196623,274437,274488,274434,274485,274434,274433,344084,274437,344085,344079,274443,274435,339972,344074,274445,274434,339972,196618,274437,274457,274434,274484,274434,274433,344065,274437,344088,344074,274444,274435,344068,274440,274434,339972,204809,270341,27163492353,270351,274434,9304309694466,270380,274434,274433,270358,274433,270338,274433,270339,274433,88285197,88285199,88285187,88285201,88285204,274437,274690,274433,274541,274468,274458,274497,274461,274435,274450,274434,274466,274433] = 758908977152 := by decide +kernel
theorem c9 : K 758908977152 [4284773,2142387] [204804,204802,270339,9304292851713,9304292851737,270338,270338,274433,270393,274433,270338,274433,270339,274433,88285187,274437,335876,335904,88285185,88285224,88285186,88285187,88285231,88285230,88285209,274436,274433,335875,335903,335893,335885,274638,274497,274496,274522,274489,274435,274474,274434,274472,274433,204803,204802,204801,270338,270338,270337,270360,274433,270338,274433,270339,274433,88285187,88285185,274436,274433,88285188,88285187,88285226,88285201,274437,274495,274466,274504,274488,274435,274455,274434,274463,274433,204805,204801,88285186,274437,274450,274435,274445,274434,204816,204801,88285186,274437,274450,274435,274442,274434,204813,204801,88285186,274437,274462,274435,274450,274434] = 758934142976 := by decide +kernel
theorem c10 : K 758934142976 [535597,267799,133900,1071208] [344065,204805,204801,344100,344090,344102,344090,87302159,344090,344095,344096,87302168,344074,204817,204801,204803,87302149,344068,344080,87302156,87302147,344080,344087,87302162,87302146,344068,204814,204801,204802,87302149,344068,344081,87302168,87302147,204813,204801,204801,274433,339969,204805,204801,270341,131079,135169,141623297,196612,274437,1781428485554178,36309106711,141623316,274434,274434,274433,344075,274437,141623318,344068,141623312,274434,274435,339972,344073,36309106689,141623297] = 759437459456 := by decide +kernel
theorem c11 : K 759437459456 [2142418] [204805,27163492354,270339,27163492353,36291280921,270338,274434,274433,270393,274433,270338,274433,270339,274433,88285212,88285217,88285185,88285204,88285186,88285187,88285219,88285204,88285219,274437,9299730432007,9299730432031,9299730432001,9299730432040,9299730432002,9299730432003,9299730432047,9299730432027,9299730432015,9299730432015,9299730432001,9299730432014,274436,274433,36324835415,274629,274497,274496,274522,274489,274435,274474,274434,274472,274433,141623297,204803,204802,204801,270338,270338,270337,141623330,270340,274433,270338,274433,141623297,88285187,88285185,274436,274433,335875,88285196,88285186,141623297,141623318,141623309,88285199,141623310,88285188,274437,141623318,141623324,274435,141623364,274437,141623315,141623318,274448,274435,36309106715,141623307,274436,274433] = 759454236672 := by decide +kernel
theorem c12 : K 759454236672 [2142419,535605,267803,1071216,4284868] [204805,204801,88285186,274437,141623312,274434,274435,141623316,204803,204801,88285186,274437,274462,274435,274450,274434,141623306,344065,204805,204801,141623316,344072,36326932501,141623301,344068,87302163,9299478773781,344072,344095,344096,141623312,87302153,344068,141623308,204811,204801,204803,87302149,344068,344080,9299478773772,344074,87302161,87302147,9299730432012,36291280903,344068,36291280913,87302151,87302146,9299478773763,141623306,204804,204801,204801,274433,339969,204805,204801,270341,131083,135169,135169,196612,274437,1781428485554178,1781428485554177,274435,274434,609767378180571137,274444,274434,274433,344065,274437,344098,344073,274439,274435,344068,274437,274434,339972,204804,27163492354,27163492353,270338,27163492353,270360,274433,270338,274433,270339,274433,88285197,88285215,88285187,88285216,88285208,274437,274783,274433,274548,274495,274466,274504,274488,274435,274455,274434,274463,274433] = 759714283520 := by decide +kernel
theorem c13 : K 759714283520 [4284869,2142435] [204804,204802,9304292851713,270338,9304292851713,9304292851736,270340,274433,270338,274433,270339,274433,88285187,274437,335876,335890,88285204,88285186,88285187,88285249,88285223,88285195,274436,274433,335875,335885,335890,335883,274580,274520,274503,274503,274515,274435,274473,274434,274457,274433,204803,204802,204801,270338,270338,270337,270356,274433,270338,274433,270339,274433,88285187,88285185,274436,274433,88285188,88285187,88285220,88285191,274437,274502,274464,274482,274496,274435,274448,274434,274449,274433,204805,204801,88285186,274437,274462,274435,274450,274434,204812,204801,88285186,274437,274458,274435,274441,274434,204810,204801,88285186,274437,274466,274435,274446,274434] = 759739449344 := by decide +kernel
theorem c14 : K 759739449344 [535609,267805,133903,66952,133906] [344065,204805,204801,344116,344095,344096,87302168,344095,344080,344087,87302164,344096,344094,344081,87302171,344068,344075,204816,204801,204803,87302149,344068,344073,87302158,87302147,344073,344073,87302159,87302146,344068,204813,204801,204802,87302149,344068,344071,87302158,87302147,204812,204801,204801,274433,339969,204805,204801,270341] = 761014517760 := by decide +kernel
theorem c15 : K 761014517760 [535628,4285032] [135169,105971713,200709,204801,266244,266242,266243,105971745,105971735,105971755,274442,105971721,105971724,105971743,105971721,105971790,274444,274433,105971730,105971783,274445,274451,27182301187,274446,27182301186,105971726,274436,200707,204801,204802,266242,266243,105971734,105971744,274442,105971733,105971721,105971746,105971783,274444,274433,105971742,274445,274451,27182301187,274443,27182301186,105971722,274436,200708,204801,204801,266243,105971733,105971743,105971721,105971746,105971783,274445,105971733,105971726,105971749,105971719,105971808,274450,274433,105971731,105971785,274447,274463,27182301187,274451,27182301186,105971722,274436,204803,88215553,105971713,88215586,105971715,88215567,105971713] = 761090015232 := by decide +kernel
theorem c16 : K 761090015232 [8570066] [204802,2381908383236098,9304057970740,9304057970745,9304057970695,9304057971042,9304057970750,9304057970752,9304057970740,105971791,105971740,105971742,105971748,105971724,105971745] = 761094209536 := by decide +kernel
theorem c17 : K 761094209536 [8570067] [204802,204803,204801,105971724,105971734,105971724,105971729,105971744,105972268,105971739,105971735,105971743,105971717,105971736] = 761098403840 := by decide +kernel
theorem c18 : K 761098403840 [2142517,1071259] [204804,204802,27164475646,27164475411,205113,204802,204802,27164475502,27164475420,27164475407,204982,204802,204801,27164475501,27164475422,27164475404,27164475429,27164475397,27164475425,27164475398,27164475422,105971781,204804,204801,204801] = 761148735488 := by decide +kernel
theorem c19 : K 761148735488 [267815,133908,535636] [274433,204806,105971729,105971735,105971736,105971722,105971713,105971736,105971743,274437,105971741,105971726,105971713,105971730,105971743,274437,105971737,36340826114,105971719,105971713,105971737,105971724,105971780,274437,105971739,204802,204804,270341,105971720,105971728,105971730,274437,105971729,9290653171714,105971717,105971713,105971734,105971717,105971762,274437,105971735,204803,204803,270341,105971737,105971714,105971734,105971718,105971785,274437,27182301227,105971719,204804,204802,270341,274446,27164475393,105971713,135169,36344758273,200709,204801,266244,266242,36344758273,22601207811,36344758273,274436,274433,36344758299,36344758280,36344758371,274451,274458,9304311660547,274455,9304311660547,9304311660557,36344758273,274436,200707,204801,204802,266242,266243,22601207811,609769645906395137,274436,274433,274594,274463,274460,274469,274434,274435,274436,36344758273] = 761618497536 := by decide +kernel
theorem c20 : K 761618497536 [2142548] [88215553,36344758273,204802,204803,204801,331784,36344758309,36344758280,331782,36344758298,331781,36344758311,331786,331838,331838,331828,331871,331837,331805,331819,331849,331826,331818,331792,36344758332,36344758303,36344758285,36344758279,36344758330,36344758296] = 761635274752 := by decide +kernel
theorem c21 : K 761635274752 [2142549,1071275] [204804,204802,331786,331787,331795,331811,331794,331794,331823,331791,331798,9304293834855,9304293834767,205246,204802,204802,331784,331793,331786,331815,331797,331794,9304293834789,9304293834921,9304293834765,9304293834759,9304293834810,9304293834776,204871,204802,204801,331785,331788,331790,9304293834773,9304293834781,9304293834765,9304293834759,9304293834810,9304293834776,9304293834753,36344758346,204804,204801,204801,36344758292] = 761685606400 := by decide +kernel
theorem c22 : K 761685606400 [267819] [274433,204806,331788,36344758277,36344758273,331802,9304343117830,9304343117836,36344758312,331781,36344758308,274437,331779,9304343117831,9304343117833,331813,9304311660555,9304311660552,9304311660545,9304311660569,9304311660557,9304311660551,331781,9304343117884,9304343117832,9304343117836,36344758289,274437,331781,36344758317,204802,204804,270341,331779,9304343117829,331795,9304343117834,9304343117831,331820,9304343117870,9304343117829,9304343117831,274444,9304293834753,331781,9304293834802,274437,331781,274485,9304343117834,36344758274,204804,204802,270341,274452,9304293834753,36344758273] = 761819824128 := by decide +kernel
theorem c23 : K 761819824128 [535640,2142564] [135169,135170,135169,200707,200706,200705,266242,266244,266242,266243,22601207811,22601207809,274436,274433,274509,274563,274434,274474,274433,274484,274434,274435,274436,200709,204801,266244,266242,266243,22601207811,22601207809,274436,274433,274594,274463,274460,274469,274434,274435,274436,200707,204801,204802,266242,266243,22601207811,22601207809,274436,274433,274491,274459,274451,274459,274434,274435,274436,200708,204801,204801,266243,22601207811,22601207809,274436,274433,274531,274467,274458,274459,274434,274435,274436,88215553,88215553,204802,88215553,141951025,88215578,88215573,88215577,88215617,88215561,141951007,141950984,88215577,88215561,88215559,88215621,88215561,88215561] = 761903710208 := by decide +kernel
theorem c24 : K 761903710208 [4285130] [204803,204802,331786,331777,331787,331777,331785,331777,331813,331777,331784,331777,331780,331777,331805,331777,331788,331777,331784,331777,205432,204802,204802,331784,331777,331780,331777,331796,331777,331783,331777,331780,331777] = 761912098816 := by decide +kernel
theorem c25 : K 761912098816 [4285131,1071283] [204803,204802,204801,331785,331777,331783,331777,331781,205309,204801,141951028,141951072,141950993,141950993,204871,204801,204803,204904,204801,204802,141950997,204863,204801,204801] = 761954041856 := by decide +kernel
theorem c26 : K 761954041856 [267821,133911] [274433,204806,331788,331777,331830,331777,331822,331777,141950986,331838,331777,141951047,274453,331779,331777,331795,331777,331827,331777,274497,331780,331777,331825,331777,141951024,141950989,141950989,274451,331781,331777,274476,204818,204804,270341,331780,331777,331792,331777,274460,331780,331777,331799,331777,274473,331781,331777,274455,204811,204803,270341,331780,331790,331777,141951004,274444,331781,331777,274462,204812,204802,270341,274449,204813,204801,270341] = 762356695040 := by decide +kernel
theorem c27 : K 762356695040 [66956] [135172,135169,200709,200705,22601207810,274437,274434,274435,200707,200705,22601207810,274437,274434,274435,200708,200705,22601207810,274437,274434,274435,88215554,204804,88215553,88215576,88215583,88215589,88215567,204815,204802,204951,204802,205009,204801,204925,204801,204803,204898,204801,204802,204884,204801,204801,274433,204806,331787,331782,331783,331790,274448,331778,331783,331795,274453,331779,331797,274469,274446,204808,204804,270341,331778,331783,331791,274449,331779,331799,274472,274446,204809,204803,270341,331779,331793,274475,274452,204814,204802,274437,204811,204801,270341] = 762893565952 := by decide +kernel
theorem c28 : K 762893565952 [66957] [135172,135169,135170,200707,200705,22601207810,274437,274434,274435,200708,200705,22601207810,274437,274434,274435,88215554,88215554,204802,88215553,88215576,88215578,88215583,88215558,204813,204802,204978,204801,204929,204801,204803,204873,204801,204802,204867,204801,204801,274433,204806,331787,331782,331783,331778,331791,274453,331778,331783,331778,331787,274449,331779,331778,331789,274472,274446,204808,204804,270341,331779,331778,331782,274446,331779,331778,331783,274454,274445,204809,204803,270341,331779,331778,331783,274461,274449,204812,204802,274437,204811,204801,270341] = 763430436864 := by decide +kernel
theorem c29 : K 763430436864 [33479,8370] [135173,135169,135169,200708,200705,22601207810,274437,274434,274435,88215554,88215553,204803,88215553,88215583,88215565,88215596,88215559,88215587,88215559,204813,204801,204980,204801,204803,204897,204801,204802,204862,204801,204801,274433,204806,331787,331777,331782,331777,331788,331777,331784,274469,331778,331777,331784,331777,331785,274472,331779,331777,331784,274475,274452,204812,204804,270341,331778,331777,331781,331777,331782,274454,331779,331777,331782,274461,274449,204811,204803,270341,331779,331777,331780,274455,274450,204812,204802,274437,204813,204801,270341,344064] = 768799145984 := by decide +kernel
theorem c30 : K 768799145984 [66968] [135171,135169,200709,200705,200753,200705,204803,200744,200705,204802,200742,200705,204801,70389772,204806,266245,266242,266243,266244,88285224,88285206,70389772,9295149531188,70389802,141951003,70389840,70389779,204803,204803,266242,266243,266244,88285188,88285218,88285208,87298064,9299730759719,9299730759722,9299730759711,87298121,204894,204802,266243,266244,88285187,87298057,88285211,141950983,141950989,88285202,88285201,87298079,69537801,141951084,204830,204801,266244,88285186,87298057,88285194,344102,204805,204801] = 769336016896 := by decide +kernel
theorem c31 : K 769336016896 [66969,33485,16743,2093,1047,262,8416] [135171,135169,135171,200706,200705,200707,200736,200705,204802,200731,200705,204801,70389772,70389763,204803,204803,266242,266243,266244,88285188,70389765,88285188,88285193,70389772,5790473981957,5790473981964,70389779,70389778,204804,204802,266243,266244,88285187,87298054,87298051,88285193,88285193,87298066,87298050,5790473981960,5790473981964,87298067,204823,204801,266244,88285186,87298055,87298050,88285188,87298064,344079,204805,204801,135183,135169,135170,200707,200705,200706,200731,200705,204801,70389774,70389762,204804,204802,266243,266244,88285187,70389765,88285188,88285191,70389776,5790473981957,70389775,204805,204801,266244,88285186,87298054,87298051,87298063,344078,204805,204801,135186,135169,135169,200708,200705,200705,70389762,70389761,204805,204801,88285186,70389765,344065,204805,204801,274444,339969,135173,135169,135169,69406726,274437,344065,204801,270337,335873,552960,65537,65537,65537,131077,131073,131073,196612,6954140499970,552961,274434,274434,344065,274437,552981,344068,552963,274434,274435,552963,27146715138,552961,204803,204802,204801,270338,27163492353,270347,274433,270338,274433,552961,88285187,552961,274436,88285188,274456,552981,552971,274435,552976,274437,552978,552966,274441,274435,552966,274436,274433,204805,204801,88285186,274437,552984,274434,274435,552972,204803,204801,88285186,274437,274456,274435,274437,274434,552963,344065,204805,204801,552984,552978,344078,141901843,552967,344068,552977,87302153,36326088723,344074,344073,344073,552969,87302153,344068,552964,204810,204801,204803,87302149,87302159,141762562,87302158,552968,204804,204801,204801,274433,339969,204805,204801,270341] = 966367641600 := by decide +kernel
theorem c32 : K 966367641600 [16834] [105971713,552961,135172,105971713,200709,204801,266244,266242,552961,22601207811,552961,274436,274433,552993,552971,105971713,274444,552984,274435,27182301187,552972,105971713,274436,200707,204801,204802,266242,266243,22601207811,22601207809,274436,274433,105971727,274440,274457,27182301187,274438,27182301186,105971715,274436,552961,88215555,552961,204802,88215553,105971713,552982,552962,552965,105971716,204804,204802,331786,331777,331788,331777,552965,552980,331784,331777,331783,331777,331780,331777,552976,552984,27164475395,552970,27164475426,27164475397,552969,552979,27164475393,553073,552984,552972,204810,204802,204802,331784,331777,331791,331777,141762563,27164475399,27164475419,9304293834782,9304293834756,552986,105971713,204804,204801,204801,552974,274433,204806,331788,331777,393218,393217,552977,105971715,552970,331779,331777,393218,393217,105971734,105971717,552963,331781,331777,552971,552975,105971713,274437,331779,331777,331791,331777,141832206,141832194,331781,331777,105971723,552961,274437,331781,331777,552978,552962,105971716,204802,204804,270341,105971718,274437,141762561,105971716,274437,105971720,552961,204804,204802,270341,274441,27164475393,105971713] = 968515125248 := by decide +kernel
theorem c33 : K 968515125248 [67340] [135172,135169,200709,200705,22601207810,274437,274434,552961,200707,200705,22601207810,274437,274434,274435,552961,88215554,204804,88215553,552977,88215556,552972,88215587,88215563,552975,204802,204802,553134,204805,204801,552988,553018,552980,204802,204801,204803,141762611,141762566,552992,204804,204801,204801,274433,204806,331787,552967,331778,552976,331780,552979,274441,331778,331790,141832207,331780,552996,274437,552972,274437,204812,204804,270341,331778,331785,331789,274454,141762561,331780,141762577,141762562,274440,274449,552969,204804,204802,274437,204813,204801,270341] = 969051996160 := by decide +kernel
theorem c34 : K 969051996160 [67341,33671] [135172,135169,135170,200707,200705,22601207810,274437,274434,274435,200708,200705,22601207810,274437,274434,141692929,88215554,88215554,204802,88215553,88215577,88215558,204856,36327002113,36327002145,36327002120,36327002114,36327002144,204805,204801,204948,204801,204803,204850,204801,204802,204836,204801,204801,274433,204806,331787,331778,331789,331778,331786,331778,141889542,331780,274472,331778,331778,331781,331778,331783,274454,331779,331778,331783,274461,274449,204810,204804,270341,274446,274446,274441,204807,204803,270341,274446,274441,204808,204802,274437,204809,204801,270341,552961] = 970662608896 := by decide +kernel
theorem c35 : K 970662608896 [4209,2105,1053,527,66,536] [344065,135174,135169,200709,200705,393248,552962,200720,200705,204803,552994,200708,200705,204801,70389774,204806,266245,266242,552961,266244,393238,552966,88285193,393219,393221,393217,552977,88285188,70389784,393223,393221,393219,393217,393230,393217,393224,393217,36309176322,36309176332,393260,552962,70389765,552971,70389775,204803,204803,266242,266243,266244,88285188,87298057,393219,393219,393217,88285195,88285193,88285193,87298068,393219,393217,36327071762,36327071755,36327071746,36327071751,87298068,36308324385,393256,552980,204805,204801,266244,88285186,87298057,88285188,552964,552989,344072,204805,204801,135184,135169,135171,200706,200705,200707,200728,200705,204802,141692929,200716,200705,204801,70389770,70389763,204803,204803,266242,266243,266244,88285188,70389765,70389774,70389774,70389772,204804,204802,266243,266244,88285187,36309176326,36309176322,36309176332,36309176332,204805,204801,266244,88285186,87298055,87298063,344071,204805,204801,552970,135173,135169,135169,200708,200705,200705,70389762,70389761,204805,204801,88285186,70389765,344065,204805,204801,274442,339969,135173,135169,135169,69406726,274437,344065,204801,270337,335873,413696] = 1717986918400 := by decide +kernel
theorem c36 : K 1717986918400 [4296,17188,68756] [65537,65537,131078,131073,196613,5785909395458,196611,5785909395458,552961,22583312386,204804,204802,552975,552979,204802,204802,106110979,36344897573,552961,413697,204804,204801,274433,204806,552983,413703,274437,141832222,413709,552961,274437,413703,204802,204804,270341,413725,413711,274437,141762561,141762571,413697,274437,413703,552961,204804,204802,274437,413697,131076,131073,135170,196611,5785909395458,196612,5785909395458,22583312386,204804,204802,204867,204802,106110979,204843,204802,106110978,413721,204804,204801,274433,204806,413745,413710,274437,413725,413711,274437,413713,413702,413717,274437,413703,204802,204804,270341,413725,274437,102039560,413717,274437,413703,204803,204803,270341,413725,274437,413705,204804,204802,274437,413697,552961,88145920,135171,88145921,200709,204801,106041345,200716,204801,204803,552992,200708,204801,204801,70389763,204806,70389765,552970,70389762,70389763,552971,88145921,70389765,204810,266246,27181387779,266253,266260,88145944,88145944,552971,204806,266246,552969,266243,27182370818,552971,266245,552983,22601072644,27182370827,553018,27182370821,27182370828,204808,204803,266243,266259,141762575,266245,22601072644,22601072671,22601072660,9299730432045,9299730432015,9299730432009,9299730432010,9299730432001,9299730432009,553036,204805,204801,22601072642,552975,88145921,204805,204801] = 1729261207552 := by decide +kernel
theorem c37 : K 1729261207552 [68757,34379,8595] [135171,135170,135170,200706,200706,27164610563,200732,200706,27164610563,141692943,106041347,200706,204801,106041345,200717,204801,36344827905,200720,204801,204801,70389763,70389762,204804,6958704955395,70389762,70389763,70389772,70389762,327697,327682,327683,70389774,327682,327683,70389773,327683,70389777,204811,6958704955395,36309176322,27181387778,36309176329,36309176323,36309176326,327691,327682,327683,26929725446,36309176329,327682,327683,26896302088,36309176329,327682,36309176321,36309176338,27182370827,204803,204803,266243,266242,266253,27182370817,266251,26929725476,27182370855,27182370855,9303487741960,27182370849,27182370828,204809,204802,266244,266242,9304311730182,266245,26929725452,26929725457,26929725444,26929725451,26929725443,26929725451,9304311730195,26358382613,9304311730209,9303487741959,9303487741954,9304311730183,9304311730201,9304311730190,204812,204801,26929725451,26929725442,26929725443,204910,327691,327691,327692,26930708481,327693,26930708490,204803,204804,327687,327691,327696,204817,204803,327688,327697,9303739400205,204810,204802,204818,204801,552972,413697,135173,135169,135169,200708,200705,70389762,413697,204805,552976,70389765,552970,204806,552988,413708,204802,204804,102039574,141762562,413712,552961,204804,204802,413708] = 1735166787584 := by decide +kernel
theorem c38 : K 1735166787584 [2149,1075,269,135,17,9,5,3] [274433,135174,135169,26930642945,413697,135170,135169,135172,69406726,274437,327682,327686,327693,413700,274437,327683,36308193292,36308193282,327684,413704,274437,327684,413706,327691,69406730,69406724,327683,36309176332,36309176322,327684,413704,141692929,274437,327684,105185288,141692930,413700,327691,141692935,69406728,69406723,327684,36308193293,327684,105185288,274443,274445,327697,413700,552961,135172,135169,135170,69406726,274437,327697,69406727,69406724,106041351,413711,204801,270337,135174,135169,200710,327691,65543,65537,65538,131076,131073,131074,196611,5785909395458,196612,5785909395458,22583312386,22583312386,204802,204802,106110979,456628502470590469,456628502470590472,204806,204802,106110978,456628502470590470,413700,204804,204801,274433,6894262550532,204802,204804,270341,413702,274437,413702,274437,413701,204803,204803,270341,413702,274437,413701,204804,204802,274437,413697,131077,131073,135169,141623297,22583312386,22583312386,204802,204802,106110979,456628502470590469,456628502470590473,9304293834754,141623297,413697,204804,204801,274433,6894262550532,204802,204804,270341,413703,274437,36291280897,413700,274437,413701,141623297,204804,204802,274437,413697,88145922,88145922,135171,88145921,106041347,200706,204801,106041345,200715,204801,2381912678203393,200716,204801,204801,70389763,70389762,204804,6958704955395,70389762,70389763,70389765,70389762,88145923,70389765,204809,6958704955395,266243,27181387778,266246,106172419,88145924,2381908131577864,27182370826,204803,204803,266243,266242,266246,27182370817,266247,22601072644,27182370821,27182370830,27182370830,27182370826,204807,204802,266244,266242,266248,22601072643,9303772758022,9303772758033,9303772758031,204811,204801,22601072642,1783705086722056,88145924,204805,204801,135181,36326932481,106041346,36326932481,200708,204801,204801,70389763,70389761,36326932481,27182370818,204804,204802,266244,266241,266247,9299730432004,27182370821,156101030524849618946,9299730432008,27182370821,27182370826,204808,204801,9299730432002,1783705086722056,36326932484,204805,204801,413706,135173,135169,135169,200708,200705,70389762,413697,204805,1764935794360324,70389765,70389768,6894262550534,204802,204804,413718,204803,204803,413712,204804,204802,413706,274433,26930642948,135170,135169,26930642945,413697,135171,135169,9304060002305,413697,135172,135169,135170,69406726,274437,69406741,69406724,106041349,413707,204801,270337,135174,135169,200710,552971,344065,409601,65542,65537,65537,131077,131073,131073,196612,18019909634,413697,204805,88285186,344065,409601,70320130,413697,135172,70320129,88215554,1483465112616966,70320133,88215553,413697,344065,409601,204801,22349414403,135172,135171,200710,262149,262145,344065,204806,106041345,22349414406,106041345,344065,413697,344065,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (cv w c12 (cv w c13 (cv w c14 (cv w c15 (cv w c16 (cv w c17 (cv w c18 (cv w c19 (cv w c20 (cv w c21 (cv w c22 (cv w c23 (cv w c24 (cv w c25 (cv w c26 (cv w c27 (cv w c28 (cv w c29 (cv w c30 (cv w c31 (cv w c32 (cv w c33 (cv w c34 (cv w c35 (cv w c36 (cv w c37 (ce w c38)))))))))))))))))))))))))))))))))))))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 6552 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6552 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x7_4x2_5x1

namespace D3x7_4x1_5x1
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,4,5]
def bound : Nat := 2016
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [64,130,262,4208] [274448,344067,274436,344078,274434,274434,204805,270340,27163492353,270348,274433,270338,274433,88285194,88285199,274436,274454,274446,274462,274434,274442,274433,204804,204801,88285186,274436,274449,274434,204809,204801,88285186,274436,274450,274434,344065,204804,204801,344086,344078,87302161,344078,344071,87302162,344067,204812,204801,204802,87302148,344067,87302155,87302146,204809,204801,204801,274433,339969,204804,204801,270340] = 1895825408 := by decide +kernel
theorem c1 : K 1895825408 [4209] [135174,105971713,200708,204801,266243,266242,105971748,274445,274450,27182301186,105971719,274435,200707,204801,204801,266242,105971729,274443,274451,27182301186,105971713,274435,204805,88215553,105971713,105971728,88215561,88215559,105971713,204803,204802,27164475461,27164475409,27164475410,204894,204802,204801,27164475409,27164475416,105971741,204803,204801,204801,274447,204805,105971727,105971729,105971731,274436,105971740,274436,27182301205,105971717,204802,204803,270340,105971721,274436,105971734,204803,204802,270340,274444,27164475393,105971713,135173,135169,200708,200705,22601207810,274436,274434,200707,200705,22601207810,274436,274434,88215554,204803,88215553,88215566,88215579,204812,204802,204865,204801,204863,204801,204802,204839,204801,204801,274433,204805,331785,331781,331787,274447,331778,331788,274455,274443,204807,204803,270340,331778,331783,274450,274444,204809,204802,274436,204809,204801,270340,135172,135169,135169,200707,200705,22601207810,274436,274434,88215554,88215553,204802,88215553,88215572,204823,204801,204867,204801,204802,204823,204801,204801,274433,204805,331785,331777,331783,331777,331782,274455,331778,331777,331779,274450,274444,204808,204803,270340,274441,274439,204806,204802,274436,204807,204801,270340] = 1912602624 := by decide +kernel
theorem c2 : K 1912602624 [2105,1053,527] [344065,135173,135169,200708,200705,200735,200705,204802,200724,200705,204801,70389770,204805,266244,266242,266243,88285201,88285198,70389770,70389809,70389775,204803,204802,266242,266243,88285187,87298055,88285196,88285189,87298063,204855,204801,266243,88285186,87298055,88285187,344088,204804,204801,135180,135169,135170,200706,200705,200706,200718,200705,204801,70389768,70389762,204803,204802,266242,266243,88285187,70389764,70389769,70389769,204804,204801,266243,88285186,87298053,87298058,344068,204804,204801,135179,135169,135169,200707,200705,200705,70389762,70389761,204804,204801,88285186,70389764,344065,204804,204801,274440,339969,135172,135169,135169,69406725,274436,344065,204801,270337,335873] = 2147483648 := by decide +kernel
theorem c3 : K 2147483648 [33] [413697,65542,65537,131077,131073,196612,5785909395458,196611,5785909395458,22583312386,204803,204802,204823,204802,106110978,413710,204803,204801,274433,204805,413714,274436,413706,413707,274436,413699,204802,204803,270340,413716,274436,413702,204803,204802,274436,413697,131076,131073,135169,196611,5785909395458,22583312386,204803,204802,204829,204802,106110978,413706,204803,204801,274433,204805,413722,413707,274436,102039557,413708,274436,413702,204802,204803,270340,413700,274436,413700,204803,204802,274436,413697,88145922,135172,88145921,200708,204801,106041345,200711,204801,204802,200723,204801,204801,70389763,204805,70389764,70389767,70389762,88145926,70389764,204806,266245,27181387778,266248,88145932,88145934,204811,266245,266247,27182370817,266249,27182370839,27182370826,27182370835,27182370823,204804,204802,266243,266254,22601072643,22601072664,22601072646,204848,204801,22601072642,88145930,204804,204801,135177,135170,135169,200706,200706,27164610562,106041351,200706,204801,106041345,200713,204801,204801,70389763,70389761,204804,6958704955394,70389762,70389762,327690,327682,26929725445,70389765,70389768,27182370821,204803,204802,266243,266241,266245,26929725450,27182370818,26929725447,26929725447,27182370827,27182370826,27182370824,204806,204801,26929725449,26929725442,204834,327689,327689,26930708481,327688,26930708488,204803,204803,204821,204802,204811,204801,413704,135172,135169,135169,200707,200705,70389762,413697,204804,70389774,204806,413718,204802,204803,413708,204803,204802,413703,274433,135173,135169,26930642945,413697,135170,135169,135171,69406725,274436,413700,274436,413702,69406734,69406723,274441,274439,413708,135171,135169,135170,69406725,274436,69406735,69406723,106041347,413704,204801,270337,135173,135169,200709,65548,65537,65537,131076,131073,131073,196611,5785909395458,22583312386,22583312385,204802,204802,106110978,413698,204803,204801,274433,6894262550531,204802,204803,413700,204803,204802,413700,88145922,88145921,135171,88145921,106041346,200706,204801,106041345,200709,204801,204801,70389763,70389761,204804,6958704955394,88145922,27182370821,204803,204802,22601072646,204810,204801,22601072642,88145924,204804,204801,413700,135172,135169,135169,200707,200705,70389762,413697,204804,1764935794360323,6894262550532,204802,204803,413700,204803,204802,413700,274433,26930642947,135170,135169,26930642945,413697,135171,135169,135170,69406725,69406733,106041347,413701,204801,270337,135173,135169,200709] = 4294967296 := by decide +kernel
theorem c4 : K 4294967296 [17,9,5,3] [344065,409601,65541,65537,65537,131076,131073,131073,196611,18019909634,413697,204804,88285186,344065,409601,70320130,413697,135171,70320129,88215554,1483465112616965,88215556,413697,344065,409601,204801,22349414403,135171,135171,200709,344068,204805,106041345,344069,413697,344065,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (ce w c4)))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 2016 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2016 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x7_4x1_5x1

namespace D3x7_5x1
def cls : Cls := mkCls 8 [3,3,3,3,3,3,3,5]
def bound : Nat := 640
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [204826,413708,204802,204801,274433,204804,413713,274435,413701,204802,204802,274435,413697,135173,88145921,200707,204801,106041345,200712,204801,204801,70389770,88145927,70389763,204808,22601072665,27182370825,27182370824,204806,204801,22601072642,88145928,204803,204801,413702,135171,135169,135169,200706,200705,70389762,413697,204803,204812,102039560,413702,204802,204802,413699,274433,135172,135169,26930642945,413697,135170,135169,135170,69406724,69406730,106041346,413700,204801,270337,135172,135169,200708,344068,409601,65540,65537,65537,131075,131073,131073,18019909635,413697,344066,409601,70320130,413697,135170,70320129,88215554,413698,344065,409601,204801,22349414403,135170,135171,344068,413697,344065,274433,339969,405505,204801,270337,335873,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 640 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((640 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x7_5x1

namespace D3x6_4x1
def cls : Cls := mkCls 7 [3,3,3,3,3,3,4]
def bound : Nat := 231
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [344092,204802,135172,70320129,70320140,88215553,344077,135170,135169,135169,204807,135172,344078,204803,22349414405,344066,135170,135170,200707,204805,88215553,344065,274433,339969,65539,65537,65537,131074,131073,131073,52494339,344065,135171,135169,70389763,344066,274433,339969,204801,270337,335873,135169,200705,266241] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 231 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((231 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x6_4x1

namespace D3x6_4x2
def cls : Cls := mkCls 8 [3,3,3,3,3,3,4,4]
def bound : Nat := 720
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [204829,483351,204803,204801,483329,274433,204804,274450,123936769,274441,483329,204803,204801,135173,88145921,200707,204801,483343,70389775,483336,88145921,70389763,204810,22601072661,483366,88145921,204803,204801,135178,135169,200707,200705,200706,200705,70389762,204804,70389770,204808,31745773589,204804,204819,204802,204818,204801,483329,274433,135172,135169,274448,274446,69406733,123867148,274435,69406740,31744790531,274438,483334,135171,135169,135169,69406724,204806,270337,135172,135169,200708,344070,65541,65537,131076,131073,196611,196610,18019909634,204804,204808,88285186,344070,204803,131075,131073,135169,123797505,18019909634,204804,123797515,344065,204803,70320130,135171,70320129,88215569,70320144,70320140,135187,31745703937,88215554,31745703937,344086,135171,135169,135169,204809,135173,262153,344072,204804,262146,22349414401,31710248961,262147,344068,204804,344068,135170,135171,200708,262146,262155,344069,204804,262147,8131247669252,344066,135171,135170,200708,204806,88215553,344065,483329,274433,339969,65540,65537,65537,131075,131073,131073,52494343,344065,135172,135169,196611,70389762,52494340,344067,274433,339969,204801,270337,335873,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 720 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((720 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x6_4x2

namespace D3x6_4x3
def cls : Cls := mkCls 9 [3,3,3,3,3,3,4,4,4]
def bound : Nat := 2223
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [32,132,266] [274461,483333,548865,344065,274436,344070,483335,552961,483329,204805,270340,270343,274433,123936769,552969,88285199,274442,31763669003,31763669002,552966,274436,552979,274435,274433,483338,548865,344065,204804,204801,344074,483338,87302159,141762570,344067,9308892045314,483339,552961,483329,274433,339969,204804,204801,270340,135184,200709,266244,266243,552961,274454,552991,274436,552961,274435,200708,204801,123867137,266242,123867175,274435,274433,123867164,274436,274434,123867137,552961,204805,88215553,88215567,552972,552979,88215555,204819,31763599361,31763599370,31763599373,31763599367,31763599428,552961,204804,204801,141762583,552998,204803,204801,204801,552974,274439,204805,274471,141762561,141762574,274446,124063756,36023111681,274455,552965,204803,204802,270340,552980,274439,204814,204801,270340,483329,548865,344065,135173,135169,200708,200705,483343,200706,200705,204802,141692929,483342,70389762,204805,266244,266242,483329,483343,70389768,31745773589,483333,70389764,204803,204802,266242,266243,88285187,36309176333,88285187,36057649154,36309176328,31763668996,36309176321,31763668993,36309176334,483329,344065,204804,204801,552969,483329,274433,339969,135172,135169,135169,69406725,274436,344065,204801,270337,335873] = 2952790016 := by decide +kernel
theorem c1 : K 2952790016 [2136] [65537,131078,196613,274444,552968,196612,274451,274446,274433,552969,204805,553003,552969,552968,204812,204802,8131498344457,8131498344461,8131498344455,141762586,141762571,553038,204804,204801,552961,204803,204801,274433,204805,274463,274458,552961,204803,204802,270340,552970,274449,204804,204801,131077,135169,123797505,196611,141692951,123797505,141692929,204805,22600089602,22600089609,31727878154,9299729448999,123797582,204802,204802,204801,2384176125968385,123797525,123797532,204804,204801,204802,204801,123797505,274433,204805,123797519,274440,31745703957,123797509,274436,204802,204803,270340,274463,31727878145,274446,123797505,204804,204801,552961] = 2986344448 := by decide +kernel
theorem c2 : K 2986344448 [4274] [135173,88145921,200708,204801,552976,200707,204801,204801,70389798,88145924,88145921,88145931,552968,70389764,552965,70389763,70389761,88145930,70389764,204806,88145930,88145921,88145931,88145932,88145935,8131246686209,141762566,141762576,88145923,8131246686261,8131246686265,8131246686215,88145966,88145943,552971,204805,141762576,553059,204804,204801,552983,22601072642,552983,22601072643,552982,88145930,204804,204801,135177,31763529729,200708,204801,31763529743,200706,204801,204802,31763529748,70389763,31763529729,204804,204801,266243,36309176330,31763529753,31763529736,36309176327,36309176347,36309176331,36309176333,36309176321,31763529735,36309176324,204815,266245,266251,266259,204939,204802,266243,141824010,266244,141824010,8131499327491,8131499327552,8131499327501,8131499327495,204833,204801,266244,8131499327500,8131499327512,8131499327501,8131499327495,8131499327499,31763529750,204804,204801,552969] = 3003121664 := by decide +kernel
theorem c3 : K 3003121664 [4275,1069,535,67,17,9,5,3] [135173,135169,200708,200705,200706,200705,200707,200705,70389762,204805,70389779,204807,36309176339,204813,204857,204824,204803,204824,204802,204826,204801,552961,135172,135169,135169,200707,200705,70389762,70389761,204804,552983,70389764,204809,553005,204803,204802,204823,204801,274433,135173,135169,274471,274454,141692957,274436,2383071782699019,141692929,274446,69406736,36308193301,124059659,36308193281,274446,36005281803,274447,69406748,36308193283,274437,274450,552967,135171,135169,135170,69406725,274436,274449,69406748,69406723,274441,135182,135169,135169,69406725,204807,270337,135173,135169,200709,483335,548865,344065,65542,65537,131077,131073,196612,196610,483329,18019909634,204805,483338,204803,88285187,483339,344065,204804,131075,131073,135170,141623297,196611,18019909634,204805,141623313,204804,88285186,344073,204804,483329,70320130,135172,70320129,483350,70320132,88215553,70320158,70320146,483335,483346,135176,36309106689,88215555,36309106689,22080061450,610067622399180830,36309106689,31763599377,36309106692,31763599361,36309106711,2383076094312450,483335,344065,135172,135169,135169,483342,204801,135174,262155,262148,483334,262148,344067,204805,262146,262157,22349414402,123936777,262148,344069,483329,204805,262148,22349414405,344066,135170,135172,200709,262146,262153,156177311343066677253,9299478773761,156177311343066677250,262148,344069,204805,123867137,262148,9299478773761,123867137,344065,204805,262148,9299478773765,344066,483329,135172,135170,200709,204812,88215553,344065,552961,483329,274433,339969,65541,65537,65537,131076,131073,131073,52494348,344065,135173,135169,196612,70389762,52494341,344071,274433,339969,204801,270337,335873,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (ce w c3))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 2223 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2223 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x6_4x3

namespace D3x6_5x2
def cls : Cls := mkCls 8 [3,3,3,3,3,3,5,5]
def bound : Nat := 1080
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [204834,483340,483346,204803,204801,483329,274433,204804,274446,123936769,274438,483329,204803,204801,135173,88145921,200707,204801,483338,483348,70389763,483337,88145921,70389763,204807,483377,88145921,204803,204801,135176,135169,200707,200705,200706,200705,70389762,204804,204810,204817,204808,204802,204811,204801,483329,274433,135172,135169,123867168,274435,31744790541,483333,135171,135169,135169,69406724,204803,270337,135172,135169,200708,344067,65541,65537,131076,131073,196611,18019909634,204804,344070,131076,131073,135169,123797505,18019909634,204804,123797510,344065,204803,70320130,135171,70320129,135185,31745703937,88215554,31745703937,344073,135171,135169,135169,204802,135173,262153,344068,344066,135170,135171,200708,344068,204804,344068,135171,135170,344068,483329,274433,339969,65540,65537,65537,131075,131073,131073,52494339,344065,135172,135169,70389763,344066,274433,339969,204801,270337,335873,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1080 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1080 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x6_5x2

namespace D3x5_4x3_5x1
def cls : Cls := mkCls 9 [3,3,3,3,3,4,4,4,5]
def bound : Nat := 3765
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [64,130,262,4208] [274453,483335,274434,274433,483342,274442,483335,483343,274434,274434,483333,204805,270340,27163492353,270350,274433,123936769,270346,274433,274433,274464,274471,274433,274451,274481,274434,274448,274433,483341,204803,204801,204801,270338,270337,483354,274435,274441,483345,483341,274434,274434,483336,204805,483460,204802,204802,204801,483352,483339,483351,204804,204801,483339,483352,483342,483396,204802,204801,204802,123936812,123936779,123936781,483329,274433,204805,483357,274436,483339,204808,204803,274454,483344,204804,204801,270340,483340] = 1895825408 := by decide +kernel
theorem c1 : K 1895825408 [4209,16840,33682] [135174,105971713,200708,204801,123867137,266242,270337,274433,31745773592,105971727,105971724,123867143,274435,274433,27182301189,123867149,105971713,123867137,200707,204801,204801,266242,270337,270337,105971730,274449,27182301209,274465,274433,27182301186,105971720,274435,274433,204810,105971727,105971775,105971731,105971740,204803,204802,27164475482,27164475409,27164475411,204936,204802,204801,27164475413,27164475414,105971763,204803,204801,204801,105971727,105971736,274433,204805,105971739,274436,105971725,274436,27182301211,105971714,204802,204803,270340,105971717,274436,105971735,204803,204802,270340,274454,27164475393,105971713,483329,135172,135169,135169,200707,200705,200705,266242,266241,483361,274435,274444,483344,274434,274434,483331,204805,123936810,123936779,483500,204802,204802,204801,483352,483339,483341,483345,204804,204801,483346,483346,483386,204802,204801,204802,123936800,123936770,483332,274433,204805,483353,483339,274442,483354,274436,483340,204802,204803,270340,274441,123936769,274439,483332,204804,204801,270340] = 1918894080 := by decide +kernel
theorem c2 : K 1918894080 [67366] [135169,200709,200748,204802,123867137,123867166,200706,204802,204801,200742,204801,200762,204801,204802,200734,204801,204801] = 1919942656 := by decide +kernel
theorem c3 : K 1919942656 [134734] [70389815,70389793,70389762,70389773,70389761,70389814,204817,31745773610,31745773575,31745773611,31745773570,31745773587,31745773574,31745773570,31745773577,31745773572,31745773613,31745773579,204810,204801,123998322,204912,123998226,123998358,205057,204802,31728078901,204986,204801,123998232] = 1920466944 := by decide +kernel
theorem c4 : K 1920466944 [134735,8421,4211] [204805,204826,204803,204819,204802,204822,204801,483344,135171,135170,135169,200706,200706,200705,483348,200708,204801,483343,483352,200706,204801,204802,483340,70389763,483329,204804,204801,70389770,483339,483339,70389762,70389762,483331,483347,70389764,204808,266245,266241,483337,483345,483346,266243,266241,483375,483353,483339,483372,483343,483348,483340,204803,204802,266243,266241,266255,266241,123936782,123936770,483423,204805,483336,204817,204803,483341,204804,204801,135180,135169,200708,200705,483350,200706,200705,204802,123936791,483329,70389762,204805,266244,483335,266242,70389762,483340,483353,70389769,31745773588,483345,70389764,204807,204802,266242,266254,123936783,483526,204805,483354,204816,204803,483367,204804,204801,135180,135169,135170,200706,200705,200706,200718,200705,204801,123867137,70389762,70389762,204803,204802,266242,266242,266245,70389761,70389808,70389769,70389769,204807,204801,266243,266242,31745773570,31745773584,31745773618,31745773579,31745773570,31745773575,204808,204855,204803,204821,204802,204817,204801,483336] = 1946157056 := by decide +kernel
theorem c5 : K 1946157056 [1053,527] [274433,135173,135169,483359,274436,274491,483345,69406729,274446,483355,274436,135190,135169,135171,69406725,274447,69406734,123867142,274436,69406735,69406722,31744790534,274439,483340,135172,135169,135169,69406725,274436,204812,270337,135173,135169,200709] = 2147483648 := by decide +kernel
theorem c6 : K 2147483648 [33,136,274,2200] [413697,479233,65541,65537,65537,131076,131073,131073,196611,196609,196609,413712,483331,413698,479233,204805,413721,123936782,123936779,123936781,413713,413717,483329,204802,204802,204801,106110979,483330,413697,479233,274433,204805,483344,413698,483343,413697,274436,413700,483329,413697,204802,204803,413700,483329,413697,135174,200709,413727,200725,204802,123867137,123867161,106110978,123867155,200706,204802,204801,106110983,413708,200707,204801,204801,413720,70389774,27182370844,70389790,70389761,27182370818,413705,70389763,413697,413734,70389764,413701,70389764,413719,204805,31745773582,122949650,31745773598,31745773569,31745773607,106110977,106110987,31745773574,31745773570,31745773587,31745773571,31745773570,31745773579,31745773569,31745773627,31745773598,31745773575,31745773587,31745773580,204804,204801,106110996,106110989,123998224,413809,204804,204801,123998227,413698,413721,413725,413717,413721,204805,413735,204802,204803,413708,204803,204802,413710,483329,135171,135170,135169,200706,200706,200705,27164610563,483330,106041346,200706,204801,106041345,483331,70389763,483329,204804,204801,6958704955395,483330,483343,483333,27182370821,204803,204802,483364,204805,483350,204809,204803,483335,204804,204801,413700,479233,274433,135173,135169,483355,413697,274436,413712,483329,413697,69406744,413712,274436,413700,274436,413702,483337,413697,135170,135169,135171,69406725,413700,69406730,123867138,413704,483329,413697,204801,270337,135173,135169,200709,65540] = 5133828096 := by decide +kernel
theorem c7 : K 5133828096 [8804] [131076,196613,196611,196610,413697,196611,413726,413719,413707,204805,106111028,204914,204801,106110985,106110988,413756,204804,204801,413717,413725,413735,204805,204802,204803,413697] = 5142216704 := by decide +kernel
theorem c8 : K 5142216704 [8805] [131076,135170,123797505,196610,196612,196610,123797505,123797697,204804,204801,123797538,123797515,123797548,123797512,204820,123797528,123797566,123797530,204817,204802,31727878197,31727878164,31727878156,123797558,204805,204802,123797505,204804,131075,135170,135169,196610,106041346,196610,196611,204953,204980,204801,204895,205018,204802,204872,204801,204863,204802,204803,204804] = 5150605312 := by decide +kernel
theorem c9 : K 5150605312 [4403] [413697,131076,135169,135169,196611,413727,413787,413717,413725,413735,204805,106111080,106110990,204964,204801,106110994,106110997,413755,204804,204801,413710,413725,204805,204802,204803,413697] = 5167382528 := by decide +kernel
theorem c10 : K 5167382528 [2202] [135173,70320129,413724,413723,70320178,413713,135171,31745703937,31745703983,31745704037,31745703984,31745703967,31745703946,31745703952,135190,135171,135169,106041439,106041369,106041367,106041381,106041360,123994132,31441813528,123994149,123994144,123994152,31441813508,414022,135171,135170,135169,413722,123994115,413710,123994137,413698,123994134,31781552132,413700,413717,413732,413724,413737,413744,413709,413717,413815] = 5200936960 := by decide +kernel
theorem c11 : K 5200936960 [2203,551,69,35] [135173,135169,413712,413709,413724,135170,135169,135171,413709,413717,135171,135169,135170,106041395,413697,204801,135174,413756,204811,413734,204811,123994156,106110986,413723,204805,135175,135172,200709,413715,204811,106111016,413707,204805,135176,135171,200709,123994142,122945540,204816,106041345,106041363,204805,413702,135173,135169,200709,483329,65540,65538,65537,131075,131074,131073,196610,27146715138,196610,483329,18019909635,483329,204804,204801,1781428468776963,483330,483335,6958687059973,204803,204802,483346,204805,204802,483329,204804,105971714,131075,135169,105971713,196611,18019909635,18019909633,204804,204801,27164475395,105971730,204804,204801,105971726,204805,204802,204803,105971713,483329,70320131,483329,135170,70320129,483355,70320132,483357,483350,483333,27182301193,135170,27182301185,27182301234,27182301194,27182301194,27182301187,27182301258,483329,135173,135169,483341,483362,483353,135177,135169,135171,123867159,483350,135172,135169,135169,483342,204804,135174,106168333,483337,106168324,483344,262149,262145,106168331,106168321,483329,204820,106168324,106168328,123936770,262149,262145,106168323,483340,204805,262149,262145,106168323,483330,483345,204808,135175,135172,200709,204815,123867137,204812,204812,483333,135172,135170,200709,204812,135177,135169,200709,413697,479233] = 8589934592 := by decide +kernel
theorem c12 : K 8589934592 [9,5,3] [274433,65542,65537,131077,131073,483346,413697,131074,131073,135171,413712,483329,413697,52494338,135174,196613,196610,483329,413697,483344,413697,52494346,413713,483334,413697,52494341,135171,135171,196610,196611,413697,70389764,413714,31745773606,413705,413712,483329,413697,274433,135173,135169,65549,65537,65539,131074,131073,131075,413710,131075,131073,135170,123797505,413705,52494338,52494339,135171,135171,196610,196611,413697,70389764,52494341,413700,52494345,413706,52494341,135172,135170,196611,196612,70389763,31727878150,31727878146,31727878156,31727878156,413697,274433,135173,135169,483338,413697,204801,270337,65541,65537,65537,51511302,204805,274433,135169,200705,266241] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (ce w c12)))))))))))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 3765 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3765 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x5_4x3_5x1

namespace D3x5_4x2_5x1
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,5]
def bound : Nat := 1215
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [8] [413728,274434,204804,106111005,413709,204802,204801,204801,274439,204804,413710,274435,413706,204802,204802,270339,274437,106110977,413697,135173,200708,200725,204801,106041345,200715,204801,204801,70389779,70389774,70389761,70389778,204811,27182370827,27182370824,27182370817,27182370841,27182370829,27182370823,204803,204801,204850,204817,204802,204810,204801,413702,135171,135169,135169,200706,200705,200705,70389763,413697,204803,204801,413710,413698,204804,413711,204802,204802,413700,274433,135172,135169,413714,274455,413703,135170,135169,135170,69406724,69406731,106041346,413700,204801,270337,135172,135169,200708,65545,131077,196612,196611,196610,204828,204853,204801,204822,204802,204803,131076,135169,105971713,196610,27164475420,105971745,204803,204801,105971723,105971727,204804,204802,105971713,131075,135169,135169,196610,204852,204852,204801,204814,204802,204803,135173,70320129,70320172,135177,27182301185,27182301248,135170,135170,135169,135265,135169,135197,135169,135170,135186,135169,135169,204812,135173,204834,204820,135171,135171,204810,204809,135172,135170,200708,204809,135175,135169,200708,413697,65540,65537,65537,131075,131073,131073,18019909635,413697,204805,413698,70320130,413697,135170,70320129,413712,413698,413701,135172,135169,413707,413706,135170,135169,135170,413700,204801,135173,262162,413698,204809,413703,204804,135173,135171,413703,135172,135169] = 33554432 := by decide +kernel
theorem c1 : K 33554432 [9,5,3] [274433,65541,65537,131076,131073,413705,131074,131073,135170,413706,52494338,135173,196612,196610,413697,413713,52494340,135171,135170,196610,196611,70389763,413724,274433,135172,135169,65544,65537,65538,131074,131073,131074,131078,131073,135169,105971713,52494338,52494338,135171,135170,70389766,135178,135169,70389764,274438,135172,135169,413700,204801,270337,65540,65537,65537,51511301,274436,135169,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (ce w c1))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1215 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1215 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x5_4x2_5x1

namespace D3x5_4x2_7x1
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,7]
def bound : Nat := 1568
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [413729,204805,106110997,413698,274434,204804,413708,413698,413698,135173,200708,200717,204801,106041345,70389777,204822,27182370827,204823,413707,274434,135172,135169,413707,413701,413698,204801,270337,65545,131077,196612,196611,204820,204825,131079,135169,105971713,27164475415,105971721,204805,105971714,135174,70320129,135182,27182301185,27182301201,135173,135169,204814,135173,413718,274434,65541,65537,131076,131073,413703,413698,52494338,135173,196612,413698,413706,413701,274433,413701,204801,270337,135172,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1568 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1568 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x5_4x2_7x1

namespace D3x5_4x1_5x1_6x1
def cls : Cls := mkCls 8 [3,3,3,3,3,4,5,6]
def bound : Nat := 1782
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [274477,274434,204804,204852,204801,204814,204801,204801,274434,204804,274446,274438,204803,204802,204806,204801,135175,200708,200724,204801,200714,204801,204801,70389781,70389774,70389761,70389778,204806,204856,204801,204821,204812,204802,204806,204801,135174,135169,200707,200705,200710,200705,204801,70389763,204804,266243,204811,204801,204815,204808,204802,204806,204801,135172,135169,135169,70389763,70389761,204805,274444,135172,135169,135204,135169,135170,135174,135169,135169,204803,270337,135172,135169,65545,131077,196612,196611,196610,204827,204834,204801,204812,204802,204803,131076,135169,196611,196610,204850,204815,204801,204813,204802,204803,131075,135169,135169,204836,204820,135176,70320129,135201,135170,135242,135170,135169,135191,135169,135188,135169,135170,135174,135169,135169,204803,135173,204818,204807,135171,135171,135177,135170,135177,135169,65544,65537,131076,131073,196611,18019909634,204804,204810,131076,131073,135169,18019909635,204804,204811,70320133,135171,70320129,135181,135170,135169,135186,135169,135179,135169,135170,135174,135169,135169,204802,135173,135184,135171,135177,135170,135175,135169,65542,65537,65537,70320131,70320129,135173,135169,204815,135173,274456,65541,65537,131076,131073,131080,131073,135170,131078,131073,135169,52494339,135173,196612,135183,135170,70389766,135178,135169,70389763,274436,135172,135169,65541,65537,65538,52494341,52494338,274436,65543,65537,65537,52494340,52494337,274435,204804,270337,65540,65537,65537,135172,200705,266241] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1782 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1782 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x5_4x1_5x1_6x1

namespace D3x4_4x4
def cls : Cls := mkCls 8 [3,3,3,3,4,4,4,4]
def bound : Nat := 1280
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [413721,479233,204804,106110989,483334,413697,479233,483340,413706,479233,204804,413703,123936787,413697,483329,413697,135173,88145921,200707,204801,106041345,123936778,106041345,483329,483344,88145921,483342,204804,22601072663,483367,88145921,204803,204801,483338,413700,479233,135173,483355,483367,483343,483354,413697,479233,135172,135169,413720,123867157,123867152,413707,483329,413697,204801,135173,413722,204804,483339,413697,135172,135169,200708,344070,409601,475137,65542,131077,483337,344065,131088,135170,105971713,105971739,483329,344065,131075,135169,135169,31511871489,483371,344065,52494339,344065,483344,483335,344078,135173,123867174,27164475405,88215553,31512002562,27164475394,31763599361,27164475402,27164475401,27164475394,27164475401,27164475399,27164475434,483339,344065,135172,135169,483348,8067074818049,483329,344065,8067074818049,344095,483329,483342,8067074818050,8067074818051,344065,135173,344075,483329,135171,135170,344082,413697,479233,344065,409601,204801,65541,65537,413711,344065,123797518,344078,413702,344065,483329,413697,344065,135169,200705,65541,65537,131077] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1280 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1280 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x4_4x4

namespace D3x4_4x5
def cls : Cls := mkCls 9 [3,3,3,3,4,4,4,4,4]
def bound : Nat := 4032
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [64,130,262,2104] [483352,548865,344065,483339,344066,552961,483329,204805,552973,552986,552983,552991,483329,548865,344065,204804,204801,483336,344066,344065,344075,8067073835013,483332,344076,141762568,141762576,344067,483335,552961,483329,552980,552968,344073,344083,552968,483329,548865,204805,483350,483340,88285186,483329,36327071766,36327071753,483335,483339,483349,483343,552961,483329,344065,204804,204801,552979,483329,548865,483342,552961,483329,135174,105971713,200708,204801,123867137,105971733,123867149,123867156,105971721,123867137,552961,204805,88215553,105971713,88215565,552968,105971713,88215555,204809,31763599361,31763599372,31763599361,27164475398,31763599364,27164475394,31763599364,9304293834783,31763599382,552961,105971713,204803,204801,204801,610070998528688130,552980,105971713,105971736,552968,552988,105971713,204805,553167,105971713,204804,204801,105971744,105971719,105971729,552967,552985,552978,105971713,204805,105971727,105971721,141762576,105971713,141762574,105971784,552961,204803,204802,552977,552980,552988,552979,27164475393,552970,105971716,483329,548865] = 1912602624 := by decide +kernel
theorem c1 : K 1912602624 [2105] [344065,135173,135169,31511871489,483329,344085,344065,123936778,344066,344065,344086,344073,344065,8067074818069,344174,344079,344074,344065,344088,483335,204804,204801,483346,344066,8067074818050,483388,344065,483352,344066,344065,483345,344067,8067074818053,483330,31511871490,204803,204802,123936821,123936779,31511871499,31763669025,31763669000,31763668993,31763669017,31511871493,31763668997,31511871490,31763668994,31511871489,483329,344065,31511871489,552961,483329] = 1946157056 := by decide +kernel
theorem c2 : K 1946157056 [1053,527,33,17,144,290,582] [135174,552975,344084,123867155,123867147,344070,552961,553066,552982,552989,552996,552979,344065,344090,344074,344065,552966,552988,344067,552969,552979,552989,344065,483329,548865,135172,135170,483358,483352,483343,483340,141692951,141692943,141692968,141692957,483329,483345,88215554,483329,88215577,88215562,88215553,483334,483339,483343,483340,88215553,36327002164,36327002147,36327002122,36327002119,36327002181,483329,483344,483343,483340,483395,483346,483333,483355,483337,483348,552961,483329,344065,135172,135169,135169,483351,344066,344065,483348,552961,483329,483343,548865,552965,483329,344065,204801,135174,483351,483339,344071,204805,141692929,141692960,344065,483329,204805,483346,483358,88285186,483329,344071,552961,483329,135172,135170,200709,483358,548865,483339,548865,204805,88215553,344065,413697,479233,544769,344065,409601,475137,65537,131078,552991,413697,552983,344065,409601,131075,135171,123797505,123797537,106041346,123797534,344065,123797538,344066,344065,552967,413697,131075,135170,135169,36093100033,88215554,36093100034,413697,344065,409601] = 9529458688 := by decide +kernel
theorem c3 : K 9529458688 [583,73,37,19] [552987,413697,344075,409601,52494341,344110,344085,344074,344065,552966,413697,52494340,413697,552975,22601072648,552988,22601072643,552969,413697,344065,409601,413727,344065,552961,52494341,552992,344065,413697,344065,135174,31727878156,344102,344091,344069,344065,31727878154,31727878145,141692929,141692946,344078,141692957,344067,141692937,31727878149,106041345,36093231106,106041353,8131499327493,8131499327489,106041346,106041356,106041353,106041361,106041393,31727878147,36344827905,31727878164,8131499327491,36344827905,8131499327531,8131499327496,8131499327489,36344827908,31727878148,31727878146,31727878163,31727878145,8131499327491,8131499327530,8131499327496,8131499327489,8131499327492,9170863718435,9170863718428,344069,31727878148,344065,610351369698803715,344114,31727878149,344108,31727878150,31727878157,344088,31727878149,31727878162,8131499327533,8131499327489,344071,552961,413697,135173,135169,552980,9239869325319,552961,413697,9239869325313,413721,121831437,413698,121831426,552961,605548620767363074,413697,88215554,9239869325315,88215553,9239869325315,413697,413717,413717,413719,413713,413725,552962,552988,9239869325314,9239869325315,552992,552973,413697,9239869325317,552985,413697,9239869325313,344065,409601,135174,413747,344065,552961,135171,135171,553004,344065,413697,344065,483329,548865,413697,479233,344065,409601] = 17179869184 := by decide +kernel
theorem c4 : K 17179869184 [5,3] [204801,65542,65537,483357,413697,344065,204805,413720,344065,483329,413697,344065,51511326,413720,344065,141623297,204805,9308856254466,141623317,344065,413697,344065,483350,413697,344065,552961,483329,413697,344065,135169,200705,65542,65537,131078] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (ce w c4)))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 4032 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((4032 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x4_4x5

namespace D3x4_4x4_6x1
def cls : Cls := mkCls 9 [3,3,3,3,4,4,4,4,6]
def bound : Nat := 6000
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [64,130,262,4208] [483351,344068,483348,344066,344073,483329,204805,88285219,483495,204803,204801,204801,88285189,483329,483357,483348,344065,204804,204801,483352,344066,344065,483345,344067,8067073835013,483330,344080,344075,344065,344086,344069,483331,204802,204801,204802,344071,123936796,123936782,123936770,483329,344116,344087,344075,344065,483329,204804,204801,483345,344065,483346,204806,483349,483345,483363,88285186,483329,483375,483343,483351,483339,204803,204802,88285202,88285193,483393,344065,204804,204801,483348,483341,483330] = 1895825408 := by decide +kernel
theorem c1 : K 1895825408 [8418] [135173,105971713,200708,204801,123867137,105971739,105971724,123867155,123867158,105971719,123867137,200707,204801,204801,105971724,105971779,105971724,204811,88215553,105971713,88215569,88215563,88215553,105971713,88215555,204805,31763599361,27164475412,31763599371,31763599368,31763599361,27164475396,31763599364,27164475394,31763599362,31763599438,204802,204802,204801,27164475412,27164475405,105971752,204803,204801,204801,105971738,105971746,105971740,105971727,105971726,105971767,204805,27164475429,205067,204801,27164475398,105971848,204804,204801,105971746,105971723,105971740,105971760,204805,105971743,105971729,105971733,105971804,204802,204803,105971721,105971749,204803,204802,27164475460,105971715] = 1904214016 := by decide +kernel
theorem c2 : K 1904214016 [8419] [483329,135172,135169,135169,200707,200705,200705,22601207811,483329,483348,483331,88215554,483329,204802,88215553,483342,483342,483330,483330,204804,204801,8067073835010,483363,204802,204801,204802,483332,483507,204804,204801,483343,483347,483331,204808,483352,483344,483351,483339,483363,483345,483335,204804,204802,483375,204805,483344,483345,483348,483362,483348,483341,483330,204802,204803,483335,204804,204801] = 1912602624 := by decide +kernel
theorem c3 : K 1912602624 [2105] [344065,135173,135169,31511871489,483329,344090,344078,344065,123936801,344066,344065,344088,344075,344065,8067074818104,8067074818053,344182,344083,344078,344065,344082,483331,204804,204801,483344,8067074818051,483363,344065,483348,483341,483330,31511871490,204803,204802,123936805,123936775,31511871491,31763669021,31511871507,483329,344065,31511871489,135171,135169,135170,200706,200705,200706,200710,200705,204801,123867137,344082,344092,344075,344065,344073,344165,344078,204823,344093,344066,344082,344205,344086,204825,204801,344105,204808,88285294,88285198,88285185,88285202,204917,204802,88285190,204810,204801,88285188,344070,204804,204801,483332] = 1946157056 := by decide +kernel
theorem c4 : K 1946157056 [4212] [135172,344108,123867162,123867151,344068,344101,344401,344098,344078,344065,344082,344102,344108,483329,135170,135171,135169,483341,344068,483348,483343,483345,483357,483356,344065,483361,483331,344068] = 1962934272 := by decide +kernel
theorem c5 : K 1962934272 [4213,2107,527] [135172,135170,483351,483350,483358,483345,483338,483432,483363,88215554,483329,88215585,88215566,88215553,483330,483343,483345,483338,88215553,483537,483348,483345,483338,483365,483344,483333,483346,483336,135170,135170,135170,123867183,123867138,88215562,88215574,88215568,31763599402,31763599364,31763599364,483382,344065,135172,135169,135169,483349,483336,483330,344068,204801,135174,483363,483343,344071,204805,344102,483329,204805,483344,483356,344066,135170,135172,200709,344071,204805,123867137,344068,204805,344072,483329,135172,135170,200709,204812,88215553,344065] = 2147483648 := by decide +kernel
theorem c6 : K 2147483648 [33,17,144,290,582] [413697,479233,65541,65537,65537,131076,131073,131073,22583312387,483329,413698,479233,413722,413713,413714,483329,413698,479233,204805,483349,413698,479233,483330,413697,483330,413697,88145922,483329,135171,88145921,106041346,483330,88145938,123936789,88145962,483332,204806,483345,483335,483331,483349,483341,483330,483330,483333,88145921,413700,479233,135174,413735,413707,123867170,123867151,123867153,123867165,413724,413722,413721,413713,413718,413753,413720,413711,413715,413757,483329,135170,135171,135169,106041347,483330,483362,483331,483337,413700,479233,135173,135169,483349,413706,479233,413717,483331,413697,483345,413697,413722,413702,483333,413697,135170,135169,135171,413700,483329,413697,204801,135174,483350,413698,483347,413697,413713,479233,204806,413700,483333,413697,204805,135174,135172,413700,483333,413697,135173,135169,344069,409601,475137,65537,131078,413743,344088,409601,131075,135171,123797505,123797539,106041346,123797528,344065,123797536,131075,135171,135169,106041352,344078,413705,131075,135170,135169,88215561,413704,344065,409601] = 9529458688 := by decide +kernel
theorem c7 : K 9529458688 [9328] [413725,344079,409601,52494341,27164475432,344100,344093,344078,344065,52494341,52494337,27164475398,344081,344083,413706,52494340,413697,22601072659,22601072669,413702,344065,409601,413735,344065,52494341,413709,344065,52494341,344095,413697,344065] = 9537847296 := by decide +kernel
theorem c8 : K 9537847296 [9329] [135174,31727878163,122880026,344099,344103,344069,344065,31727878150,31727878145,344116,344094,31727878154,106041345,106041359,106041365,8131499327504,8131499327489,106041346,106041358,106041361,106041419,31727878147,31727878146,31727878171,8131499327491,8131499327554,31727878188,31727878146,31727878159,31727878145,8131499327491,8131499327524,8131499327491,344104,31727878148,344065,31727878160,31727878152,344138,31727878149,344102,31727878150,31727878155,344084,31727878149,31727878160,344104,135173,135169,344098,106041349,106041367,106041357,106041363,123928595,344136,344088,123928612,344108,344126,344083,344087,344099] = 9546235904 := by decide +kernel
theorem c9 : K 9546235904 [4665,2333,1167,73,37,19,5,3] [413697,135173,135169,123928600,413698,413719,413707,88215554,88215586,123928583,31781486596,88215556,413700,413725,413733,413713,413734,413734,413718,413712,344069,409601,135174,413751,344065,135170,135172,413710,344065,135171,135171,344080,413697,344065,483329,65539,65539,65537,131074,131075,131073,27146715139,483330,344065,105971717,131074,135170,105971713,88215557,105971716,483329,344065,131076,135169,135169,31511871489,52494340,483329,135173,135169,6954123657219,483330,344065,483352,344068,483330,344068,27164475394,135172,135170,88215558,483381,344065,135173,135169,483365,483331,344068,483330,344068,135174,483357,344073,135170,135172,344071,483329,135172,135170,344072,413697,479233,344065,409601,204801,65542,65537,483366,413697,344065,204805,413720,344065,483329,413697,344065,51511328,413720,344065,204805,413700,344065,204805,344070,413697,344065,483339,413697,344065,65538,65537,65540,51511302,413700,344065,51511308,123797506,344068,413702,344065,483329,413697,344065,135169,200705,65542,65537,131078] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (ce w c9))))))))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 6000 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6000 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x4_4x4_6x1

namespace D3x4_4x2_5x2
def cls : Cls := mkCls 8 [3,3,3,3,4,4,5,5]
def bound : Nat := 2025
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [8] [483358,204804,483343,483347,204803,204801,483343,483345,483359,204804,123936797,483341,204803,204801,135179,88145921,200707,204801,123936787,483332,483351,88145921,483344,204804,483389,88145921,204803,204801,135178,135169,200707,200705,200712,200705,204801,123867137,204880,204820,204801,204838,204814,204802,204820,204801,483330,135173,483357,483368,483342,135189,135170,483412,135172,135169,123867166,483363,135171,135169,135169,204810,135173,204828,483331,135171,135170,204809,135174,135169,200708,344067,65541,65537,131076,131073,196611,196609,344100,204805,344079,131076,131073,135169,123797505,123797526,123797517,344065,204810,123797519,344065,204803,204801,135174,344095,344120,344081,135171,135170,135203,135170,135169,88215569,88215570,344074,135171,135169,135169,204802,135173,344081,344066,135170,135171,200708,344068,204804,344068,135171,135170,344068,483329] = 33554432 := by decide +kernel
theorem c1 : K 33554432 [9,5,3] [65542,131077,483337,344065,131088,135170,483357,344065,131075,135169,135169,483383,344065,52494339,344065,483346,344078,135173,123867163,88215580,31763599392,483413,344065,135172,135169,344082,344082,483329,344074,135173,344075,483329,135171,135170,344074,65540,65538,131075,131074,131084,131074,135169,123797505,123797511,131081,135169,88145921,131075,135169,31763529729,131080,135169,135169,52494340,135173,52494351,135196,135169,31727878160,31727878159,31727878162,31727878145,31727878166,135175,196613,22601072652,135194,135170,196611,8131499327501,196614,8131499327488,8131499327489,8131499327529,8131499327496,8131499327490,135172,135169,135188,135178,135171,135182,135170,135175,135169,483331,344065,65540,65537,65537,131075,131073,131073,52494339,344065,135172,135169,344071,135173,344073,483329,135171,135170,344068,204801,65541,65537,344077,123797516,344070,344086,483329,65539,65537,65538,51511301,51511308,88145922,344068,135169,200705,65541,65537,131077] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (ce w c1))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 2025 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2025 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x4_4x2_5x2

namespace D3x4_4x2_6x1
def cls : Cls := mkCls 7 [3,3,3,3,4,4,6]
def bound : Nat := 585
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [344100,135173,88215569,344066,204802,135172,344071,344066,65541,131076,131080,135169,88145921,135194,135193,344071,204802,65540,65537,344073,344066,135169,200705] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 585 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((585 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x4_4x2_6x1

namespace D3x3_4x5_5x1
def cls : Cls := mkCls 9 [3,3,3,4,4,4,4,4,5]
def bound : Nat := 6776
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [64,130,262,4208] [344081,274436,344069,483329,274434,274433,274460,274448,274433,274452,274433,274433,483329,274452,483340,274434,274433,344065,483355,344073,344078,344073,344065,344082,344073,483335,483342,344066,483345,344067,483333,344085,344073,344086,344085,344066,344089,344071,344071,344081,483329,274433,339969,483353,344066,274436,124006429,483341,274434,274433,274433,344071,274436,483342,344067,483338,274434,274434,339971,344069,124006401,483329] = 1895825408 := by decide +kernel
theorem c1 : K 1895825408 [8418] [135173,105971713,123867177,105971721,123867137,274434,274433,274433,105971746,274435,274433,274449,274433,274433,105971725,88215564,105971713,88215565,88215561,88215553,105971713,88215555,88215565,105971719,88215555,31763599408,31763599440,31763599410,31763599368,105971904,105971731,105971802,105971728,105971741,105971753,274438,105971756,274435,274433,105971719,105971729,274440,274433,274433,105971743,105971727,274436,27182301207,274473,274433,27182301189,105971740,274435,274433,105971723,105971738,274435,274433,105971724,274452,274433,274433,105971724,274446,27182301212,274462,274433,27182301186,105971721,274435,274433,274484,274481,274433,274456,274433,274433,274510,274485,274433,274471,274488,274434,274455,274433,105971720] = 1904214016 := by decide +kernel
theorem c2 : K 1904214016 [8419] [483329,135172,135169,135169,274452,483338,274434,274433,88215554,483329,88215563,88215561,88215569,483329,483370,483351,483348,483341,483404,483345,483350,483484,274433,483354,274439,124006429,483341,274434,274433,274433,483403,274435,274433,483341,483339,274436,483342,483346,274434,274434,124006419,483329,274451,274450,274433,274452,274433,274433,274466,274473,274433,274447,274473,274434,274437,274433,483331,483357,274442,483350,274434,274433,274433,124006427,483378,274435,274433,483342,483330,274436,483343,274434,274434,483332] = 1912602624 := by decide +kernel
theorem c3 : K 1912602624 [2105,1053] [344065,135173,135169,31511871489,483329,70389762,31511871490,31511871679,31511871533,31511871521,31511871493,31511871500,31511871570,31511871489,483329,344065,31511871489,135171,135169,135170,344099,344078,344095,344069,123867183,123867158,344065,344090,344069,123867145,123867151,123867138,70389765,70389762,70389788,70389771,70389761,70389776,70389761,70389761,70389796,70389827,70389761,70389775,70389773,70389762,70389765,70389761,31745773619,31745773592,31745773580,31745773574,31745773570,31745773569,31745773595,31745773631,31745773572,31745773616,31745773569,31745773590,31745773589,31745773570,31745773574,31745773570,31745773570,344065,344087,344075,344065,344086,344069,344219,344085,483371,274433,339969,135172,135169,135169,344088,124006401,344072,344065,344082,483331,274435,274433,483341,483330,274436,483335,274434,274434,483332,344065,274436] = 2013265920 := by decide +kernel
theorem c4 : K 2013265920 [4216] [344082,274436,344069,274437,274433,339971,339977,344065,274434,274433,274433,344078,274436,344074,31745773569,344071,344065,123867137,274434,274433,274433,339970,344074,274436,344069,274441,274433,339971,339970,274434,274433,274433,274495,274467,274433,274468,274433,274433,274476,274449,274433,274467,274433,274433,274486,274481,274433,274456,274433,274433,344071,344131,344078,344078,344065,344082,344096,344074,344065,344089,344076,344083,344075,344065,344086,344069,274435,339969,483329,135173,135169,344073,274436,344069,483329,274434,274433,483368,274439,124006429,483341,274434,274433,274433,274464,274450,274433,274452,274433,274433,483329,344065,483357,344071,344082,344075,344065,344086,344069,483331,483340,483342,483330,274433,339969] = 2030043136 := by decide +kernel
theorem c5 : K 2030043136 [16868] [135172,483360,483349,483343,274436,483348,274434,274433,274433,274524,274453,274433,274452,274433,274433,483333,483345,483349,483343,88215553,88215567,88215562,88215553,88215576,483335,483350,88215554,483329,483345,88215555,483338,483720,483354,483339,483362,483337,483345,483346,483393,483350,483339,483343,274433,483368,483337,274439,124006423,483346,274434,274433,274433,483339,483403,274435,274433,483345,483348,274436,483342,274434,274434,124006415,483329] = 2034237440 := by decide +kernel
theorem c6 : K 2034237440 [16869,8435,2109,1055,66,134] [135172,135170,274467,274443,274433,274448,274433,274433,123867177,274442,123867158,274434,274433,274433,88215556,88215577,88215561,88215568,88215571,88215563,88215553,88215574,88215557,88215561,31763599421,31763599440,274745,274487,274467,274433,274464,274433,274433,274490,274499,274433,274455,274460,274434,274438,274433,483331,344065,135173,135169,483357,483339,483343,344065,344085,483335,483342,483330,70389765,483348,483351,483339,70389764,483346,70389762,70389761,483329,31745773596,483374,70389763,483329,483341,483330,70389764,483335,70389762,70389762,483332,344065,274433,339969,413696,479232] = 3758096384 := by decide +kernel
theorem c7 : K 3758096384 [540] [65539,65537,65537,131076,131073,131073,413712,479233,22583312387,483329,483375,413698,479233,274433,6894262550531,413715,274435,274433,413719,274438,413723,483331,413697,88145922,483329,135171,88145921,106041346,106041361,88145923,106041345,106041365,483330,70389763,483329,70389774,483338,88145922,70389764,483341,483330,483330,27182370818,27182370841,27182370825,27182370817,27182370853,27182370847,27182370831,483334,88145921,483347,483342,483330,483365,88145922,483344,483330,483333,413697,479233,274433,26930642947,135170,135169,26930642945,413697,483329,413697] = 3892314112 := by decide +kernel
theorem c8 : K 3892314112 [8656] [413732,274435,274433,413708,274452,274433,274433,123867175,274439,31745773597,123867149,274434,274433,274433,274464,274450,274433,274452,274433,274433,413697,413755,274435,274433,274444,274433,274433,413719,413708,413783,413715,413732,413707,413739,413719,413740,413736,413722,413982,274433,413748,274435,274433,413707,274450,274433,274433,413720,274450,106180641,274463,274433,106180611,413700,274435,274433] = 3900702720 := by decide +kernel
theorem c9 : K 3900702720 [8657,4329] [483329,135173,135169,274452,483338,106041347,106041370,274435,274433,483336,483358,483345,483341,483339,483408,483340,483342,483330,483431,483352,483344,483342,483330,483365,274434,483352,274437,124006421,483330,483366,274437,483340,483330,483330,413697,479233] = 3925868544 := by decide +kernel
theorem c10 : K 3925868544 [2165,1083,271,17,9] [135174,413722,483329,483337,413700,479233,483353,483339,413703,479233,483341,413698,483343,413697,413740,413750,413717,413725,413717,483329,413697,27182370853,483329,483337,413700,479233,70389762,413697,479233,483339,413727,413713,483330,70389763,483329,27182370824,483342,413697,479233,413745,413719,413707,413724,413733,413821,413730,483331,413697,483349,483345,483348,413697,479233,483346,413698,479233,413727,483329,483343,413700,479233,135171,135171,413714,413714,413718,123867155,123867150,123867138,123867151,123867165,413698,70389764,413716,70389763,413697,413723,70389766,413724,31745773603,31745773589,31745773572,31745773581,31745773569,31745773618,31745773592,31745773580,413703,413738,413730,413715,413718,483331,413697,274433,135173,135169,413725,483331,413698,479233,483345,413697,483330,413697,344065,409601,475137,274433,339969,405505] = 17179869184 := by decide +kernel
theorem c11 : K 17179869184 [80] [65539,344090,409601,274435,274433,339971,413700,339973,344065,409602,274434,274433,274433,339970,339969,344074,409601,274435,274433,339971,413705,339970,344065,274434,274433,274433,344084,274436,344074,344078,344065,274435,274433,339971,339978,344065,274437,274433,274433,339970,339969,413697,344065,274433,123797525,344070,274436,344075,31745703937,344072,344065,123797510,274434,274433,274433,339970,339969,344086,274436,344074,344078,344065,274435,274433,339971,339978,344065,274437,274433,274433,339970,339969,123797505,123797530,123797539,123797513,274439,31745703959,123797522,274434,274433,274433,123797515,344065,274433,344089,274436,344074,344078,344065,274435,274433,339971,339978,344065,274437,274433,274433,339970,339969,344074,274436,344069,274441,274433,339971,339979,344065,274434,274433,274433,344078,274436,344078,344075,344065,274435,274433,339971,339970,274434,274433,274433,274506,274467,274433,274464,274433,274433,344066,274433,413697,413723,106180645,413732,274435,274433,413716,274438,274433,274433,413776,274435,274433,413707,274450,274433,274433,274501,274484,274433,274446,274433,274433,413698,413726,413707,413792,413717,413723,413735,274435,344065,409601,274433,339969] = 18253611008 := by decide +kernel
theorem c12 : K 18253611008 [81,41,21,11,3] [483329,65538,65540,65537,344083,274436,344078,124006401,344069,344065,483329,274434,274433,274433,344075,274436,344069,274439,274433,339971,483331,483364,274437,124006421,483330,344066,274433,105971714,105971786,274435,274433,105971723,274450,274433,274433,105971740,274435,274433,274493,274458,274433,105971722,105971732,105971763,105971746,274436,483329,344065,483354,483351,483339,344065,31511871489,483329,483346,483341,483330,344104,344078,344103,483351,31511871490,344065,483363,483368,344066,31511871489,483329,274433,339969,413697,479233,344065,409601,274433,339969,135169,65543,483353,413698,344068,409601,475137,274434,274433,274433,339970,339969,405506,413720,344065,409601,274435,274433,339971,339976,344065,409602,274435,274433,274433,339970,339969,483330,413697,344065,274433,135174,344083,409601,274435,274433,339971,413704,339971,344065,274435,274433,274433,123867156,344068,274436,344079,31745773569,344072,344065,123867138,274434,274433,274433,413698,344065,274433,483329,413697,344065,274433,65538,65541,131078,344074,409601,274435,274433,339971,344092,274436,344074,274444,274433,339971,413703,344065,274433,135174,123797505,123797526,123797533,106041346,123797505,344066,274433,413697,344065,274433,483329,413697,344065,274433] = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (ce w c12)))))))))))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 6776 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6776 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x3_4x5_5x1

namespace D3x3_4x4_5x1
def cls : Cls := mkCls 8 [3,3,3,4,4,4,4,5]
def bound : Nat := 2112
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [4] [413733,274440,413730,274434,274433,274456,274443,274433,413697,135173,88145921,88145936,106041345,88145947,70389763,88145929,70389762,70389761,27182370859,27182370824,27182370817,88145967,88145943,88145931,413713,135171,135169,135169,70389772,413697,413712,413712,413719,413707,413731,274433,135172,135169,26930642945,413697,135170,135169,135170,274444,106041381,106041357,106041346,413697,274527,274461,274446,274433,413698,135172,135169,413717,413711,274433,413724,135174,413714,413718,413726,70389762,413697,413761,413711,413713,413706,135171,135170,106041371,70389763,70389777,27182370862,413737,274433,135172,135169,413712,413704,344065,409601,65540,65537,65537,131075,131073,131073,18019909635,413697,344066,409601,70320130,413697,135170,70320129,88215554,413698,344065,409601,106041380,344079,344097,344081,344086,344121,413697,135172,135169,88215555,413698,413725,413699,344068,409601,135173,413712,344074,409601,344085,413699,344065,135170,135171,344068,413697,344065,274433,339969,405505] = 67108864 := by decide +kernel
theorem c1 : K 67108864 [5,3] [65542,344103,274433,105971744,105971727,274439,274487,344065,344090,344101,344081,274445,339969,413697,65538,65539,65537,413713,274436,88145922,88145946,413701,274433,413728,413699,26930642946,274433,344065,409601,274433,339969,135169,65542,413728,344065,274433,135173,344088,274433,413697,344065,274433,65538,65540,131077,344068,274433,135173,105971713,274436,344065,274433,413697,344065,274433] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (ce w c1))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 2112 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2112 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x3_4x4_5x1

namespace D3x3_4x4_7x1
def cls : Cls := mkCls 8 [3,3,3,4,4,4,4,7]
def bound : Nat := 2800
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [413733,274434,413724,413699,135173,88145921,106041360,88145932,70389763,27182370862,88145924,413699,274434,135172,135169,26930642945,413697,413698,274483,413700,135174,413712,413698,413724,413699,413701,274433,344068,409601,274434,339969,405505,65542,344086,274433,105971733,274436,344066,274435,339969,413697,344066,409601,274433,339969,135169,65542,413719,344065,274433,413698,344065,274433,413698,344065,274433] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 2800 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2800 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x3_4x4_7x1

namespace D3x3_4x3_5x1
def cls : Cls := mkCls 7 [3,3,3,4,4,4,5]
def bound : Nat := 657
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [344087,135178,70320129,88215562,70320130,344079,135170,135169,135169,344096,344079,135172,344084,135170,135170,344068,274433,339969,65539,65537,65537,274457,344067,274434,339969,65541,274457,274449,344065,65538,65538,65537,70320131,344066,274433,339969,135169,65541,344074,274433,65538,65539,274436,344065,274433] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 657 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((657 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x3_4x3_5x1

namespace D3x3_4x3_5x1_6x1
def cls : Cls := mkCls 8 [3,3,3,4,4,4,5,6]
def bound : Nat := 3096
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [16] [274498,274471,274437,274433,274461,274462,135174,88145921,88145935,88145956,70389763,88145928,70389763,70389761,88146022,88145939,135179,135169,70389782,70389783,135289,135169,135169,70389763,70389761,274476,135172,135169,274449,274456,135202,135169,135170,135174,135169,135169,274540,274461,135176,274490,135197,135169,274456,135176,70389828,135256,135170,70389766,135178,135169,70389764,274438,135172,135169] = 16777216 := by decide +kernel
theorem c1 : K 16777216 [17,9,5,3] [344065,65541,65537,131076,131073,18019909642,344084,131076,131073,135169,18019909635,344085,70320132,135171,70320129,135193,135170,135169,88215555,344068,135171,135169,135169,344094,344099,344090,344089,344101,135173,135223,135169,88215555,344100,135172,135169,344071,135173,344082,344067,135170,135171,344068,135171,135170,344068,65540,65537,65537,70320131,70320129,344066,344112,344083,344080,135173,344123,135175,344082,344069,344068,274433,339969,65540,65537,65537,344089,274435,344093,274435,339969,135173,274439,344068,274435,339969,65542,344109,274433,274490,274457,344065,344088,274437,339969,65539,65539,274451,274453,88145943,274478,274444,65538,65539,65537,88145923,274436,344068,65539,65538,65537,70320132,344067,274433,339969,135169,65542,344087,274433,135173,344068,274433,135173,274436,344065,274433,65538,65540,344068,274433,65539,65539,274438,344065,274433] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (ce w c1))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 3096 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3096 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x3_4x3_5x1_6x1

namespace D3x3_4x2_5x1_6x1
def cls : Cls := mkCls 7 [3,3,3,4,4,5,6]
def bound : Nat := 960
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [135202,70320129,135183,135169,135201,274440,65540,65537,274452,274436,65543,274445,65541,65538,274440,135171,65541,274438,274436] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 960 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((960 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x3_4x2_5x1_6x1

namespace D3x2_4x4
def cls : Cls := mkCls 6 [3,3,4,4,4,4]
def bound : Nat := 225
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [274449,339969,204801,270337,335873,274448,339969,204801,270337] = 32768 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 225 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((225 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x2_4x4

namespace D3x2_4x8
def cls : Cls := mkCls 10 [3,3,4,4,4,4,4,4,4,4]
def bound : Nat := 22232
def exc : List Nat := [484102023840,487830446496,487838831008,496126237984,496219458928,17801678596748]
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [128,258,518,16608,66436,132874,531500] [274460,106110977,274438,274433,552965,618497,344065,274437,344075,344065,552961,618497,274436,274433,339973,344066,552970,622593,552961,413697,204805,204801,270340,270337,270343,270337,274433,141762561,622608,88285186,274437,88285199,88285185,274445,274433,335876,106180612,36327071758,36327071746,36327071756,36327071746,622601,413697,274436,274433,413707,413718,413705,622604,274435,274433,274433,622607,552971,618497,344065,409601,204804,204801,204801,87302149,344069,344066,552976,413697,344068,87302155,344068,87302146,159588368,344067,344065,10481686552578,413697,344068,552971,622593,552961,274433,339969,405505,204804,204801,204801,270340,270337,335876,123797533,274439,123797512,274435,274433,274433,622599,344065,274437,123797510,344067,344065,274444,274434,339973,344072,10477106167809,344076,344065,622593,123797505,274435,274433,274433,339971,204806,270341,270347,274433,31727878145,270341,274433,274433,622610,88285208,88285185,274437,8131499327504,8131499327488,8131499327489,274445,274433,622651,274437,274465,274434,622649,274436,274433,622656,274435,274433,274433,622607,123797515,204804,204801,204801,270339,270337,270337,270353,270337,270337,274433,159588353,88285186,88285185,274436,274433,335876,88285193,8131499327490,123797513,88285187,274435,274433,274433,335874,123797514,40890474509,40890474510,123797515,40890474499,274437,123797532,123797531,274435,274434,274516,274434,274433,31745703955,31745703960,123797537,274435,274433,274433,622611] = 484056236032 := by decide +kernel
theorem c1 : K 484056236032 [531501,265751,33219,16610,132888] [344065,204805,204801,123797515,344067,344065,344083,123797516,344076,344065,344076,344066,344078,344065,344082,344079,344084,622608,123797505,87302152,87302145,344079,622621,123797505,344067,344065,123797539,622593,344068,622613,123797511,204803,204801,204802,87302149,344069,344075,344066,344087,344065,344072,344087,344074,87302163,344068,159588359,344068,8131247669250,159588373,344067,344065,159588380,344068,344078,159588364,87302156,40889491460,8131499327490,31727878165,344067,344065,344078,31727878162,344068,8131499327501,31727878151,87302148,87302147,87302146,40889491478,10477088342038,344067,344065,10477088342066,344068,10477088342048,87302149,87302147,87302145,40889491458,40889491457,344068,8131247669249,344072,2682143526420481,344076,344065,344107,344108,344080,622603,123797505,204803,204801,204801,204801,87302148,87302145,344067,123797517,159727632,123797522,622593,344068,123797512,274433,339969,204805,204801,270341,344072,123797513,344068,31763529743,123797508,270338,274435,159588353,344068,159588376,123797505,270339,274434,339972,344090,31745703937,123797505,622593,204803,204801,204802,270339,270338,335876,344078,622603,270343,274433,31727878145,123797505,552961,618497,413696] = 487747223552 := by decide +kernel
theorem c2 : K 487747223552 [531556,2126228] [552984,274441,106110977,552964,274451,274433,9239869325313,9239869325313,552975,274434,274433,274433,274433,552986,552970,552989,274437,553019,274435,274433,274433,552985,552982,552982,274437,553051,274434,274434,274433,552995,553005,274436,274433,552984,274434,274433,274434,141832233,552961,413697,36093100033,552961,204803,204801,204801,204801,270338,270337,270337,270337,553007,413711,413706,552967,9239887151111,413716,552971,274437,141832207,36093100055,36344967177,36344967178,36093100044,36093100069,36093100033,552961,274435,274433,274433,106180614,552961,9239887151126,552980,413697,36093100033,552961,204804,552971,552977,413697,552968,413698,413702,552967,553104,552974,552976,552984,552969,552977,552990,552977,552988,413697,552969,552966,413698,413702,552967,9239869325314,9239869325343,552964,413697,9239869325313,413713,413712,413702,413705,413703,413711,413826,413718,413705,552977] = 487831109632 := by decide +kernel
theorem c3 : K 487831109632 [2126229,1063115] [204804,204802,36093100052,36093100044,36093100064,36093100036,141762568,141762569,141762577,141762600,141762568,36093100273,36344897544,36344897552,36344897546,36093100039,36093100063,8144652664860,36344897546,36093100033,36093100439,36093100033,552961,204802,204802,204801,204801,552981,552984,552978,552988,552991,552975,106110984,552961,106110988,106110991,552961,552991,552988,552991,106110977,552981,106110979,552965,9239869325325,9239869325441,9239869325355,9239869325342,9239869325335,9239869325314,552961,413697,36093100033,552961] = 487881441280 := by decide +kernel
theorem c4 : K 487881441280 [265779,66445,33223,8306,16614] [274433,204806,413749,413707,413697,413707,274444,141762561,141762569,413698,141762584,413697,141762568,413698,413697,413707,141762570,274436,274433,413705,413774,413710,413705,413697,413714,413705,274443,9239869325314,9239869325349,9239869325343,9239869325322,9239869325319,274435,274434,106180663,106180615,106180620,274571,274433,106180649,106180627,106180610,106180626,106180622,413775,274436,274433,413719,552971,204802,204803,204801,270340,270337,2365411163176967,552976,413697,552976,413698,552977,413699,552965,9239869325314,274435,274434,141832231,106180617,106180615,106180630,36344967223,36344967176,9239886102574,9239886102553,552962,413697,274436,274433,9239869325313,36093100034,204802,204802,204802,270339,270338,36093100051,36093100074,36093100057,36093100034,270340,274433,141762561,27182505987,9239887151145,9239887151129,141762562,9239887151106,36093100034,274435,36344897537,36093100033,36093100033,552961,413697,36093100033,622593,552961,344064,409600] = 496068722688 := by decide +kernel
theorem c5 : K 496068722688 [265840,2126728] [344089,552961,618497,552982,618497,344068,622593,552961,552996,618497,106110977,106110986,552967,622604,552961,622642,622656,622615,622607,552970,618497,344065,344096,622621,344068,622611,344067,344065,622642,344068,622613,344074,552971,618497,553003,344067,344065,552988,344068,344066,552961,2647998788075537,552964,344076,2647998788075528,2647998788075526,2647998788075525,141901825,552971,344068,622593,552961,413697,204805,204801,413711,622640,413697,622601,413723,141762567,141762594,141762582,413697,141762585,622593,88285186,10343745126401,36327071792,36327071775,36327071745,36327071784,36327071746,36327071747,10343745126417,10343745126410,36327071762,10343745126408,10343745126406,10343745126405,36327071745,36327071759,10343745126405,10343745126405,36327071745,36327071745,36327071758,622593,413697,10343745126401,10343745126401,552961,618497,344065,409601,10343745126401,552961,344086,552965,618497,413697,344068,413702,552967,622593,552961,344083,344071,344065,622603,344091,622621,344068,622611,344067,344065,552970,618497,413697,552973,413698,413702,552967,552998,552975,552988,413697,413706,552970,413724,413705,552977,622593,552961,344065,409601,413715,141901825,622598,622608,413699,552967,618497,344068,552977,622593,552961,413697,344068] = 496219717632 := by decide +kernel
theorem c6 : K 496219717632 [2126729,1063365,531683,132921,66461,33231,2077,1039,65,33,17,9,5,384,770] [204806,344083,344067,622593,344086,622623,344068,622593,344067,141762575,344076,141762561,344066,141762599,344067,344065,141762588,344068,344066,141762561,622593,106110996,622652,106110977,106110991,622604,622611,106110979,36344897574,36344897546,36344897674,36344897546,36344897549,36344897543,36344897604,622593,2647998788075643,2647998788075542,2647998788075530,2647998788075547,2647998788075521,2647998788075528,2647998788075526,2647998788075525,2647998788075523,2647998788075589,622593,622623,622604,622623,622621,622613,622603,622668,622622,622606,344071,175926760242761760772,622593,622620,622608,622603,344074,686632200784904216,622627,344068,622618,344067,344065,2086152641249304,2086152641249291,159727617,2086152641249289,2086152641249300,622599,344068,622612,344071,2647998788075533,552961,618497,413697,10343745126402,622593,552961,344065,409601,10343745126401,274433,339969,405505,204801,270337,335873,483329,548865,614401,413697,479233,544769,344065,409601,475137,274433,339969,405505,204801,270337,335873] = 17798344474624 := by decide +kernel
theorem c7 : K 17798344474624 [49344] [483351,274439,106110977,483333,274435,274433,274433,483337,622602,344065,274437,483334,344067,344065,31512010755,274441,274434,339973,344065,344076,40926195713,344078,344065,622603,483329,274435,274433,274433,339971,339969,413706,479233,204804,204801,204801,270339,270337,270337,413706,413705,483329,270338,270337,270337,274433,159588353,88285186,483329,274436,274433,335876,335873,88285185,106180618,88285189,88285185,40906268674,31763668994,483349,88285187,483329,274441,274433,274433,335874,335873,106180619,106180609,40890474499,106180611,106180623,483329,40890474499,483329,413706,479233,274435,274433,274433,31242657799,10476603121669,413705,483329,622593,344065,409601,475137,204803,204801,204801,204801,87302148,483329,344067,344065,413703,479233,274433,339969,405505,471041] = 17799418216448 := by decide +kernel
theorem c8 : K 17799418216448 [49345,49346] [141623324,344066,344065,274437,106110977,141623300,274443,274433,141623320,274434,274433,274433,274433,344079,274437,344073,344065,344076,344066,344078,344065,141623307,274434,274434,274433,339971,344073,141623310,344066,344066,141623306,274436,274433,339973,344066,141623312,274434,274433,274434,339970,339970,339980,344065,36309106689,141623297,413697,204805,204801,270340,270337,413709,270352,270337,274433,36291280897,413704,36291280903,270349,270337,274433,274433,413713,88285196,274437,335879,88285185,88285185,88285193,88285185,88285203,88285186,88285193,88285185,274446,274433,335876,9299730432002,9299730432001,106180618,9299730432006,9299730432001,9299730432031,9299730432002,9299730432018,9299730432002,9299730432010,274435,274433,274433,335874,106180621,106180609,106180615,106180623,9304058953773,105193501,9304058953738,413738,274436,274433,413712,413716,413708,274445,274433,274434,413708,413727,413705,274451,274433,274433,413717,413710,141623307,204803,204801,204801,204801,270338,270337,270337,270337,88285206,88285185,88285185,274435,274433,274433,335874,335873,106180610,106180609,88285187,88285198,141623316,88285186,88285186,141623304,413697,274436,274433,413706,141623306,413724,413705,141623313,274434,274433,274434,413714,36309106719,413699,36309106693,141623308,344065,409601,204804,204801,204801,87302149,344069,344066,141623306,413697,344068,87302151,344068,87302146,344075,344066,344078,344065,413706,344068,141623301,204802,204801,204801,204802,87302147,87302146,344066,344066,344073,344065,413707,344068,87302152,87302146,344066,87302145,36291280907,413697,344068,141623307,274433,339969,405505,204804,204801,204801,270340,270337,335876,622597,483328] = 17801565700096 := by decide +kernel
theorem c9 : K 17801565700096 [789552] [483354,40674328577,622593,274437,124006419,10412681658385,622601,483329,40674328577,622593,344065,274437,483338,344079,622621,483329,344067,344065,10412681658369,274435,274434,339972,40674328578,339980,159657996,40674328578,344066,40926195713,40674328577,40674328577,622593,483329,40674328577,204806,270341,622649,270340,274433,123936769,123936795,622593,270339,274433,274433,10412663832577,10412663832577,622593,88285202,88285191,88285185,622593,88285204,622599,88285188,622616,88285187,88285185,274437,31763668999,31763668998,31763668993,2665650852003841,622601,31763669019,622621,31763668997,31763669005,622603,31763668996,31763668992,31763668993,274445,274433,2665651103662188,2665651103662091,2665651103662090,2665651103662095,2665651103662081,2665651103662082,2665651103662089,2665651103662096,2665651103662081,622593,274437,622637,622632,622609,622613,274441,274434,159658005,622725,274436,274433,159658044,159657995,622668,274435,274433,274433,622608,483336,40674328577,622593] = 17801632808960 := by decide +kernel
theorem c10 : K 17801632808960 [789553,394777,197389,98695,12337,6169,3085,1543,193,97,49,25,13,7] [344065,204805,204801,483343,344074,622618,483329,344067,344065,622603,483351,622593,344068,622616,483329,87302153,344093,344090,344065,344101,687212789934129170,344066,344066,344099,344065,2665650852003842,344099,344099,344090,622612,483329,87302152,483329,622603,344074,10412663832591,10412663832597,622593,483329,10412663832577,483343,159727632,483347,622593,10412663832578,483329,204803,204801,204802,87302149,344068,40674328578,344071,40674328592,344066,344066,40674328597,40674328577,344092,10412699484170,40674328597,40674328578,87302148,344068,159588367,344068,31762685954,40890474506,687212794212319240,159588353,2665650852003842,159588394,344068,344078,159588363,40674328581,87302148,87302147,87302146,40674328597,40889491458,40889491468,10477124132871,10412699484162,40926126081,40674328577,40926126154,40674328578,40926126081,40674328577,622593,483329,40674328577,274433,339969,204805,204801,270341,483346,344068,483344,344068,483349,270338,274435,159588353,344068,2665650852003842,159588369,483329,270339,274434,10412663832578,10412663832578,483329,622593,40674328578,483329,413697,479233,344065,409601,274433,339969,204801,270337,552961,618497,483329,548865,413697,479233,344065,409601,274433,339969,204801,270337] = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (ce w c10)))))))))))
def e5 : tauLe cls 22720 17801678596748 = true := by decide +kernel
def q5 : List (Nat × Nat × List Nat) := [(22464,9,[12480,0,6240,6240,6240,6240,4992,4992,7488,7488]),(22464,936,[15432,9192,0,5616,4968,4968,6504,5640,7752,6888]),(22464,936,[15432,9192,5616,0,4968,4968,6504,5640,7752,6888]),(22464,936,[15432,9192,4968,4968,0,5616,5640,6504,6888,7752]),(22464,936,[15432,9192,4968,4968,5616,0,5640,6504,6888,7752]),(22464,39,[14400,6912,5472,5472,4608,4608,0,6336,7488,6336]),(22464,39,[14400,6912,4608,4608,5472,5472,6336,0,6336,7488]),(22464,117,[11904,6912,4224,4224,3360,3360,4992,3840,0,6336]),(22464,117,[11904,6912,3360,3360,4224,4224,3840,4992,6336,0]),(22464,936,[9192,15432,0,5616,4968,4968,7752,6888,6504,5640]),(22464,936,[9192,15432,5616,0,4968,4968,7752,6888,6504,5640]),(22464,936,[9192,15432,4968,4968,0,5616,6888,7752,5640,6504]),(22464,936,[9192,15432,4968,4968,5616,0,6888,7752,5640,6504]),(22464,117,[6912,11904,4224,4224,3360,3360,0,6336,4992,3840]),(22464,117,[6912,11904,3360,3360,4224,4224,6336,0,3840,4992]),(22464,39,[6912,14400,5472,5472,4608,4608,7488,6336,0,6336]),(22464,39,[6912,14400,4608,4608,5472,5472,6336,7488,6336,0]),(22464,2,[5616,5616,11232,0,5616,5616,5616,5616,5616,5616]),(22464,52,[4968,4968,9936,4320,0,5616,4104,5832,4104,5832]),(22464,52,[4968,4968,9936,4320,5616,0,4104,5832,4104,5832]),(22464,936,[5472,4224,11976,6360,6144,6144,0,7200,6240,5952]),(22464,936,[4608,3360,10248,4632,6144,6144,5472,0,4224,6240]),(22464,936,[4224,5472,11976,6360,6144,6144,6240,5952,0,7200]),(22464,936,[3360,4608,10248,4632,6144,6144,4224,6240,5472,0]),(22464,52,[4968,4968,4320,9936,0,5616,4104,5832,4104,5832]),(22464,52,[4968,4968,4320,9936,5616,0,4104,5832,4104,5832]),(22464,936,[5472,4224,6360,11976,6144,6144,0,7200,6240,5952]),(22464,936,[4608,3360,4632,10248,6144,6144,5472,0,4224,6240]),(22464,936,[4224,5472,6360,11976,6144,6144,6240,5952,0,7200]),(22464,936,[3360,4608,4632,10248,6144,6144,4224,6240,5472,0]),(22464,2,[5616,5616,5616,5616,11232,0,5616,5616,5616,5616]),(22464,936,[4608,3360,6144,6144,10248,4632,0,5472,6240,4224]),(22464,936,[5472,4224,6144,6144,11976,6360,7200,0,5952,6240]),(22464,936,[3360,4608,6144,6144,10248,4632,6240,4224,0,5472]),(22464,936,[4224,5472,6144,6144,11976,6360,5952,6240,7200,0]),(22464,936,[4608,3360,6144,6144,4632,10248,0,5472,6240,4224]),(22464,936,[5472,4224,6144,6144,6360,11976,7200,0,5952,6240]),(22464,936,[3360,4608,6144,6144,4632,10248,6240,4224,0,5472]),(22464,936,[4224,5472,6144,6144,6360,11976,5952,6240,7200,0]),(22464,39,[6336,6336,5472,5472,7200,7200,12672,0,5184,7488]),(22464,9,[4992,7488,6240,6240,6240,6240,12480,4992,0,7488]),(22464,117,[3840,6336,4224,4224,5952,5952,10176,4992,5184,0]),(22464,117,[3840,6336,5952,5952,4224,4224,4992,10176,0,5184]),(22464,9,[4992,7488,6240,6240,6240,6240,4992,12480,7488,0]),(22464,39,[6336,6336,5472,5472,7200,7200,5184,7488,12672,0])]
def p5 : excOK cls 22233 17801678596748 q5 = true := by decide +kernel
def e4 : tauLe cls 22720 496219458928 = true := by decide +kernel
def q4 : List (Nat × Nat × List Nat) := [(22275,11,[18225,0,10125,8100,7425,7425,7425,10800,10800,10800]),(22275,33,[13500,5400,0,4050,5400,5400,5400,6075,6075,6075]),(22275,33,[15525,5400,6075,0,5400,5400,5400,8100,8100,8100]),(22275,495,[14760,3960,6660,4635,0,5940,5940,8325,6840,6840]),(22275,495,[14760,3960,6660,4635,5940,0,5940,6840,8325,6840]),(22275,495,[14760,3960,6660,4635,5940,5940,0,6840,6840,8325]),(22275,45,[11385,3960,3960,3960,4950,3465,3465,0,5940,5940]),(22275,45,[11385,3960,3960,3960,3465,4950,3465,5940,0,5940]),(22275,45,[11385,3960,3960,3960,3465,3465,4950,5940,5940,0]),(22275,33,[5400,15525,0,6075,8100,8100,8100,5400,5400,5400]),(22275,33,[5400,13500,4050,0,6075,6075,6075,5400,5400,5400]),(22275,45,[3960,11385,3960,3960,0,5940,5940,4950,3465,3465]),(22275,45,[3960,11385,3960,3960,5940,0,5940,3465,4950,3465]),(22275,45,[3960,11385,3960,3960,5940,5940,0,3465,3465,4950]),(22275,495,[3960,14760,4635,6660,8325,6840,6840,0,5940,5940]),(22275,495,[3960,14760,4635,6660,6840,8325,6840,5940,0,5940]),(22275,495,[3960,14760,4635,6660,6840,6840,8325,5940,5940,0]),(22275,11,[6075,4050,10125,0,4050,4050,4050,6075,6075,6075]),(22275,495,[6660,3960,12060,5985,0,5940,5940,7650,6165,6165]),(22275,495,[6660,3960,12060,5985,5940,0,5940,6165,7650,6165]),(22275,495,[6660,3960,12060,5985,5940,5940,0,6165,6165,7650]),(22275,495,[3960,4635,10035,5985,5625,4140,4140,0,5940,5940]),(22275,495,[3960,4635,10035,5985,4140,5625,4140,5940,0,5940]),(22275,495,[3960,4635,10035,5985,4140,4140,5625,5940,5940,0]),(22275,495,[4635,3960,5985,10035,0,5940,5940,5625,4140,4140]),(22275,495,[4635,3960,5985,10035,5940,0,5940,4140,5625,4140]),(22275,495,[4635,3960,5985,10035,5940,5940,0,4140,4140,5625]),(22275,495,[3960,6660,5985,12060,7650,6165,6165,0,5940,5940]),(22275,495,[3960,6660,5985,12060,6165,7650,6165,5940,0,5940]),(22275,495,[3960,6660,5985,12060,6165,6165,7650,5940,5940,0]),(22275,15,[5940,5940,5940,5940,11880,0,5940,4455,7425,5940]),(22275,15,[5940,5940,5940,5940,11880,5940,0,4455,5940,7425]),(22275,99,[4950,8325,5625,7650,13275,5850,5850,0,7425,7425]),(22275,495,[3465,6840,4140,6165,10305,5850,4365,4455,0,5940]),(22275,495,[3465,6840,4140,6165,10305,4365,5850,4455,5940,0]),(22275,15,[5940,5940,5940,5940,5940,11880,0,5940,4455,7425]),(22275,495,[3465,6840,4140,6165,5850,10305,4365,0,4455,5940]),(22275,99,[4950,8325,5625,7650,5850,13275,5850,7425,0,7425]),(22275,495,[3465,6840,4140,6165,4365,10305,5850,5940,4455,0]),(22275,495,[3465,6840,4140,6165,5850,4365,10305,0,5940,4455]),(22275,495,[3465,6840,4140,6165,4365,5850,10305,5940,0,4455]),(22275,99,[4950,8325,5625,7650,5850,5850,13275,7425,7425,0]),(22275,15,[5940,5940,5940,5940,4455,7425,5940,11880,0,5940]),(22275,15,[5940,5940,5940,5940,4455,5940,7425,11880,5940,0]),(22275,15,[5940,5940,5940,5940,5940,4455,7425,5940,11880,0])]
def p4 : excOK cls 22233 496219458928 q4 = true := by decide +kernel
def e3 : tauLe cls 22720 496126237984 = true := by decide +kernel
def q3 : List (Nat × Nat × List Nat) := [(22528,11,[18432,0,9216,9216,8192,7168,7168,10240,11264,11264]),(22528,176,[14464,5248,0,5632,6528,4608,4608,7552,6656,6656]),(22528,176,[14464,5248,5632,0,6528,4608,4608,7552,6656,6656]),(22528,44,[13824,3584,5888,5888,0,5376,5376,6144,6400,6400]),(22528,16,[15488,4224,5632,5632,7040,0,5632,7040,8448,8448]),(22528,16,[15488,4224,5632,5632,7040,5632,0,7040,8448,8448]),(22528,44,[11776,3584,4864,4864,4096,3328,3328,0,6400,6400]),(22528,176,[11392,4224,3584,3584,3968,4352,4352,6016,0,5632]),(22528,176,[11392,4224,3584,3584,3968,4352,4352,6016,5632,0]),(22528,176,[5248,14464,0,5632,7552,6656,6656,6528,4608,4608]),(22528,176,[5248,14464,5632,0,7552,6656,6656,6528,4608,4608]),(22528,44,[3584,11776,4864,4864,0,6400,6400,4096,3328,3328]),(22528,176,[4224,11392,3584,3584,6016,0,5632,3968,4352,4352]),(22528,176,[4224,11392,3584,3584,6016,5632,0,3968,4352,4352]),(22528,44,[3584,13824,5888,5888,6144,6400,6400,0,5376,5376]),(22528,16,[4224,15488,5632,5632,7040,8448,8448,7040,0,5632]),(22528,16,[4224,15488,5632,5632,7040,8448,8448,7040,5632,0]),(22528,2,[5632,5632,11264,0,5632,5632,5632,5632,5632,5632]),(22528,176,[5888,4864,12416,6784,0,7296,7296,5120,6272,6272]),(22528,11,[5632,3584,10240,4608,5120,0,5632,4096,6400,6400]),(22528,11,[5632,3584,10240,4608,5120,5632,0,4096,6400,6400]),(22528,176,[4864,5888,12416,6784,5120,6272,6272,0,7296,7296]),(22528,11,[3584,5632,10240,4608,4096,6400,6400,5120,0,5632]),(22528,11,[3584,5632,10240,4608,4096,6400,6400,5120,5632,0]),(22528,176,[5888,4864,6784,12416,0,7296,7296,5120,6272,6272]),(22528,11,[5632,3584,4608,10240,5120,0,5632,4096,6400,6400]),(22528,11,[5632,3584,4608,10240,5120,5632,0,4096,6400,6400]),(22528,176,[4864,5888,6784,12416,5120,6272,6272,0,7296,7296]),(22528,11,[3584,5632,4608,10240,4096,6400,6400,5120,0,5632]),(22528,11,[3584,5632,4608,10240,4096,6400,6400,5120,5632,0]),(22528,176,[7040,6016,5120,5120,12416,0,5632,6272,7424,7424]),(22528,176,[7040,6016,5120,5120,12416,5632,0,6272,7424,7424]),(22528,11,[4096,6144,5120,5120,10240,4096,4096,0,6144,6144]),(22528,176,[3968,7040,4096,4096,10368,5376,5376,6272,0,5632]),(22528,176,[3968,7040,4096,4096,10368,5376,5376,6272,5632,0]),(22528,2,[5632,5632,5632,5632,5632,11264,0,5632,5632,5632]),(22528,176,[3328,6400,6272,6272,4096,10368,4736,0,4992,4992]),(22528,44,[4352,8448,6400,6400,5376,12800,7168,7424,0,5632]),(22528,44,[4352,8448,6400,6400,5376,12800,7168,7424,5632,0]),(22528,176,[3328,6400,6272,6272,4096,4736,10368,0,4992,4992]),(22528,44,[4352,8448,6400,6400,5376,7168,12800,7424,0,5632]),(22528,44,[4352,8448,6400,6400,5376,7168,12800,7424,5632,0]),(22528,176,[6016,7040,5120,5120,6272,7424,7424,12416,0,5632]),(22528,176,[6016,7040,5120,5120,6272,7424,7424,12416,5632,0]),(22528,2,[5632,5632,5632,5632,5632,5632,5632,5632,11264,0])]
def p3 : excOK cls 22233 496126237984 q3 = true := by decide +kernel
def e2 : tauLe cls 22720 487838831008 = true := by decide +kernel
def q2 : List (Nat × Nat × List Nat) := [(22400,25,[17024,0,8512,8512,8512,7168,6720,9856,10304,8512]),(22400,1400,[14256,5744,0,5600,4800,6128,4704,7472,6496,6400]),(22400,1400,[14256,5744,5600,0,4800,6128,4704,7472,6496,6400]),(22400,2800,[14856,6344,5400,5400,0,5128,5904,6472,7696,8000]),(22400,175,[14464,4608,6336,6336,4736,0,5888,6272,6784,7936]),(22400,2800,[14984,4680,5432,5432,6032,6408,0,6856,8064,7632]),(22400,175,[11776,4608,4992,4992,3392,3584,3648,0,6336,6592]),(22400,112,[11400,4680,3640,3640,4240,3720,4480,5960,0,5840]),(22400,2800,[11656,3144,3800,3800,4800,5128,4304,6472,6096,0]),(22400,1400,[5744,14256,0,5600,4800,7472,6496,6128,4704,6400]),(22400,1400,[5744,14256,5600,0,4800,7472,6496,6128,4704,6400]),(22400,2800,[6344,14856,5400,5400,0,6472,7696,5128,5904,8000]),(22400,175,[4608,11776,4992,4992,3392,0,6336,3584,3648,6592]),(22400,112,[4680,11400,3640,3640,4240,5960,0,3720,4480,5840]),(22400,175,[4608,14464,6336,6336,4736,6272,6784,0,5888,7936]),(22400,2800,[4680,14984,5432,5432,6032,6856,8064,6408,0,7632]),(22400,2800,[3144,11656,3800,3800,4800,6472,6096,5128,4304,0]),(22400,2,[5600,5600,11200,0,5600,5600,5600,5600,5600,5600]),(22400,112,[5400,5400,10200,4600,0,3800,6000,3800,6000,6400]),(22400,1400,[6336,4992,12464,6864,6064,0,7312,4928,6416,7664]),(22400,400,[5432,3640,10136,4536,5936,4984,0,4088,6272,5936]),(22400,1400,[4992,6336,12464,6864,6064,4928,6416,0,7312,7664]),(22400,400,[3640,5432,10136,4536,5936,4088,6272,4984,0,5936]),(22400,112,[3800,3800,10200,4600,6400,5400,6000,5400,6000,0]),(22400,112,[5400,5400,4600,10200,0,3800,6000,3800,6000,6400]),(22400,1400,[6336,4992,6864,12464,6064,0,7312,4928,6416,7664]),(22400,400,[5432,3640,4536,10136,5936,4984,0,4088,6272,5936]),(22400,1400,[4992,6336,6864,12464,6064,4928,6416,0,7312,7664]),(22400,400,[3640,5432,4536,10136,5936,4088,6272,4984,0,5936]),(22400,112,[3800,3800,4600,10200,6400,5400,6000,5400,6000,0]),(22400,2800,[4736,3392,6064,6064,9864,0,5112,4928,4216,5064]),(22400,700,[6032,4240,5936,5936,11936,7184,0,6288,6272,5536]),(22400,2800,[3392,4736,6064,6064,9864,4928,4216,0,5112,5064]),(22400,700,[4240,6032,5936,5936,11936,6288,6272,7184,0,5536]),(22400,7,[4800,4800,6400,6400,12800,8000,6400,8000,6400,0]),(22400,2800,[6408,5960,4984,4984,7184,12296,0,6472,7168,5584]),(22400,25,[3584,6272,4928,4928,4928,9856,4032,0,5824,4928]),(22400,2800,[3720,6856,4088,4088,6288,10504,5376,6472,0,4688]),(22400,2800,[5128,6472,5400,5400,8000,13064,6352,8136,7248,0]),(22400,2800,[3648,6784,6416,6416,4216,4032,10504,0,5128,5816]),(22400,25,[4480,8064,6272,6272,6272,5376,12544,7168,0,6272]),(22400,700,[4304,6096,6000,6000,6400,6352,11936,7248,5664,0]),(22400,2800,[5960,6408,4984,4984,7184,6472,7168,12296,0,5584]),(22400,2800,[6472,5128,5400,5400,8000,8136,7248,13064,6352,0]),(22400,700,[6096,4304,6000,6000,6400,7248,5664,6352,11936,0])]
def p2 : excOK cls 22233 487838831008 q2 = true := by decide +kernel
def e1 : tauLe cls 22720 487830446496 = true := by decide +kernel
def q1 : List (Nat × Nat × List Nat) := [(22233,7411,[17097,0,9210,8349,7782,7044,6525,9969,10425,8664]),(22233,7411,[13485,5598,0,5361,4011,5430,5253,6042,6069,6111]),(22233,22233,[14536,5788,6412,0,4273,6188,4492,7907,6784,6684]),(22233,7411,[15663,6348,6189,5400,0,5676,4968,8124,8232,8400]),(22233,22233,[14473,4420,6418,6125,4486,0,5401,6573,6754,7859]),(22233,7411,[15432,4860,7200,5388,4737,6360,0,7248,8595,8220]),(22233,22233,[11440,4312,3997,4811,3901,3540,3256,0,5947,6140]),(22233,7411,[11280,4608,3864,3528,3849,3561,4443,5787,0,5820]),(22233,22233,[11473,3040,4099,3621,4210,4859,4261,6173,6013,0]),(22233,7411,[5598,14808,0,6222,5439,7596,7938,5283,4854,6657]),(22233,22233,[5788,14137,5551,0,4840,7493,6316,6287,4708,6369]),(22233,7411,[6348,14130,4761,4833,0,6414,6225,5937,5589,7518]),(22233,22233,[4420,11464,4252,4820,3748,0,5920,3648,3373,6239]),(22233,7411,[4860,11385,4515,3564,3480,5841,0,3804,4695,6081]),(22233,22233,[4312,14281,4756,6431,6088,6465,6700,0,5491,7445]),(22233,7411,[4608,15033,5079,5604,6492,6942,8343,6243,0,7581]),(22233,22233,[3040,11704,3553,3936,5092,6479,6400,4868,4252,0]),(22233,22233,[6412,5551,11773,0,5623,6119,4600,7226,6076,5934]),(22233,7411,[6189,4761,10200,4050,0,4257,3726,6093,6174,6300]),(22233,22233,[6418,4252,11848,6194,5905,0,5578,5961,6115,7178]),(22233,7411,[7200,4515,12453,5280,5979,6183,0,6459,7779,7362]),(22233,22233,[3997,4756,10039,5492,5932,4152,4045,0,5920,6071]),(22233,7411,[3864,5079,9933,4236,5907,4200,5259,5814,0,5778]),(22233,22233,[4099,3553,10210,4371,6310,5540,5119,6242,6055,0]),(22233,22233,[5400,4833,4050,9673,0,3761,4749,4490,5721,5989]),(22233,22233,[6125,4820,6194,12313,6401,0,7097,4854,6158,7363]),(22233,22233,[5388,3564,5280,9880,4956,4664,0,3833,6303,6028]),(22233,22233,[4811,6431,5492,12718,7535,5259,6671,0,7070,7363]),(22233,22233,[3528,5604,4236,10312,6360,4157,6735,4664,0,5920]),(22233,7411,[3621,3936,4371,10305,6621,5355,6453,4950,5913,0]),(22233,22233,[4486,3748,5905,6401,10162,0,6109,4125,4198,5135]),(22233,7411,[4737,3480,5979,4956,9705,5652,0,4092,5331,4788]),(22233,22233,[3901,6088,5932,7535,12025,5988,6412,0,5839,5864]),(22233,7411,[3849,6492,5907,6360,12081,6117,7707,5895,0,5652]),(22233,22233,[4210,5092,6310,6621,12610,7583,7693,6449,6181,0]),(22233,22233,[6360,5841,6183,4664,5652,11761,0,6076,7242,5762]),(22233,7411,[3540,6465,4152,5259,5988,10113,4428,0,5766,4854]),(22233,22233,[3561,6942,4200,4157,6117,10315,5796,5968,0,4715]),(22233,22233,[4859,6479,5540,5355,7583,12718,6719,7459,7118,0]),(22233,22233,[3256,6700,4045,6671,6412,4428,10504,0,4600,5168]),(22233,7411,[4443,8343,5259,6735,7707,5796,13038,7134,0,6195]),(22233,22233,[4261,6400,5119,6453,7693,6719,12481,7145,5638,0]),(22233,22233,[5787,6243,5814,4664,5895,5968,7134,11734,0,5627]),(22233,22233,[6173,4868,6242,4950,6449,7459,7145,12313,6206,0]),(22233,22233,[6013,4252,6055,5913,6181,7118,5638,6206,11833,0])]
def p1 : excOK cls 22233 487830446496 q1 = true := by decide +kernel
def e0 : tauLe cls 22720 484102023840 = true := by decide +kernel
def q0 : List (Nat × Nat × List Nat) := [(22720,71,[16320,0,8480,8480,7840,7840,6400,9920,8000,8320]),(22720,2840,[14536,6696,0,5680,4760,4760,5672,6472,7688,6728]),(22720,2840,[14536,6696,5680,0,4760,4760,5672,6472,7688,6728]),(22720,2840,[15176,6696,5400,5400,0,5680,5032,7752,6888,8168]),(22720,2840,[15176,6696,5400,5400,5680,0,5032,7752,6888,8168]),(22720,355,[15296,5376,6432,6432,5152,5152,0,7040,7744,8384]),(22720,355,[11776,5376,3712,3712,4352,4352,3520,0,6464,6144]),(22720,355,[11904,3584,5056,5056,3616,3616,4352,6592,0,6400]),(22720,355,[11584,3584,3776,3776,4576,4576,4672,5952,6080,0]),(22720,2840,[6696,15176,0,5680,5400,5400,7752,5032,8168,6888]),(22720,2840,[6696,15176,5680,0,5400,5400,7752,5032,8168,6888]),(22720,2840,[6696,14536,4760,4760,0,5680,6472,5672,6728,7688]),(22720,2840,[6696,14536,4760,4760,5680,0,6472,5672,6728,7688]),(22720,355,[5376,11776,4352,4352,3712,3712,0,3520,6144,6464]),(22720,355,[5376,15296,5152,5152,6432,6432,7040,0,8384,7744]),(22720,355,[3584,11584,4576,4576,3776,3776,5952,4672,0,6080]),(22720,355,[3584,11904,3616,3616,5056,5056,6592,4352,6400,0]),(22720,2,[5680,5680,11360,0,5680,5680,5680,5680,5680,5680]),(22720,284,[5400,4760,10160,4480,0,5680,4120,6040,3960,6200]),(22720,284,[5400,4760,10160,4480,5680,0,4120,6040,3960,6200]),(22720,2840,[6432,4352,12104,6424,6064,6064,0,6240,5728,7328]),(22720,2840,[3712,5152,10184,4504,6064,6064,4320,0,5248,5888]),(22720,2840,[5056,4576,12744,7064,6544,6544,6368,7808,0,7360]),(22720,2840,[3776,3616,10504,4824,6544,6544,5728,6208,5120,0]),(22720,284,[5400,4760,4480,10160,0,5680,4120,6040,3960,6200]),(22720,284,[5400,4760,4480,10160,5680,0,4120,6040,3960,6200]),(22720,2840,[6432,4352,6424,12104,6064,6064,0,6240,5728,7328]),(22720,2840,[3712,5152,4504,10184,6064,6064,4320,0,5248,5888]),(22720,2840,[5056,4576,7064,12744,6544,6544,6368,7808,0,7360]),(22720,2840,[3776,3616,4824,10504,6544,6544,5728,6208,5120,0]),(22720,2,[5680,5680,5680,5680,11360,0,5680,5680,5680,5680]),(22720,2840,[5152,3712,6064,6064,10184,4504,0,4320,5888,5248]),(22720,2840,[4352,6432,6064,6064,12104,6424,6240,0,7328,5728]),(22720,2840,[3616,3776,6544,6544,10504,4824,6208,5728,0,5120]),(22720,2840,[4576,5056,6544,6544,12744,7064,7808,6368,7360,0]),(22720,2840,[5152,3712,6064,6064,4504,10184,0,4320,5888,5248]),(22720,2840,[4352,6432,6064,6064,6424,12104,6240,0,7328,5728]),(22720,2840,[3616,3776,6544,6544,4824,10504,6208,5728,0,5120]),(22720,2840,[4576,5056,6544,6544,7064,12744,7808,6368,7360,0]),(22720,71,[3520,7040,4320,4320,6240,6240,10560,0,5760,4800]),(22720,355,[4352,5952,6368,6368,6208,6208,12096,7296,0,5760]),(22720,355,[4672,6592,5728,5728,7808,7808,13056,7296,6720,0]),(22720,355,[6592,4672,7808,7808,5728,5728,7296,13056,0,6720]),(22720,355,[5952,4352,6208,6208,6368,6368,7296,12096,5760,0]),(22720,71,[6080,6400,5120,5120,7360,7360,6720,5760,12480,0])]
def p0 : excOK cls 22233 484102023840 q0 = true := by decide +kernel
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 22720 22233 c :=
  excs_cons ⟨e0, q0, p0⟩ (excs_cons ⟨e1, q1, p1⟩ (excs_cons ⟨e2, q2, p2⟩ (excs_cons ⟨e3, q3, p3⟩ (excs_cons ⟨e4, q4, p4⟩ (excs_cons ⟨e5, q5, p5⟩ (excs_nil))))))
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((22720 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x2_4x8

namespace D3x2_4x5_6x1
def cls : Cls := mkCls 8 [3,3,4,4,4,4,4,6]
def bound : Nat := 3256
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [274457,204804,274446,106110977,274437,274433,413697,204802,204801,204801,88145991,204803,204801,88145931,204818,204801,204801,413698,413730,204805,106110997,413698,274434,413716,413719,413707,274433,26930642945,413697,413714,413709,413698,274472,274446,274471,413719,204801,270337,413729,204805,106110993,413698,274434,204804,413703,413698,344065,409601,65540,65537,65537,70320131,413697,344066,409601,204801,22349414403,413698,344065,274433,339969,405505,204801,270337,335873,274462,339969,204803,204801,270339,344072,270339,274433,204803,204801,204801,105971732,274436,204804,274447,27164475393,274440,274433,105971714,204802,204801,204801,274450,204804,274442,204812,204801,270339,344071,344130,204803,204801,274441,339969,204801,270337,413697,65541,65537,88145923,413698,274433,204804,270337,344065,409601,274433,339969,204801,270337] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 3256 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3256 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x2_4x5_6x1

namespace D3x2_4x4_5x2
def cls : Cls := mkCls 8 [3,3,4,4,4,4,5,5]
def bound : Nat := 3480
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [8] [274459,204804,483343,274435,483337,204803,204801,270339,270338,483329,483349,483364,483347,88145921,204803,204801,123936787,483332,204866,204849,204801,204808,204801,204801,483335,274433,274507,274452,274440,274433,274454,274453,274474,274437,274433,274447,274438,483330,483357,483338,274433,483349,274435,483332,483340,274435,274452,483337,204801,270337,483364,274435,483332,204804,483349,204803,204801,483335,274433,204804,483335,204803,204801,344066,65541,65537,344107,204803,204801,123797548,123797514,344065,204803,204801,123797509,70320130,70320161,70320149,70320162,31745703993,31745703965,31745703941,31745703965,31745703968,344065,344080,344101,344077,204802,344108,204803,204801,344093,204805,22349414403,22349414404,344068,88285220,344091,204803,204801,204808,204801,204801,344099,8131247669251,204806,8131247669251,8131247669252,204806,204801,88285187,344068,204803,204801,204836,204820,204801,204840,204810,344070,483329] = 33554432 := by decide +kernel
theorem c1 : K 33554432 [9,5,3] [274433,339969,65540,65537,65537,344082,274434,339969,52494340,344065,344089,344086,344068,274434,339969,204801,270337,335873,483361,274433,339969,204803,204801,270339,270344,274433,123936769,483329,274460,204804,274448,274440,274433,204809,204801,270339,204805,204801,204801,270338,270337,483330,344065,483347,483363,483341,344065,204803,204801,483335,274433,339969,204801,270337,65542,274448,204804,274449,204806,204801,270339,274450,204804,123797521,274435,123797508,204803,204801,270339,123797505,88145979,204803,204801,31763529823,204803,204801,31763529735,204847,204820,204801,274435,274472,274449,204830,270337,483329,344065,65541,65537,344099,70320132,70320153,344089,204801,344096,344084,344068,274434,339969,204801,270337] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (ce w c1))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 3480 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3480 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x2_4x4_5x2

namespace D3x2_4x4_6x1
def cls : Cls := mkCls 7 [3,3,4,4,4,4,6]
def bound : Nat := 1024
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [344104,204802,344091,344067,274433,339969,204802,270337,335873,274466,204803,270337,344065,274434,339969,204801,270337] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1024 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1024 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x2_4x4_6x1

namespace D3x2_4x3_5x2_6x1
def cls : Cls := mkCls 8 [3,3,4,4,4,5,5,6]
def bound : Nat := 5088
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [16] [413722,274436,204804,274447,106110977,274440,274433,413698,204802,204801,204801,204894,204817,204801,204823,204801,204801,413698,413716,413725,204805,106110993,413698,274434,413716,413713,413706,274433,274449,413703,413710,413704,274474,274468,413709,204801,270337,413728,204805,413703,274434,204804,413700] = 16777216 := by decide +kernel
theorem c1 : K 16777216 [17,9,5] [65542,204848,204808,204802,105971747,105971729,105971722,204804,105971719,204802,204801,204801,204857,204808,204801,70320171,70320145,27182301269,27182301213,205188,204843,204807,204802,204822,204808,204832,204876,204809,204801,204826,204811,204835,413715,65540,65537,65537,70320131,413697,413718,413701,413714,413704,413710,413699,204801,413729,204805,413703,413717,204805,413700,413698,274436,65541,65537,274449,274456,413705,52494338,52494364,413763,274433,274450,65541,65537,65538,52494341,52494338,274436,413700,204801,270337,65540,65537,65537] = 134217728 := by decide +kernel
theorem c2 : K 134217728 [3] [274463,204804,274445,204803,204802,105971732,274439,204804,274445,105971714,204802,204801,204801,274456,204804,204815,204801,270339,204861,204807,204802,204842,204871,204809,204801,274436,274459,204811,270337,413697,65541,65537,413718,413724,204805,413703,413699,274433,204804,270337,65542,204837,204840,413701,70320154,413759,204831,65572,65538,70320134,204807,413701,274433,65541,65537,52494341,274436,204801,270337] = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (ce w c2)))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 5088 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((5088 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x2_4x3_5x2_6x1

namespace D3x1_4x4_5x1_6x1
def cls : Cls := mkCls 7 [3,4,4,4,4,5,6]
def bound : Nat := 1648
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [1] [204828,135172,204814,135174,135169,274436,274474,204804,270337,135171,200705,266241] = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (ce w c0)
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 1648 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1648 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x1_4x4_5x1_6x1

theorem grp : SBH [(43333333333, 6020), (433333333, 1200), (44433333333, 11760), (633333333, 1728), (5443333333, 6552), (543333333, 2016), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (55333333, 1080), (544433333, 3765), (54433333, 1215), (74433333, 1568), (65433333, 1782), (44443333, 1280), (444443333, 4032), (644443333, 6000), (55443333, 2025), (6443333, 585), (544444333, 6776), (54444333, 2112), (74444333, 2800), (5444333, 657), (65444333, 3096), (6544333, 960), (444433, 225), (4444444433, 22720), (64444433, 3256), (55444433, 3480), (6444433, 1024), (65544433, 5088), (6544443, 1648)] :=
  sbh_cons (d := [3,3,3,3,3,3,3,3,3,3,4]) (s := 6020) (n := 43333333333)
    (fun V _ _ => @D3x10_4x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,3,4]) (s := 1200) (n := 433333333)
    (fun V _ _ => @D3x8_4x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,3,4,4,4]) (s := 11760) (n := 44433333333)
    (fun V _ _ => @D3x8_4x3.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,3,6]) (s := 1728) (n := 633333333)
    (fun V _ _ => @D3x8_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,4,4,5]) (s := 6552) (n := 5443333333)
    (fun V _ _ => @D3x7_4x2_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,4,5]) (s := 2016) (n := 543333333)
    (fun V _ _ => @D3x7_4x1_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,5]) (s := 640) (n := 53333333)
    (fun V _ _ => @D3x7_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4]) (s := 231) (n := 4333333)
    (fun V _ _ => @D3x6_4x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4,4]) (s := 720) (n := 44333333)
    (fun V _ _ => @D3x6_4x2.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4,4,4]) (s := 2223) (n := 444333333)
    (fun V _ _ => @D3x6_4x3.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,5,5]) (s := 1080) (n := 55333333)
    (fun V _ _ => @D3x6_5x2.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,4,5]) (s := 3765) (n := 544433333)
    (fun V _ _ => @D3x5_4x3_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,5]) (s := 1215) (n := 54433333)
    (fun V _ _ => @D3x5_4x2_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,7]) (s := 1568) (n := 74433333)
    (fun V _ _ => @D3x5_4x2_7x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,5,6]) (s := 1782) (n := 65433333)
    (fun V _ _ => @D3x5_4x1_5x1_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4]) (s := 1280) (n := 44443333)
    (fun V _ _ => @D3x4_4x4.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4,4]) (s := 4032) (n := 444443333)
    (fun V _ _ => @D3x4_4x5.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4,6]) (s := 6000) (n := 644443333)
    (fun V _ _ => @D3x4_4x4_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,5,5]) (s := 2025) (n := 55443333)
    (fun V _ _ => @D3x4_4x2_5x2.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,6]) (s := 585) (n := 6443333)
    (fun V _ _ => @D3x4_4x2_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,4,4,5]) (s := 6776) (n := 544444333)
    (fun V _ _ => @D3x3_4x5_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,4,5]) (s := 2112) (n := 54444333)
    (fun V _ _ => @D3x3_4x4_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,4,7]) (s := 2800) (n := 74444333)
    (fun V _ _ => @D3x3_4x4_7x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,5]) (s := 657) (n := 5444333)
    (fun V _ _ => @D3x3_4x3_5x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,5,6]) (s := 3096) (n := 65444333)
    (fun V _ _ => @D3x3_4x3_5x1_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,5,6]) (s := 960) (n := 6544333)
    (fun V _ _ => @D3x3_4x2_5x1_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4]) (s := 225) (n := 444433)
    (fun V _ _ => @D3x2_4x4.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,4,4,4,4]) (s := 22720) (n := 4444444433)
    (fun V _ _ => @D3x2_4x8.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,4,6]) (s := 3256) (n := 64444433)
    (fun V _ _ => @D3x2_4x5_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,5,5]) (s := 3480) (n := 55444433)
    (fun V _ _ => @D3x2_4x4_5x2.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,4,6]) (s := 1024) (n := 6444433)
    (fun V _ _ => @D3x2_4x4_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,3,4,4,4,5,5,6]) (s := 5088) (n := 65544433)
    (fun V _ _ => @D3x2_4x3_5x2_6x1.sb V _ _) (by norm_num) (
  sbh_cons (d := [3,4,4,4,4,5,6]) (s := 1648) (n := 6544443)
    (fun V _ _ => @D3x1_4x4_5x1_6x1.sb V _ _) (by norm_num) (
  sbh_nil)))))))))))))))))))))))))))))))))
end Enum
end A340708F

theorem OMA.solution : OMA.R_oeis_a340708_R2_H2_R1.H2 := A340708F.Enum.grp
