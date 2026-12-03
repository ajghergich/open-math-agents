import OMAReductions.R_oeis_a340708_R2_H2_R1

/-!
OEIS A340708 (largest reduced denominator of a network of 19 or 20 unit
resistors), step H1 of oeis-a340708.R2.H2.R1:
every simple graph with degrees 3,3,3,3,3,3,4,4,4,4,4 has at most 21952 spanning trees.
Exhaustive search over all placements of the 19 edges, up to relabelling.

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
namespace D3x6_4x5
def cls : Cls := mkCls 11 [3,3,3,3,3,3,4,4,4,4,4]
def bound : Nat := 21952
def exc : List Nat := []
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [256,514,1030,131968,263938,527878,16892128,67568516,135137034] [483345,483339,344068,344065,274447,344079,344065,344065,344077,344065,344082,344066,344077,344065,622613,688129,483329,274437,274433,339973,339969,344066,622609,622598,344068,483332,344079,344066,124076041,622621,483329,344068,344065,483338,622599,692236,622593,274438,483358,483353,622593,688129,274436,274434,622623,45489598491,622593,622609,622603,622609,622609,692225,622593,483329,274436,274433,274433,622605,483330,483334,622599,692225,622593,622609,688129,692236,622593,483329,344065,274438,344074,483339,622593,344069,622611,124076034,483329,692225,622593,274436,274434,339973,622629,688129,344069,124006401,483329] = 246774593748992 := by decide +kernel
theorem c1 : K 246774593748992 [540548140] [204802,270342,36290297857,36290297864,344067,344065,344065,36290297868,344068,344065,36290297870,344071,344066,9299729448977,36290297866,270341,274433,159588353,335875,339969,159588363,344066,344066,344072,344065,344066,159588358,159588358,344068,344084,344066,159588372,344070,344067,159588381,344068,344065,159588360,692233,274438,123936769,339974,344065,344065,344093,344065,31763669000,123936797,344068,344065,123936778,274449,40926126081,339973,344065,344066,40926126097,40926126086,344068,40926126084,344079,344066,10477124132873,344096,344065,10477124132867,40926126106,344068,344065,40926126090,40926126090,692241,274437,274433,339973,339969,344066,339986,339969,344065,344089,344065,344111,344066,344104,344065,344130,344067,344114,344066,344126,344065,692247,274436,274433,274433,339971,339969,339969,344121,692262,344069,692292,344068,344065,692244,344083,692308,344067,344066,692240,344078,344065,692240] = 246774660857856 := by decide +kernel
theorem c2 : K 246774660857856 [1081096282] [274437,274565,274435,692455,274436,274434,692504,274435,274434,274433,692234,692325,692237,692261,692250,692280,692236] = 246774694412288 := by decide +kernel
theorem c3 : K 246774694412288 [1081096283,270274071,33784259,16892130,135137048] [274437,274433,692523,274435,274433,274434,692242,692245,692234,692275,692244,692251,692236,692252,692245,274442,274433,274433,692267,692250,692236,692255,692245,692235,344081,274438,344074,344091,344096,344099,692258,274435,274435,339973,344085,692271,344069,692238,692238,274445,274434,339973,692263,344069,692249,692240,692235,274443,274433,339973,692236,692248,622593,688129,483328] = 246778351845376 := by decide +kernel
theorem c4 : K 246778351845376 [540548196] [204801,204801,270341,270337,10412662849537,622593,622598,344068,344065,2665651102679049,622611,483329,483338,622599,2665651102679047,10412662849541,344067,344066,159727629,10412662849546,40926265353,40926265354,10412662849548,10412662849540,622593,483329,10412662849537,270339,270337,274434,177414145,335875,335873,344065,159657985,483362,483338,344082,483376,483338,483337,177414156,344069,11645355237413,177414217,344068,344065,124076047,177414159,177414170,483338,344068,344065,622607] = 246778418954240 := by decide +kernel
theorem c5 : K 246778418954240 [540548197] [274438,483358,483458,483348,483344,483334,483337,483366,622593,274434,274435,274433,483346,622609,622603,622609,622609,622661,483329,622605,483330,483334,622599,483335,483343,622593,622609,622620,483329,274436,274434,622674,622734,622636,622600,622623,274442,274434,274434,159658068,159658008,159658016,159658012,124006403,124006417,124006414,124006415,124006434,40926195734,40926195722,40926195747,40926195775,622818,483329,274436,274433,274433,483343,622602,483356,483337,622609,622613,483329] = 246778486063104 := by decide +kernel
theorem c6 : K 246778486063104 [270274099,67568525,33784263,67568528,135137058,270274118] [344065,274438,344074,159727634,483330,483351,622593,344069,622603,622610,124076034,622593,124076043,622602,483329,274434,274436,339973,483338,483348,344069,159657985,159658006,483337,344069,124076088,124076041,124076033,124076050,124076041,483335,622593,274436,274434,339973,622628,622607,622609,344069,124006401,483329,692225,622593,204801,270342,483348,270354,274435,159588353,159588373,483329,159588368,483330,692225,270340,274434,692311,270339,274434,274433,124006411,692275,483329,270340,274433,274433,483347,692232,692240,483331] = 246781170417664 := by decide +kernel
theorem c7 : K 246781170417664 [1081096476] [88285202,88285185,31763668998,483345,88285188,483329,483342,88285200,483339,88285189,483346,274438,483339,40890474509,40890474498,10477124132871,40890474516,40890474498,10477124132870,483342,40890474500,483329,40890474504,483330,483334,40890474503,40890474506,483339,40890474502,483337,40890474501,483352,692225,274438,45489598591,45489598478,692675,274437,274433,692239,692234,124006417,692244,124006401,692245,159719441,692225,692245,692275,692244,692251,692236,692275,692234,692253,692275,692246,692265,692238,692238] = 246781203972096 := by decide +kernel
theorem c8 : K 246781203972096 [1081096477,540548239,33784265,135137064,270274130] [483329,274437,274433,483347,159719437,483330,483334,159719431,692225,692262,692250,692236,483338,692244,483331,483375,483351,692225,483346,692225,692265,483329,692252,692255,692258,692249,692240,692235,483335,274438,483366,692225,274435,274435,483352,274436,274434,124006446,692232,483329,622593,688129,204801,204802,270340,270338,622606,622622,622608,270347,270338,274434,177414145,177414191,177414180,177414183,622593,270341,274433,123936769,622605,123936770,622593,123936779,622602,270338,274433,45489528833,45489528851,45489528841,45489528867,622599,270340,274433,274433,622617,622607,622609] = 246782781030400 := by decide +kernel
theorem c9 : K 246782781030400 [1081096524] [88285185,274438,335878,88285186,622636,88285190,88285187,11645354254348,40890474509,40890474513,622630,88285188,88285185,622600,88285203,622633,88285189,622608,88285198,622601,622597,622614,274436,274434,335875,335916,45453877249,159657985,159657996,159658008,45453877267,31762685955,31762685964,10477123149847,10477123149834,45453877292,11645354254351,45453877320,45453877250,2983556564656130,45453877314,45453877249,45453877270,45453877343,45453877311,45453877299,45453877273,45453877264,45453877259,622599] = 246782814584832 := by decide +kernel
theorem c10 : K 246782814584832 [2162193050] [274437,335879,31763668994,31763669004,10477124132887,10477124132874,31763668998,622632,335877,31763668992,31763668993,31763669002,622602,31763669010,622670,31763668997,622603,622610,31763668994,622593,31763669003,622602,31763668998,622600,31763668994,622593,31763669003,622602,31763668993,274435,274435,335875,11645355237390,176496669,11645355237377,335910,11645355237377,159657985,11645355237377,159657995,159657999,159658001,335877,11645355237376,11645355237377,11645355237409,11645355237555,11645355237475,11645355237432,11645355237385,11645355237411,11645355237388,11645355237390,11645355237385,11645355237411,11645355237383,622593] = 246782831362048 := by decide +kernel
theorem c11 : K 246782831362048 [2162193051,540548263,67568533,33784267,8446067] [274437,274433,335877,622600,177545245,622593,124067851,622602,45489659943,622609,622613,622623,622603,622610,622597,622614,622794,622608,622641,622628,622607,622609,622606,622597,622614,622670,622612,622607,622609,622604,622616,622606,274438,622608,622621,622597,274439,274436,622679,274436,274434,622629,622613,622607,274437,274433,622609,622607,622616,692225,622593,483329,204805,204801,204801,270340,270337,270337,622615,692225,622593,88285196,483329,274437,274433,335876,335873,622621,483330,483329,483339,622602,483340,45453877256,45453877264,483331,622599,622612,622607,622609,483329,692225,622593,88285189,622607,688129,622611,692225,622593,483339,274438,622610,483330,483329,483355,177483784,622593,622608,622613,622607,483329,692225,622593,274436,274434,692245,622593,622603,688129,692249,622593,688129,622606,692225,622593,483329] = 246788820828160 := by decide +kernel
theorem c12 : K 246788820828160 [2111517,1055759,263940,527882,16892256,33784514,135138060] [344065,204806,204801,344080,483346,622593,344069,622611,124076034,622593,483334,87302169,483346,177414145,344069,11654481059842,483338,344069,124076068,177414152,483329,622609,87302155,622611,31762685954,622593,45452894216,11645354254372,11645354254345,622599,344069,622619,622613,622607,344069,622604,622607,622616,622610,483334,692225,622593,204804,204801,204802,87302150,344069,692245,622593,622603,688129,344069,692244,622593,688129,622606,692225,622593,692247,622593,87302151,87302148,692244,622593,688129,622606,692225,622593,123936769,692260,622593,688129,483329,274433,339969,204806,204801,270342,135189,141623296] = 247050008526848 := by decide +kernel
theorem c13 : K 247050008526848 [270276122] [200707,204801,159518721,266244,270337,274433,177414145,344069,2081668460711938,141623299,159518726,177414145,141623297,159518721,141623308,141623310,159518721,177414145,141623297,159518721,344069,141623307,159518730,141623297,177414145,159518721,141623297,274438,31744790530,339972,11645336358913,36326932482,141623313,339971,344065,344065,194373500871386464258,344075,344065,36326932482,141623335,344068,344065,141623311,141623323,344070,344067,141623319,344067,344066,36326932528,141623297,159518721,274435,274434,274433,2984656058388481,36309106690,339970,344065,36309106689,159518734,159518773,344068,344102,159518728,159518743,159518728,344075,344066,159518776,344069,159518746,159518738,344077,344067,159518774,344068,344065,159518744,141623297,159518721,274438,141623331,141623312,141623305,141623326,141623306,141623386,159518721,274434,274435,274433,36309106711,36309106702,36309106696,159518730,159518738,159518731,159518737,159518737,159518789,159518736,159518744,159518752,159518748,141623297,159518721,274437,274433,141623313,141623342,141623322,159518721,141623297,274434,274433,274435,141623308,141623338,141623319,40872579084,40872579089,40872579102,40872579089,40872579100,40872579084,40872579087,40872579089,141623297,159518721,141623297] = 247050142744576 := by decide +kernel
theorem c14 : K 247050142744576 [270276123,67569031,33784516,135138068] [344065,274438,344074,141623307,141623305,159518733,141623297,344069,159518729,159518725,141623302,159518721,274434,274436,339973,141623302,141623304,344080,40872579073,40872579109,141623305,344069,141623330,141623308,159518727,141623297,274437,274433,339973,159518732,141623298,141623313,159518721,141623297,692225,204805,123867137,141623297,270340,274433,274433,50055994788594240913410,141623308,141623304,123867146,141623297,344069,11649918500883,123867163,123867146,123867145,692236,141623297,344068,344065,31763599375,692239,141623307,123867137,141623297,274438,141623303,141623313,141623306,123867148,141623297,274435,274435,123867161,11649900675091,11649900675082,123867226,123867156,123867152,123867142,123867145,123867174,692225,141623297,274435,274434,274433,141623308,692235,141623311,692252,141623297,31745773579,31745773583,31745773574,31745773577,692225,692244,692251,692236,31745773578,141623297,123867137,141623297,344065,274438,344074,141623306,123867137,344069,123867149,36326932488,123867149,141623297,123867137,692225,274435,274435,339973,692265,123867137,344069,36309106689,31763599375,692232,36309106689,31763599363,123867143,141623297,123867137] = 247052156010496 := by decide +kernel
theorem c15 : K 247052156010496 [540552276,2162209108] [204801,40926056449,270341,274433,36291280897,40926056449,40926056454,344068,344065,9299730432009,9299730432007,40926056475,40926056458,40926056458,10412699615244,36291280900,344068,344065,10477124063241,10477124063240,10477124063242,36291280902,10477124063233,36291280897,40926056449,36291280897,270339,274433,11649882849281,335875,339969,344065,10477106237441,11649882849292,11649882849288,11649882849316,344069,2982379171938323,344177,344065,2982379171938313,11649882849382,344068,344065,11649882849333,11649882849313,344069,11649882849329,344067,344066,11649882849320,40926056449,274436,40926056921,274434,274435,274433,40926056466,40926056657,40926056471,40926056458,40926056483,40926056511] = 247052239896576 := by decide +kernel
theorem c16 : K 247052239896576 [4324418218] [274435,274434,275004,274434,274434,10477106237642,10477106237585,10477106237450,10477106237475,10477106237503] = 247052248285184 := by decide +kernel
theorem c17 : K 247052248285184 [4324418219,1081104555,270276139,67569035,33784518,540552304] [274435,274434,274433,10477106237504,10477106237461,10477106237450,10477106237475,10477106237503,10477106237441,40926056669,274436,274433,274433,40926056463,40926056461,40926056455,40926056516,40926056478,344065,274438,344074,40926056526,344069,10477124063266,10477124063233,10477124063243,10477124063245,10477124063239,40926056449,274434,274436,339973,344127,10477106237441,10477106237480,344069,344190,40926056491,274436,274434,339973,344163,10477106237441,40926056449,692225,141623296,204801,204801,204801,763793865773809666] = 247054102167552 := by decide +kernel
theorem c18 : K 247054102167552 [2162209220] [274436,141623316,141623306,692314,141623297,141623308,692235,141623311,692252,141623297,141623321,141623342,141623322,692225,692264,692244,692251,692236,692252,692245,141623303,274435,274435,177483829,177483813,36309106702,36309106706,36309106708,11649900675102,11649900675087,11649900675108,692974] = 247054118944768 := by decide +kernel
theorem c19 : K 247054118944768 [2162209221,1081104611,270276153,135138077,67569039,67569040,135138082] [141623297,274435,274434,274433,692234,141623336,141623335,141623335,141623309,141623313,141623314,692225,692259,692256,141623304,274437,274433,141623328,141623334,141623311,141623327,177483777,177483793,177483797,141623303,177483796,141623507,692225,274435,274433,274434,692259,692241,36309106727,36309106705,36309106706,692225,692240,36309106696,692240,141623300,344065,274438,141623312,141623329,141623318,141623303,344075,177483777,177483807,141623297,177483801,141623297,177483787,344075,36326932511,141623388,344069,141623311,141623313,141623315,692225,274435,274435,339973,692267,344069,36309106689,692241,692242,36309106689,344075,692249,692244,141623300,274437,274433,339973,692246] = 247055914106880 := by decide +kernel
theorem c20 : K 247055914106880 [270276166] [204801,270342,141623303,141623325,270339,274435,692322,141623297,270339,274434,274433,141623328,692237,692260,141623297,270341,274433,141623312,141623339,692225,270339,274433,274434,692241,692238,692262,36309106689,692235,141623303] = 247056048324608 := by decide +kernel
theorem c21 : K 247056048324608 [1081104668] [141623308,88285188,88285185,141623315,88285191,88285186,9299730432023,141623308,88285194,141623319,88285189,141623306,274444,11649900675119,11649900675091,692794,141623297,274437,274433,692239,141623297,141623308,692235,141623311,141623316,141623303,141623317,141623342,692225,692246,692245,692275,692244,692251,692236,141623306,141623317,141623305,692237,692236,692275,141623297,141623310,692237,692255,141623297,692249,141623297,692235] = 247056081879040 := by decide +kernel
theorem c22 : K 247056081879040 [1081104669,540552335,135138084] [274438,141623308,141623304,141623329,141623460,141623317,141623306,141623387,141623312,141623334,141623313,692225,274436,274434,692256,692260,692244,692252,692232,692252,692245,36309106708,692270,36309106689,692250,36309106689,36309106723,692225,692241,692245,36309106695,692312,692244,692265,692238,692238,692261,692255,692258,692249,692240,692235,692269,692236,692238,692257,692240,692235,692242,692248,141623297,274438,141623322,141623310,692232,274435,274435,692293,141623297,274437,274433,692245,141623297,692238] = 247056450977792 := by decide +kernel
theorem c23 : K 247056450977792 [270276170] [204801,204803,270339,270339,270430,270339,274433,177414145,177414157,177414175,177414195,270340,274434,36291280897,36291280922,36291280934,270338,274434,11649882849281,11649882849327,11649882849324,270339,274434,274433,270484,274433,270466,274433,274435,270502,274433,274434,270447,274433,274433] = 247056585195520 := by decide +kernel
theorem c24 : K 247056585195520 [2162209368] [88285185,274438,335878,88285213,88285186,88285235,88285185,88285208,88285187,88285247,88285186,88285207,88285185,88285230,88285220,88285203,88285218,274468,274433,335876,45453877273,9299478773762,45453877298,45453877296,45453877249,45453877282,45453877314,45453877308,45453877250,45453877280,45453877249,45453877275,45453877260,45453877335,45453877269,45453877307,45453877262,45453877262] = 247056601972736 := by decide +kernel
theorem c25 : K 247056601972736 [4324418738] [274437,335879,9299730432001,9299730432005,335918,9299730432000,9299730432001,9299730432045,9299730432003,9299730432007,9299730432085,9299730432002,9299730432037,9299730432010,9299730432002,9299730432018,9299730432007,9299730432010,9299730432045,9299730432039,9299730432007,9299730432027,9299730432022,9299730432007,274442,274434,335876,2982379171938310,335913,2982379171938304,2982379171938305,2982379171938376,2982379171938315,2982379171938388,2982379171938314,2982379171938381,2982379171938306,2982379171938366,2982379171938317,2982379171938306,2982379171938338,2982379171938314,2982379171938399,2982379171938368,2982379171938318,2982379171938351,2982379171938338] = 247056610361344 := by decide +kernel
theorem c26 : K 247056610361344 [4324418739] [274437,274433,335877,335912,336003,177545224,36324835336,11649916403723,336045,335975,36324835351,11649916403713] = 247056618749952 := by decide +kernel
theorem c27 : K 247056618749952 [8648837480] [274435,335880,2982374642090009,336006,336025] = 247056622944256 := by decide +kernel
theorem c28 : K 247056622944256 [8648837481] [274435,274435,335876,36324835351,335993,177545229,11649916403748,336029,177545251,36324835331,11649916403713] = 247056627138560 := by decide +kernel
theorem c29 : K 247056627138560 [4324418741] [274436,274434,335877,335987,177545253,9295200583699,2982374642090023] = 247056635527168 := by decide +kernel
theorem c30 : K 247056635527168 [2162209371] [274437,274433,335878,177545276,177545228,36324835340,11649916403713] = 247056652304384 := by decide +kernel
theorem c31 : K 247056652304384 [540552343,67569043,33784522,270276184,1081104740] [274438,274501,274436,274521,274435,274505,274434,274529,274433,692303,141623296,204801,204802,204801,270339,270338,270337,141623326,692239,141623316,270341,274433,141623323,141623303,177483809,141623297,177483787,141623383,692225,270339,274433,274434,692255,692245,692242,36309106689,141623303,88285185,88285185,274437,274433,335876,692231,88285189,141623316,45453877279,141623297,141623335,692225,88285187,88285186,141623311,141623327,141623313,692239,88285189,141623317,88285189,692241,692242,141623297] = 247058497798144 := by decide +kernel
theorem c32 : K 247058497798144 [4324418964] [274436,335878,335873,141623314,141623329,141623334,335875,335873,177483802,141623297,141623331,177483777,177483793,177483797,141623303,335876,335873,141623509,141623312,141623329,141623318,141623303,141623313,141623313,141623346,141623330,141623308,141623497,141623323,141623303,141623333,141623308,141623378,141623311,141623313,141623315,692225] = 247058506186752 := by decide +kernel
theorem c33 : K 247058506186752 [4324418965,2162209483,540552371,135138093,67569047,135138096,270276194,1081104780] [274436,274434,335876,335873,692256,692241,335884,335873,36309106714,36309106705,36309106706,692225,692240,36309106696,692422,692245,692267,692270,692269,692242,692235,692313,692250,692240,692242,692235,692255,692244,141623300,274438,141623349,141623320,141623303,141623313,692231,274435,274435,692284,692242,141623297,274437,274433,692249,692243,141623297,692234,204804,204801,270341,270337,141623319,141623331,270338,270337,274435,177414145,177414159,177414168,141623297,270339,270337,274434,36309106751,36309106705,36309106707,141623297,88285184] = 247059839975424 := by decide +kernel
theorem c34 : K 247059839975424 [4324419124] [274436,335878,88285187,141623313,335875,88285186,9299730432023,141623300,88285194,141623303,141623334,141623313,88285189,9299730432050,9299730432007,141623334,88285189,274446,274435,335874,141623315,335875,45453877250,141623333,141623313,141623334,141623313,141623308,141623329,141623311,45453877253,45453877260,45453877262,2982379171938346,141623360,45453877253] = 247059848364032 := by decide +kernel
theorem c35 : K 247059848364032 [4324419125,2162209563] [274436,274434,335875,335929,36309106703,177545236,36309106711,141624447] = 247059873529856 := by decide +kernel
theorem c36 : K 247059873529856 [540552391,67569049,270276200] [274438,141623312,141623331,141623316,141623305,274437,274436,141623306,141623344,141623320,141623311,274435,274435,36309106749,36309106695,36309106705,141623381,274437,274433,141623328,692225,204801,204801,204802,270339,270337,270338,692237,692263,692244,270343,270337,274433,36291280897] = 247060611727360 := by decide +kernel
theorem c37 : K 247060611727360 [270276201,135138101,67569051,16892263,4223066] [88285186,88285186,274436,274434,335875,335874,335890,88285185,692239,45453877299,45453877262,692372,88285189,692251,692234,88285199,692240,692242,692235,692255,692244,88285192,274452,274433,335876,335874,692238,9299730432004,9299730432028,9299730432007,2982379171938341,692472,9299730432005,692250,692240,692242,9299730432001,692255,692244,9299730432009,692239,692242,9299730432001,9299730432007,692249,692234,9299730432018,692246,274438,177483838,692412,274435,274435,692274,692242,692248,692244,274445,274434,692245,692250,692249,692243,692244,692234,274440,274433,692246,692250,141623297,344064] = 247072288669696 := by decide +kernel
theorem c38 : K 247072288669696 [8446134] [204805,204801,344080,141623307,141623305,344076,141623334,344069,141623311,141623305,87302172,141623307,141623305,177414152,344069,177414198,141623297,344069,177414160,141623297,177414158,87302173,45452894249,344131,344123,344151,141623394,87302155,141623311,141623305,45452894213,45452894224,141623297,45452894222,344069,36326932531,36326932487,36326932497,141623376,344069,141623323,141623314,141623305,141623313,692225,204803,204801,204803,87302150,344069,344090,692265,692242,344069,692243,692244,87302181,87302148,692265,692242,36291280897,344069,692244,692243,36291280897,692234,692250,87302158,87302147,692243,692244,9299478773773,692244,692243,9299478773761,692234,344072,692241,692250,692260,692243,141623297] = 247076583636992 := by decide +kernel
theorem c39 : K 247076583636992 [8446135,1055767,131971,65986,527896,4223176,67570832,135141666,270283334,4324533360] [204805,204801,204801,87302150,344069,692268,141623297,692240,274433,339969,204806,204801,270342,692250,622593,688129,483328,135169,135169,40674328577,622593,204801,270342,483391,483344,483329,483339,270346,274435,159588353,159588366,483330,159588381,483329,159588365,483330,483329,483339,159588362,270338,274435,274433,483342,483421,483347,483337,483329,483346,483337,270346,274434,10412663832578,10412663832623,10412663832612,10412663832586,10412663832583,270338,274434,274434,124006465,124006412,124006412,270484,274434,274433,124006446,124006424,124006402,124006418,124006414,483412,270340,274433,274433,483356,88285208,88285185,483341,483342,88285196,88285186,31763669004,88285226,88285185,31763669013,31763669002,31763668998,31763669001,483366,88285188,483329,483343,88285205,483348,88285189,483341,483351,88285189,31763669021,31763668993,31763669003,483336] = 248018129387520 := by decide +kernel
theorem c40 : K 248018129387520 [8649066722] [274437,40890474503,40890474497,483352,483339,483334,483337,40890474502,40890474498,40890474514,10477124132875,10477124132901,10477124132874,40890474542,40890474498,40890474505,40890474505,10477124132867,10477124132880,10477124132874,10477124132870,483365,40890474500,483329,483338,40890474506,40890474514,40890474514,483330,483351,40890474502,40890474505,483330,40890474497,483350,40890474501,40890474507,10477124132886,10477124132865,10477124132875,10477124132877,10477124132871,483329] = 248018133581824 := by decide +kernel
theorem c41 : K 248018133581824 [8649066723] [274437,274433,483356,483337,483343,2665650852003860,2665650852003870,2665650852003927,159719569,483537,483347,159719437,483330,483334,159719431,483335,483343,2665646573813793,483424,483350,483337,483375,483351,483351,483348,483346,483337,483377,483532] = 248018137776128 := by decide +kernel
theorem c42 : K 248018137776128 [8649066724] [274436,2665651103662088,2665651103662092,2665651103662093,2665651103662133,2665651103662086,2665651103662102,2665651103662080,2665651103662089,2665651103662111,2665651103662120,2665651103662088,2665651103662081,2665651103662101,2665651103662112,2665651103662085,2665651103662119,2665651103662085,2665651103662081,2665651103662114,2665651103662081,2665651103662082,2665651103662110,2665651103662087,2665651103662086,2665651103662081,2665651103662111,2665651103662084,2665651103662081,2665651103662082,2665651103662081,2665651103662081,2665651103662090,2665651103662169,2665651103662122,2665651103662113,2665651103662090,2665651103662093,2665651103662117,2665651103662083,2665651103662087,2665651103662111,2665651103662090,2665651103662087,2665651103662082] = 248018141970432 := by decide +kernel
theorem c43 : K 248018141970432 [34596266900] [274434,274434,40872779887,124006609,124006418,10412697387017,124006433,124006414,10477106438197,10477106438154,10412697387075,2385271108731011,10412697387252,687212789934129194] = 248018143019008 := by decide +kernel
theorem c44 : K 248018143019008 [34596266901,17298133451,34596266904] [275189,274433,159719450,2683329759477776,9317480726571,124006529,124006415,124006406,124006409,159719426,124006421,2683329759477763,124006490,124006422,124006414,159719478,2683329759477823,9317480726587] = 248018147213312 := by decide +kernel
theorem c45 : K 248018147213312 [34596266905,17298133453,8649066727] [] = 248018154553344 := by decide +kernel
theorem c46 : K 248018154553344 [1081133341,540566671,67570834] [483329,274437,274433,483348,483348,159719434,483356,483337,10412697387027,483374,483355,483329,483339,483345,483329,483339,483340,483366,483342,483329,483339,483342,483340,483347,483337,483329,483346,483337,483386,483343,483329,483339,483340,483343,483337,483329,483346,483337,483353,483330,483346,483342,483407,483560,274438,483350,483329,483346,483329,483364,274434,274436,483342,483353,483337,483329,483377,274435,274435,483356,483330,483400,274436,274434,124006464,124006410,124006401,124006424,483335,622592] = 248018792087552 := by decide +kernel
theorem c47 : K 248018792087552 [270283340,2162266728] [204801,204803,204801,270338,270339,270337,2665646557036556,622613,483329,622613,483330,622609,483331,622597,10412663832578,270338,274434,274434,159658033,124006409,124006412,124006422,40926195772,40926195720,10412680609843,10412680609817,622594,483329,270340,274433,274433,10412663832577,88285185,622593,274437,274433,335876,10412697387010,483329,682406687153389586,88285187,88285186,31763669001,622640,483329,88285188,483329,622613,483331,622597,2665650852003847,622611,483330,483337,622593,622614,483337,88285189,483352,622593,88285189,622617,622615,31763668994,622609,31763668995,622597,483329] = 248018943082496 := by decide +kernel
theorem c48 : K 248018943082496 [2162266729] [2665651103662082,274436,274434,335876,335873,10412697387010,10412697387016,335923,335873,10412697387015,159657989,10412697387011,159658015,159657999,124006409,335876,335873,10412697387010,124006432,10412697387011,335877,335873,10412697387024,40926195772,40926195741,40926195720,10412697387018,335879,335873,2665650852003872,2665650852003884,687212794212319233,2385275386921003,2385275386920970,2665650852003843,623612] = 248018959859712 := by decide +kernel
theorem c49 : K 248018959859712 [1081133365,540566683,135141671,67570836,270283348] [483329,274437,274433,335878,335873,622611,483331,622597,2665651103662087,2665651103662082,622593,483329,2665651103662081,622607,483330,483329,483339,2665651103662085,622596,483340,483337,483329,483346,483337,622599,622612,622607,622609,483329,2665651103662085,483335,483350,483349,483330,483353,483335,2665651103662123,2665651103662105,483330,622593,2665651103662087,2665651103662121,2665651103662105,622594,2665651103662082,2665651103662083,483329,274438,622610,483330,483329,483355,483337,483329,622593,622608,622613,622607,483329,274434,274436,483342,159658014,483330,483395,622593,274436,274434,622618,622603,622631,124006402,622593,622609,124006403,622602,483329,40674328576,204801,204802,204802,270338,270338,270338,40674328605,40674328623,40674328601,40674328578,270339,270338,274433,159588353,31745908739,10412681658414,10412681658393,159588354,10412681658370,40674328578,270339,274433,40926126081,40674328577,40674328577] = 248020000047104 := by decide +kernel
theorem c50 : K 248020000047104 [1081133396] [88285185,88285186,274436,274434,335875,40674328578,335890,124067843,40674328619,88285187,88285186,10477123149852,10477123149832,40674328586,40674328578,40674328577,40674328654,40674328578,88285189,88285240,2665651103662120,2665651103662124,2665651103662105,40674328579,40674328578,274437,274433,335876,124067843,8131517358123,40890474498,31762685954,40890474516,31762685955,40890474501,10412681658375,10412681658370,40890474499,40890474499,40890474515,10477123149827,40890474501,40890474508,175854699272611102722,10412681658370,40890474514,40890474682,40890474535,40890474598,40890474519,40890474503,40890474589,40890474534,40890474515,40890474514] = 248020033601536 := by decide +kernel
theorem c51 : K 248020033601536 [1081133397,540566699,135141675,33785419,8446355] [40674328578,274436,274434,335876,335874,10477124132891,10477124132872,40674328586,10477124132866,10477124132865,40674328577,40674328577,10477124132883,10477124132865,10477124132875,40674328581,10477124132871,40674328578,10477124132868,40674328730,40674328578,10477124132869,10477124132955,10477124132872,2385275638579323,2385275638579218,10477124132871,10477124132914,10477124132872,10477124132868,2385275638579242,2385275638579218,2385275638579210,40674328578,40674328578,40674328577,274438,40674328604,40674328697,40674328578,274434,274436,274640,274435,10412681658432,10412681658420,10412681658401,10412681658373,10412681658380,40674328582,40674328578,622593,483329,40674328577] = 248025771409408 := by decide +kernel
theorem c52 : K 248025771409408 [2111589,1055795,263949,131975,263952,527906,4223256] [344065,204806,204801,344080,483340,483329,159727626,483330,483329,10412699484186,483332,622593,40674328578,483329,622610,483330,483329,40674328578,87302158,483340,483329,40889491466,483330,483329,2665650852003866,483332,344069,483337,483348,483337,483329,483372,344069,483351,483330,483395,344069,124076086,124076042,124076033,124076056,483335,483356,483338,483329,622598,40674328578,483329,204802,204801,204804,87302150,344069,483338,483355,344069,40889491475,483330,483390,344069,124076082,124076046,124076033,124076050,483336,483354,483342,483329,87302151,87302148,40890474515,483330,483390,159588353,344069,2665650852003842,159588377,124076034,124076033,159588369,124076035,2665650852003845,159588354,483329,159588393,483330,483329,87302155,87302147,31762686002,31762685966,31762685953,31762685970,40889491467,2665651103662082,10477123149859,10477123149832,10477123149825,10477123149849,2665651103662085,10477123149829,2665651103662082,10477123149826,10412663832578,10412663832578,10412663832639,10412663832581,483330,622593,40674328578,483329,274433,339969,204806,204801,270342,622628,483330,483329,40674328578,692226,622593,135168] = 248704376242176 := by decide +kernel
theorem c53 : K 248704376242176 [33786056] [200708,266246,266243,692225,266244,692225,266243,483329,266244,483374,483356,483355,274438,483347,483398,483357,483351,483366,692225,274438,45489598572,692460,274437,274433,692236,692275,124006402,124006418,692225,692265,124006401,692252,692255,692258,692249,692240,692235,692245,692293,483329,274437,274433,483344,483329,483339,692232,483341,692232,692240,483331,692256,692229,483338,483349,483329,692225,483351,692232,692262,483329,274438,692225,274435,274436,483329] = 248705449984000 := by decide +kernel
theorem c54 : K 248705449984000 [33786057,135144232,270288466] [200708,204803,159518721,266242,266244,266242,159518721,483329,266244,483359,483398,483357,483351,483366,159518721,274437,274433,483342,159518733,159518739,159518756,483329,159518736,483330,483337,159518721,159518742,483337,159518744,483343,274438,159518770,159518808,159518749,159518731,159518738,159518725,159518742,159518736,159518749,159518725,274441,274434,40872579128,40872579109,124006411,124006423,124006420,10477106237470,10477106237480,159519024,483329,274437,274433,159518733,483330,483329,483339,159518730,483340,483337,483329,483346,483337,159518727,159518740,159518735,159518737,483329,159518738,483330,483329,483355,483337,483329,159518721,159518736,159518741,159518735,483329,274438,274434,159518721,274436,483329,692225,200705,204802,266244,266242,266243,266245,266242,266243,266244] = 248706926379008 := by decide +kernel
theorem c55 : K 248706926379008 [4324615472] [] = 248706934767616 := by decide +kernel
theorem c56 : K 248706934767616 [4324615473] [274438,274923,274433] = 248706943156224 := by decide +kernel
theorem c57 : K 248706943156224 [4324615474] [274437,274887,274434] = 248706951544832 := by decide +kernel
theorem c58 : K 248706951544832 [4324615475] [274437,274433] = 248706959933440 := by decide +kernel
theorem c59 : K 248706959933440 [4324615476] [274436,274981,274435] = 248706968322048 := by decide +kernel
theorem c60 : K 248706968322048 [4324615477,2162307739,540576935,67572117,270288472] [274436,274434,275267,274433,274942,274434,274435,274436,274437,692225,200705,204802,204801,266243,123936770,266243,266244] = 248707731685376 := by decide +kernel
theorem c61 : K 248707731685376 [2162307784] [692299,692273,692236,692275,692311,692244,692265,692238,692238,692261,692255,692258,692249,692240,692235,692245,692293,274438,177483809,692945] = 248707748462592 := by decide +kernel
theorem c62 : K 248707748462592 [2162307785] [274438,177483832,177483828,693155,274437,274433,692234,692441,692245,692267,692270,692269,692242,692235,692253,692284,692242] = 248707765239808 := by decide +kernel
theorem c63 : K 248707765239808 [2162307786] [274437,177483961,177483788,177483790,177483809,177483792,177483787,177483794,177483800,693055,274436,274434,692251,692251,692234,692316,692250,692240,692242,692235,692255,692244,692269,692274,692242,692248,692244] = 248707782017024 := by decide +kernel
theorem c64 : K 248707782017024 [2162307787,540576947,135144237,67572119,16893030,270288496] [274437,274433,692308,692239,692242,692235,692254,692249,692234,692311,692254,692242,692245,692250,692249,692243,692244,692234,274441,692225,274435,274436,274437,483328,200705,204801,204801,266244] = 248710952910848 := by decide +kernel
theorem c65 : K 248710952910848 [2162307976] [483362,483356,483351,692225,692316,692251,692255,692258,692249,692240,692235,483335,483344,483329,483339,692232,483341,692232,692240,483331,692256,692229,483338,483349,483329,692225,483351,692232,692262,483329,274438,483347,483357,483345,177483777,177483817,483329,483844,483344,483329,483339,483340,483343,483337,483329,483346,483337,483353,483330,483346,483342,483407,483349,483329,483355,483337,483329,483356,483330,483400,692225] = 248710969688064 := by decide +kernel
theorem c66 : K 248710969688064 [4324615954] [274437,177483882,177483809,177483814,177483781,124006624,124006401,124006411,124006417,124006401,124006411,124006412,124006438,45489598504,45489598477,45489598473,45489598499,45489598522,693086] = 248710978076672 := by decide +kernel
theorem c67 : K 248710978076672 [4324615955,1081153989,540576995,135144249,67572125,33786063] [274437,274433,692269,692269,692242,692235,124006408,124006424,124006402,124006418,124006414,692225,692250,692240,692242,692235,124006407,692308,692239,692242,692235,692254,692249,692234,692311,692254,692242,692245,692250,692249,692243,692244,692234,483332,274437,274433,483356,692235,692247,483331,692246,483338,483350,483338,483329,483352,692231,692247,483331,692233,692244,483331,692265,692229,483338,274438,692225,274435,274436,483329] = 248712966176768 := by decide +kernel
theorem c68 : K 248712966176768 [16893032,135144264,270288530,2162308248] [204804,88215553,88215568,483340,88215557,483342,88215557,31763599382,31763599361,483329,692239,483359,692225,88215557,483342,88215557,31763599396,692232,483329,692290,88215557,692278,88215557,692269,88215557,692240,692233,692238,483347,204803,40890404865,40890404880,483346,40890404870,40890404870,483336,40890404869,10477124063255,10477124063233,483334,483372,483349,483357,483407,40890404881,40890404925,40890404936,40890404872,40890404919,40890404951,40890404876,40890404879,40890404888,40890404882,483334,692225,204800,204800] = 248715533090816 := by decide +kernel
theorem c69 : K 248715533090816 [4324616498] [177414715,177414161,177414152,177414181,177414175,177414178,177414162,177414149,177414166,177414177,177414193,177414162,177414177,177414182,177414167,177414160,177414155,177414176,177414149,177414168,177414204] = 248715541479424 := by decide +kernel
theorem c70 : K 248715541479424 [4324616499] [159715438,159715488,45149917185,159715479,159715494,45149917214] = 248715549868032 := by decide +kernel
theorem c71 : K 248715549868032 [4324616500] [123936825,123936779,123936769,123936779,123936796,123936812,123936779,123936769,123936779,123936780,123936961,123936790,123936769,123936781,123936769,123936799,45489528973,45489528861,45489528910,45489528846,45489528841,45489528867,45489529156,45489528857,45489528850,45489528841,45489528882] = 248715558256640 := by decide +kernel
theorem c72 : K 248715558256640 [34596932008] [159715524,159715617,11576600236033,159715601,159715785,11576600236033] = 248715559305216 := by decide +kernel
theorem c73 : K 248715559305216 [34596932009,17298466005,8649233003,69193864032] [159716098,159715777] = 248715567169536 := by decide +kernel
theorem c74 : K 248715567169536 [69193864033,34596932017,17298466009,8649233005,4324616503] [159715377,159715333,159715350] = 248715583422464 := by decide +kernel
theorem c75 : K 248715583422464 [2162308252] [] = 248715600199680 := by decide +kernel
theorem c76 : K 248715600199680 [2162308253] [] = 248715616976896 := by decide +kernel
theorem c77 : K 248715616976896 [1081154127,67572133,270288536] [693311,204800] = 248716321619968 := by decide +kernel
theorem c78 : K 248716321619968 [1081154148,2162308298] [204801,204801,159715347,45542084609,692362,692239,692242,159715364,692225,692229,692269,692290,159715330,692225,692265,692316,692250,692240,692242,692235,692253,692269,692242,123936769,123936792,159715330,45542084609,123936842,123936788,123936770,123936786,123936782,692225,692255,123936769,692251,692261,159715330,692225,692265,692316,692250,692240,692242,692235,123936775,123936799,123936770,692225,692264,692242,123936769] = 248716371951616 := by decide +kernel
theorem c79 : K 248716371951616 [2162308299] [159715363,45542084609,692605,692260,159715330,692225,692265,692316,692250,692240,692242,692235,692269,159715330,692225,692240,692317,692239,692242,692235,692254,692254,692240,692235,159715336,692225,692303,692239,692242,692235,692304,692247,692244,692251,692234,692311,692249,692242,692240,692250,692244,692243,692244,692234] = 248716388728832 := by decide +kernel
theorem c80 : K 248716388728832 [1081154150] [692812,692303,692234,692266,692269,692242,692265,692264,692242,692243,692244,692383,692244,692269,692242,692245,692258,692250,692297,692249,692242,692240,692250,692244,692243,692244,692234,692250] = 248716422283264 := by decide +kernel
theorem c81 : K 248716422283264 [1081154151,135144269,67572135,16893034,270288560] [692467,692263,692264,692242,692243,692244,692305,692249,692242,692240,692250,692244,692243,692244,692234,692306,692241,692244,692252,692243,692244,692234,692244,692250,692260,692243,483328,204800] = 248719542845440 := by decide +kernel
theorem c82 : K 248719542845440 [540577122] [204801,204801,483350,483329,483339,159715342,483330,483329,483339,159715338,483340,483337,483329,483346,483337,483495,483351,692235,483346,692232,692240,483331,159715336,692225,692303,692239,692242,692235,483335,692248,483331,692268,692229,159715356,159715343,159715345,692225,692248,692247,692268,692247,692234,692246,483338,483350,483338,483329,483352,692231,692242,483331,692233,692244,483331,692260,692229,483338] = 248719609954304 := by decide +kernel
theorem c83 : K 248719609954304 [2162308492] [483354,483329,483341,483329,483359,483345,483329,483337,483348,483337,483329,483372,483346,483329,483350,483337,483329,483351,483330,483395,483580,483356,483338,483329,692230,483352,483329,483350,483337,483329,483351,483330,483395,692225,483356,483330,692225,692264,692242,483329,692296,692249,692242,692240,692250,692244,692243,692244,692234,483332,692260,483331,692233] = 248719626731520 := by decide +kernel
theorem c84 : K 248719626731520 [2162308493,1081154247,135144281,67572141,33786071] [692482,692295,692249,692242,692240,692250,692244,692243,692244,692234,692271,692239,692250,692272,692229,692316,692242,692243,692244,692234,692260,692229,692252,692240,692260,692253,483329] = 248721556111360 := by decide +kernel
theorem c85 : K 248721556111360 [4223259,2111630] [204806,204801,483373,177414161,483358,483392,483460,692225,204803,204801,204803,692243,483357,692253,692263,692265,692243,483329,204804,204801,204802,692255,692244,692274,692253,123936801,123936778,123936769,692230,692257,123936771,692233,692248,692253,123936769,483329,274432] = 248747325915136 := by decide +kernel
theorem c86 : K 248747325915136 [33786096] [204803,483366,483342,483329,483357,483342,483329,483429,483357,274438,177414145,177414161,177414152,483337,483347,177414152,177414162,177414152,177414178,177414172,177414177,483329,177414159,483348,274438,159715341,45149917185,483347,483352,483330,159715342,483529,483374,274438,124006652,124006401,159715338,124006402,124006401,124006422,124006409,124006401,124006532,124006415,124006410,124006401,124006424,483442,274438,692242] = 248748399656960 := by decide +kernel
theorem c87 : K 248748399656960 [33786097,16893049,8446525,4223263,131977,527912,4223304,16893220,135145768,270291538] [204803,204804,270342,692239,483329,159715359,692225,692240,692264,692264,692242,483329,692240,483347,274438,159715351,692225,692240,692305,692249,692242,692240,692250,124006425,692232,159715330,692225,692291,692249,692242,124006401,692243,124006403,692233,692244,124006403,692252,692253,692260,692243,483329,274438,204825,204803,270342,692255,692229,692267,692239,692250,692277,159715338,159715349,159715343,692225,692263,692239,692250,692302,692242,692243,692244,692234,692260,692229,692260,692239,692264,692253,274438,123936769,123936796,123936778,123936769,692230,692252,123936771,692233,692243,692253,123936769,274438,692250,483329,204806,204801,270342,622593,688129,135168,135168,200705,200706,266244,266242,622593,266245,266242,622593,266244] = 249119243239424 := by decide +kernel
theorem c88 : K 249119243239424 [1081166156] [22601207809,274438,622615,622680,622606,622601,622614,622618,274442,274434,159658019,623186] = 249119276793856 := by decide +kernel
theorem c89 : K 249119276793856 [1081166157,540583079,270291540] [274438,622755,622633,622600,622613,622630,622608,622612,622597,622608,274435,274435,159658239,159657989,159658006,159658062,159658004,159657999,159658001,159657996,159658008,159657998,623097,274437,274433,622605,622620,622604,622610,622640,622628,622604,622599,274438,274434,622593,274436,274437,200705,200706,204802,177344513,266243,266245,177344513,266243,266244] = 249119511674880 := by decide +kernel
theorem c90 : K 249119511674880 [1081166164] [22601207809,274438,45435981853,177345134,274437,274433,177344521,177344730,177344557,177344557,177344530,177344523,177344539,177344550,177344535,177344561,177344538] = 249119545229312 := by decide +kernel
theorem c91 : K 249119545229312 [4324664660] [274436,45435982025,45435981847,45435981840,45435981835,45435981856,45435981829,45435981847,45435981838,177345384] = 249119553617920 := by decide +kernel
theorem c92 : K 249119553617920 [4324664661,2162332331,540583083,135145771,33786443,135145776,270291554] [274436,274434,177344593,177344538,177344528,177344530,177344523,177344543,177344532,177344599,177344527,177344530,177344523,177344542,177344537,177344522,177344599,177344542,177344530,177344533,177344538,177344537,177344531,177344532,177344522,274440,274433,177344541,177344535,177344522,177344567,177344532,177344538,177344570,177344517,274447,177344513,274435,274436,274437,622593,200705,204801,123867137,266244] = 249121390723072 := by decide +kernel
theorem c93 : K 249121390723072 [1081166220] [22601207809,274438,622679,622755,622633,622600,622613,622630,622608,622612,622597,622608,274436,274434,159658134,159658033,159658020,159657999,159658001,31745773571,31745773582,31745773569,31745773579,31745773582,31745773580,31745773587,31745773577,31745773569,31745773586,31745773577,31745773626,10477106237456,10477106237441,10477106237451,10477106237453,10477106237447,10477106237518,10477106237519,623097] = 249121424277504 := by decide +kernel
theorem c94 : K 249121424277504 [1081166221,540583111,270291556,2162332456] [123867137,274437,274433,622611,123867161,622603,622603,123867137,622607,123867138,622593,622608,123867154,123867146,123867137,123867160,622599,622610,622604,622599,123867137,274438,274434,622593,274436,123867137,200705,204801,45489459201,266244,22601207808] = 249121675935744 := by decide +kernel
theorem c95 : K 249121675935744 [8649329828] [274436,11645337342570,11645337341965,11645337341961,11645337341987,11645337342010] = 249121680130048 := by decide +kernel
theorem c96 : K 249121680130048 [8649329829] [274436,274434,11645337342251,11645337341965,11645337341961,11645337341987,11645337342010,11645337341953] = 249121684324352 := by decide +kernel
theorem c97 : K 249121684324352 [4324664915,1081166229,540583115,135145779,33786445,270291568,2162332552] [274437,274433,11645337342137,11645337342033,11645337341986,11645337342026,45489459906,274437,274433,45489459248,45489459231,45489459210,45489459233,45489459284,45489459230,45489459210,45489459207,45489459228,45489459210,45489459273,274438,45489459201,274435,274436,45489459201,622593,200705,204801,204801,266244,22601207808] = 249123286548480 := by decide +kernel
theorem c98 : K 249123286548480 [8649330212] [274436,622606,622601,622656,622634,622600,622613,622826,622605,622620,622604,622610,622640,622628,622604,622599] = 249123290742784 := by decide +kernel
theorem c99 : K 249123290742784 [8649330213,4324665107] [274436,274434,159658070,159658000,623709] = 249123303325696 := by decide +kernel
theorem c100 : K 249123303325696 [2162332554] [274437,622634,622606,622821,622611,622637,622603,622617,622597,622608,622672,622610,622604,622599,622622,274440,274435,159658199,159658008,159657998,159658052,159658002,159658002,159658010,623192] = 249123320102912 := by decide +kernel
theorem c101 : K 249123320102912 [2162332555,540583139,135145785,67572893,33786447,16893224,67572900,270291604,540583210] [274437,274433,622608,622610,622621,622604,622599,622660,622606,622624,274442,274434,622593,274436,274437,88215552,204802,88215553,88215568,622637,88215557,622608,88215563,622601,622597,622608,88215627,88215631,88215653,88215600,622696,622612,622608,88215563,622659,88215557,88215570,622606,622604,622599,622650,622603,622607,622597,622608,88215557,40890404915,40890404885,40890404879,622708,88215557,622618,622604,622599,88215557,622617,622615,622607,622604,204800,45453807616] = 249128168718336 := by decide +kernel
theorem c102 : K 249128168718336 [1081166422] [45453808237,45453807763,45453807710,45453807698,45453807680,45453807636,45453807635,45453807636,45453807626,45453807642,45453807721,45453807674,45453807693,45453807636,45453807650,45453807621] = 249128202272768 := by decide +kernel
theorem c103 : K 249128202272768 [1081166423,135145803,33786451] [45453807684,45453807832,45453807617,45453807788,45453807641,45453807634,45453807788,45453807700,45453807635,45453807632,45453807652,45453807645,622593] = 249129578004480 := by decide +kernel
theorem c104 : K 249129578004480 [67572904,270291620,540583242] [204802,31763599361,31763599376,31763599372,31763599361,10477124063246,10477124063233,622659,31763599365,622603,622607,31763599362,622593,622608,31763599366,622600,31763599362,622593,622608,31763599361,622610,31763599362,622593,31763599481,31763599369,31763599495,31763599383,31763599362,31763599504,31763599414,31763599370,31763599361,31763599384,31763599372,31763599375,31763599370,31763599361,31763599384,31763599367,31763599388,31763599370,31763599361,622598,622630,622603,622607,622597,622608,622842,622608,622635,622618,622604,622599,622606,622597,622608,622667,622605,622604,622599,622617,622615,622607,622604,31763599361,204800,11645355167744] = 249130316201984 := by decide +kernel
theorem c105 : K 249130316201984 [4324665944] [11645355168829] = 249130324590592 := by decide +kernel
theorem c106 : K 249130324590592 [4324665945] [11645355167794,11645355167753,11645355167944,11645355167753,11645355167751,11645355167908,11645355167886,11645355167825,11645355167754,11645355167751,11645355167772,11645355167754,11645355167753,11645355167770,11645355167754,11645355167751,11645355167772,11645355167754,11645355167748,11645355167787,11645355167754,11645355167751] = 249130332979200 := by decide +kernel
theorem c107 : K 249130332979200 [2162332973,1081166487,135145811,33786453,270291632] [11645355169254,622593,204800] = 249131859705856 := by decide +kernel
theorem c108 : K 249131859705856 [540583266,8649332272] [204801,204801,331787,622600,622620,622607,622637,622603,331779,177541144,176492567,124063768,45489655819,45221220386,45221220362,45221220354,622622,331781,622604,622610,331782,622603,177541127,622602,124063748,45489655809,622593,622620,622604,622599,622655,622601,622619,622632,622603,622607,622597,622608,622842,622608,622635,622618,622604,622599,622606,622597,622608,622667,622605,622604,622599,622617,622615,622607,622604] = 249131931009024 := by decide +kernel
theorem c109 : K 249131931009024 [8649332273,4324666137] [624100] = 249131943591936 := by decide +kernel
theorem c110 : K 249131943591936 [2162333069,1081166535,135145817,67572909,33786455] [622614,622635,622618,622604,622599,622799,622622,622602,622619,622604,622599,622655,622601,622619,622621,622597,622620,622597,622608,622667,622605,622604,622599,622617,622980,622610,622604,622599,622655,622601,622619,622626,622654,622610,622636,622601,622612] = 249133872971776 := by decide +kernel
theorem c111 : K 249133872971776 [8446614] [204805,204801,622614,622621,622597,622728,622633,622626,622607,622604,622615,622597,622650,622608,622607,622604,622609,622621,204802,204801,204804,159588492,159588376,159588378,159588392,159588361,623099,204804,204801,204802,622633,622625,622597,622623,622607,622604,622664,622615,622597,622624,622601,622612] = 249138167939072 := by decide +kernel
theorem c112 : K 249138167939072 [8446615,2111654,135145920,270291842] [204805,204801,204801,622615,622621,622669,622615,622601,622612,622619,274442,204800] = 249160045428736 := by decide +kernel
theorem c113 : K 249160045428736 [1081167372] [331789,622673,331781,622601,622620,622603,331788,622619,622630,622600,622597,622608,622608,622611,622597,274444,331779,45418352648,124063774,124063745,11645319712769,331859,159658006,159657996,124063746,159657985,11645319712790,11645319712777,159657991,159657995,159658005,159657999,331781,331982,45418352696,124063813,11645319712769,622847,274438,331781,622599,622604,622635,331794,622603,622635,622601,31745970178,622593,622608,622667,622605,622604,622599,622624,622616,622607,622604] = 249160078983168 := by decide +kernel
theorem c114 : K 249160078983168 [1081167373,540583687,270291844] [274438,331782,622600,622597,622608,622667,124063748,622629,622616,622615,622597,622645,622603,622607,622604,622604,622621,274438,622610,204806] = 249160313864192 := by decide +kernel
theorem c115 : K 249160313864192 [1081167380] [204803,270342,331779,124063767,331819,177541137,176492546,124063764,124063753,124063745,45489655809,45221220354,331842,177541132,45489655866,331877,177541164,176492588,176492545,124063748,45489655809,45221220354,274606,159588353,331781,177541136,159588353,159588364,159588373,159588367,45489655809,159588353,159588373,159588363,331791,159588363,159588373,159588367,177541121,159588353,124063748,45489655809,159588353,159588376,159588361,159588369,159588370,159588370,159588371,159588373,159588387,159588361,274441,331781,177541125,45489655851,331849,177541159,176492565,176492564,31745970192,31745970186,31745970177,31745970200,45489655815,11576618061860,11576618061834,11576618061825,11576618061855,11576618061834,11576618061826] = 249160347418624 := by decide +kernel
theorem c116 : K 249160347418624 [1081167381,540583691,135145923,33786481,16893241,8446621,4223311,263957,131979,65990] [274438,331782,177541197,176492580,176492545,176492575,176492546,124063748,45489655809,45221220354,274801,622623,204804,204803,270342,331781,622618,331782,622617,622606,622604,622599,622655,622601,622632,622615,622597,274446,331782,622605,622604,622599,177541151,177541125,622602,31728144388,11645319712769,622593,622610,622614,622607,622604,622659,622610,622597,622619,622601,622612,274438,622617,204805,204802,270342,331782,622616,177541141,177541136,622603,124063748,45489655809,622593,622624,622621,622664,622610,622601,622612,622614,274448,622628,622601,204812,204801,270342,692225,622593,483328] = 250138895319040 := by decide +kernel
theorem c117 : K 250138895319040 [1055856] [135170,135169,135169,200709,200705,200705,266244,22601207810,483329,274437,274433,692238,622593,622617,692229,622593,692238,622593,483329,274438,692225,622593,274436,483329,88215554,483329,204804,88215553,622613,483330,483329,622608,483341,483338,483329,483352,622599,622605,622604,622599,483329,88215557,483340,483342,483329,483346,40890404894,483330,483329,40890404881,483331,40890404874,483393,622593,88215557,622601,622619,483333,622617,483330,483329,622612,692225,622593,622616,622604,622599,45453807647,45453807621,622602,622601,622619,692229,622593,88215557,692234,622593,88215557,622624,688129,692229,622593,483329,204806,204801,622616,483330,483329,483358,483338,483329,622598,622608,622607,622604,483329,483358,483338,483329,177414150,177414177,483331,177414153,177414168,177414173,483329,622593,622614,622607,622604,622664,622615,622597,622624,622601,622612,483329,692225,622593,204804,204801,204802,622621,622597,692233,622593,622632,688129,692229,622593,622622,123936770,622593,622612,692225,622593,622612,688129,692229,622593,123936769,483329] = 250173255057408 := by decide +kernel
theorem c118 : K 250173255057408 [1055857,527929,263965,131983,16498,527968,1055938,4223756] [274433,204807,331789,331777,622600,483330,483329,622608,331778,331777,483343,483338,483329,483352,622599,331780,331777,622605,622604,622599,483329,622610,483330,483329,483353,483338,483329,622598,622603,622607,622604,483329,274438,177414145,331779,331777,177414163,159657985,177414145,159657998,177414145,159657985,331780,331777,177414177,177414149,483338,483356,483338,483329,177414150,177414172,483331,177414153,177414163,177414173,483329,622593,274438,331780,331777,622601,331789,331777,622610,622614,622607,622604,622659,622610,622597,622619,622601,622612,483329,274438,622628,483330,483329,692231,622593,204804,204803,270342,331780,331777,331781,331777,692233,622593,622617,622597,692233,622593,622622,688129,692229,622593,274438,123936769,622617,123936770,622593,622612,692225,622593,622607,688129,692229,622593,123936769,274438,622614,688129,622603,688129,483329,204806,204801,270342,344064,135169,135169,200710,200705,622632,622614,483335,200706,200705,204804,177344513,177344566,483329,622593,200708,200705,204802,622621,622633,123936770,622593,483335,70389760] = 252999343538176 := by decide +kernel
theorem c119 : K 252999343538176 [16895028] [204805,266246,266242,622593,266244,483329,88285201,483347,622593,88285189,622611,31763668994,622593,483335,70389780,45451776011,483348,40872579091,40872579083,483334,483434,622610,70389766,622622,622616,622607,622604,622609,31745773570,622593,31745773593,31745773578,31745773569,622598,622603,622607,622604,31745773569,622610,483335,70389766,204803,204804,266242,266243,266244,483329,88285189,87298059,45435981825,483348,45435981825,88285189,45184454658,483344,88285189,31763669029,31763669006,31763668993,483329,45435981846,40890474502,45435981825,40890474497,483343,40890474501,40890474517,10477124132909,10477124132872,10477124132865,483332,45435981851,45435981849,45435981839,45435981864,45435981853,11645337342007,11645337341987,11645337341962,11645337341959,11645337342021,483359,45435981830,622593] = 253001491021824 := by decide +kernel
theorem c120 : K 253001491021824 [16895029,8447515,2111879,263985,131993,65997,32999,4125,2063,129,65,528,1058,16944,271120,542242,4337944] [204805,204802,266244,266245,88285187,87298059,622616,622607,622604,45452890115,622676,88285189,622615,622597,88285197,622611,622601,622612,622617,87298059,622604,622621,45452890114,45452890135,45452890126,45452890128,622593,31763668997,622610,622597,622619,31763668994,622593,622612,31763668998,622610,31763668994,622593,622612,31763668993,622628,31763668994,622593,622622,45452890140,622593,622615,622627,622601,483335,344065,204806,204801,692253,622593,135173,135169,135170,200708,200705,200706,622644,688129,622603,688129,200709,200705,204801,123867137,70389762,70389762,204805,204802,266244,266245,88285187,70389766,88285189,88285204,622608,688129,692229,622593,70389787,31761567750,622607,688129,692229,622593,31761567748,622614,688129,622603,688129,70389766,204806,204801,266245,88285186,31745773575,87298052,31745773569,31745773569,622614,688129,692235,622593,31745773574,344065,204806,204801,622620,688129,483329,274433,339969,135174,135169,135169,69406727,274438,344065,204801,270337,335873,552961,618497,684033,483329,548865,614401,65536,131072] = 1233866794729472 := by decide +kernel
theorem c121 : K 1233866794729472 [17351780] [196613,552974,483339,548865,274438,483363,483347,483329,692225,552961,274437,274433,124006422,124006423,692232,552961,483329,548865,196612,483375,483347,483329,274438,483365,483347,483329,274442,274433,483372,483352,483337,483329,274438,274541,274434,124006432,124006414,274528,274433,124006421,124006428,124006402,483400,274437,274433,483348,483338,483329,483352,692231] = 1233868942213120 := by decide +kernel
theorem c122 : K 1233868942213120 [17351781,8675891,34703568,138814276,277628554] [552961,196612,692256,552961,552994,692232,692257,552961,274438,692476,552961,274437,274433,553002,552967,552977,692231,692254,692242,552961,274438,552980,552969,177483797,552961,177483790,553037,692225,274436,274434,692246,692244,692257,692243,141832193,692234,552964,483329,548865,204803,22600089617,483340,552961,483329,483367,483353,483372,692239,552961,552984,552969,692232,692236,692278,552961,552974,692232,692252,552961,692240,552961,692238,483347,548865,552992,483329,692225,692242,483358,552961,483329,204800] = 1233876861059072 := by decide +kernel
theorem c123 : K 1233876861059072 [1110514220] [204802,10467960553485,483346,10467960553478,10467960553478,483336,10467960553477,2682143777095703,2682143777095681,483334,483372,177414145,177414156,483342,177414157,177414198,483329,141762602,141762569,141762617,141762575,141762590,141762575,141762569,45507354689,45507354702,45507354648,45507354661,45507354643] = 1233876894613504 := by decide +kernel
theorem c124 : K 1233876894613504 [1110514221,555257111,69407139] [483329,483354,483329,483341,483329,483359,483345,483329,483337,483348,483337,483329,483372,483346,483329,483350,483337,483329,483351,483330,483395,483580,483356,483338,483329,483378,483383,483392,483460,692225] = 1233877532147712 := by decide +kernel
theorem c125 : K 1233877532147712 [17351785,8675893,4337947] [552961,204803,204803,204801,553006,552979,552967,552977,692231,692244,2965886496538626,2965886496538627,692251,692242,552961,2965886496538629,692244,692243,552961,2965886496538625,692247,123936776,123936792,123936769,123936790,123936777,123936769,123936791,123936770,123936835,692225,123936796,123936770,692225,692264,692242,123936769,692296,692249,692242,692240,692250,692244,692243,692244,692234,123936772,692260,123936771,692233,552961,553016,552977,552969,552977,692225,692252,692263,692265,692243,552961,552983,552969,552977,692225,692257,692243,552961,692252,552961,692240,483329,548865,204806,204801,692225,204803,204801,552961,483329] = 1233892564533248 := by decide +kernel
theorem c126 : K 1233892564533248 [1084487,542244,4337960,17351844] [274433,204807,552989,483329,483354,552961,483329,274452,177414145,177414156,483348,552961,483329,274454,483371,141832230,141832204,141832201,141832209,483329,552978,483329,274438,692225,204803,204804,270342,692237,483347,692247,692253,692260,692243,483329,274459,141762561,141762577,124006403,141762564,124006405,124006401,141762562,692225,692252,124006403,692233,141762561,124006401,692250,483329,274438,552961,483329,204806,204801,131072,135169,159449089,196611,177344544,177344525,483342,483352,177344520,159449089,177344513,274438,159449120,159449105,124006402,124006401,11645337341979,11645337341961,159449095,159449104,159449109,159449103,177344513,159449089,483329,274437,274433,177344536,159449089,177344513,159449102,177344513,159449089] = 1234006381166592 := by decide +kernel
theorem c127 : K 1234006381166592 [17351845] [196613,141692953,141692954,141692963,159449089,274437,274433,36309176334,159449108,159449105,159449093,159449134,159449104,159449109,159449103,141692929,159449089,274438,141692949,141692937,159449092,141692929,274435,274435,141692949,141692943,40872509455,40872509455,40872509464,141692929,159449089,141692929,196611,45507285033,45507285036,45507285034,274438,274688,274433,11649900744735,45507285176,274437,274433,45507285083,45507285055,274438,11649900744766,45507285168,274436,274434,11649900744836,45507285011,159449089] = 1234008528650240 := by decide +kernel
theorem c128 : K 1234008528650240 [8675923,69407392,138814786,277629574] [483329,196613,483356,483329,40872509455,483330,483329,483355,483337,483329,483475,483348,483338,483329,483352,159449095,274437,274433,159449111,483330,159449104,159449109,159449103,159449153,483329,159449117,483330,483329,159449105,483331,159449098,274438,159449104,159449136,159449102,124006402,124006401,159449104,159449168,159449106,159449100,159449095,274436,274434,40872509503,40872509451,124006412,124006417,124006414,124006401,124006418,10477106167853,10477106167816,10477106167809,10477106167833,10477106167821,10477106167815,159449158,483329,274437,274433,159449111,204804] = 1234013763141632 := by decide +kernel
theorem c129 : K 1234013763141632 [1110518300] [22600089602,22600089613,483346,40854683649,22600089605,40854683667,8131498344450,40854683649,483334,483372,483349,11636191657989,483342,11636191657989,2981210939850788,2981210939850761,483335,9299729448990,9299729449000,9299729449003,9299729448967,9299729448991,9299729448975,9299729448969,2982379170955368,2982379170955332,2982379170955280,2982379170955313,2982379170955283] = 1234013796696064 := by decide +kernel
theorem c130 : K 1234013796696064 [1110518301,555259151,69407394,277629580] [483329,483354,483329,483341,483329,483359,483345,483329,483337,483348,483337,483329,483372,483346,483329,483350,483337,483329,483351,483330,483395,483580,483356,483338,483329,483378,483383,483392,483460,159449088,204800] = 1234014568448000 := by decide +kernel
theorem c131 : K 1234014568448000 [555259162] [204803,204801,2984646913687553,159449108,159449107,159449093,159449170,159449115,159449115,159449109,159449103,159449105,159449093,159449129,159449099,159449109,159449103,159449100,159449103,159449112,159449106,159449636,483329,159449110,483330,483329,483350,483337,483329,159449089,159449099,159449109,159449103,483329,483350,483337,483329,483337,483355,483330,483390,159449089,159449104,159449109,159449103,159449148,159449109,159449099,159449122,159449097,159449105,159449106,483329,159449129,483330,483329] = 1234014635556864 := by decide +kernel
theorem c132 : K 1234014635556864 [555259163,138814791,138814792,277629586,1110518348,2221036698] [159449121,159449104,483334,483388,159449089,159449110,159449112,159449114,159449128,159449097,483332,204800,204801,2683312008200194,763791649033814017,159449089,2665651102679054,123936780,123936769,123936781,123936769,2665651102679066,123936772,159449089,2665651102679047,2665651102679059,159449092,2665651102679042,2665651102679043,123936769,159449106,123936770,123936769,2665651102679042,159450175] = 1234015424086016 := by decide +kernel
theorem c133 : K 1234015424086016 [2221036699,555259175,277629588,1110518356] [159449126,159449099,159449103,159449093,159449104,159449338,159449104,159449131,159449114,159449100,159449095,159449102,159449093,159449104,159449163,159449101,159449100,159449095,159449113,159449111,159449103,159449100,159449110,159449117,159449093,159449224,159449129,159449122,159449103,159449100,159449111,159449093,159449146,159449104,159449103,159449100,159449105,159449117,204800,204801,204802,764073124010524673,40854683680,40854683675,40854683669,40854683663,11498752704551,40854683711,11498752704533,40854683649,11498752704515,40854683670,40854683659,11498752704526,40854683673,40854683657,40854683665,11498752704513,40854683649,40854683676] = 1234015675744256 := by decide +kernel
theorem c134 : K 1234015675744256 [2221036714] [123936770,764055463105003521,10477088342041,10477088342017,10477088342057,10477088342083,10477088342232,10477088342371,10477088342067,10477088342024,10477088342017] = 1234015692521472 := by decide +kernel
theorem c135 : K 1234015692521472 [2221036715] [2947126079390080,2947126079389839,2947126079389756,2947126079389750,2947126079389716,2947126079389710,2947126079389704,2947126079389749,2947126079389752,2947126079389700,2947126079389703,2947126079389748,2947126079389716,2947126079389710,2947126079389704,2947126079389706,2947126079389698,2947126079389752,2947126079389710] = 1234015709298688 := by decide +kernel
theorem c136 : K 1234015709298688 [555259179,138814795,34703699,8675925,4337963,2168982] [159450012,483329,204804,204802,204801,195603004667058061315,159449112,483330,483329,483358,483338,483329,159449094,159449104,159449103,159449100,483329,483358,483338,483329,483355,483342,483329,483368,483338,483329,483405,159449089,159449110,159449103,159449100,159449160,159449111,159449093,159449120,159449097,159449108,483329,204806,204801,204802,204801,159449089,204804,204801,483329,274432] = 1234047183355904 := by decide +kernel
theorem c137 : K 1234047183355904 [4337966] [204806,483365,159449089,159449102,159449107,159449093,483335,274452,483362,40872509459,40872509451,483334,483434,159449106,274438,159449118,159449112,159449103,159449100,159449105,124006402,124006401,124006425,124006410,124006401,159449094,159449099,159449103,159449100,124006401,159449106,483335,274438,204802,204805,270342,483349,483368,483424,274454,40854683649,40854683664,40854683667,40854683669,40854683683,40854683657,483332,274459,124006574,124006410,124006401,124006422,124006414,124006401,124006435,124006410,124006401,124006472,483359,274438,159449089,204804,204803,270342,159449118,159449111,159449093,159449113,159449103,159449100,159449155,159449106,159449093,159449115,159449097,159449108,159449113,274438,123936769,159449124,123936770,123936769,274444,483329] = 1234055773290496 := by decide +kernel
theorem c138 : K 1234055773290496 [4337967,271123,135562,2169008,34704144] [204806,204801,692225,552960,131073,135170,135169,45255557121,123867138,45255557122,552961,204803,22600089603,552961,553006,552979,552967,552977,692231,11585458339842,552961,22600089605,692244,692243,552961,11585458339841,692247,8131498344456,8131498344472,8131498344449,2981210939850774,2981210939850761,692403,8131498344453,692264,692242,692243,692244,8131498344462,692240,692250,692244,8131498344451,692233,692244,8131498344451,8131498344457,692243,8131498344451,692233,692244,8131498344451,8131498344452,692260,8131498344451,692233,552961,553016,552977,552969,552977,692225,692252,692263,692265,692243,552961,552983,552969,552977,692225,692257,692243,552961,692252,552961,692240] = 1234494933696512 := by decide +kernel
theorem c139 : K 1234494933696512 [34704145,17352073] [204803,10467960553475,45255557122,195530943627919491104,45507354707,45255557122,45507354625,10467960553477,10467960553497,10467960553481,45507354628,45255557121,10467960553500,45255557121,2682143777095683,2682143777095704,2682143777095681,2682143777095897,2682143777095861,2682143777095710,2682143777095808,2682143777095769,2682143777095688,2682143777095681,2682143777095705,2682143777095693,2682143777095687,2682143777095686,2682143777095714,2682143777095688,2682143777095681,2682143777095705,2682143777095693,2682143777095687,2682143777095681,2682143777095731,2682143777095688,2682143777095681,2682143777095684,45255557122,45255557422,45255557122,45255557254,45255557122,45255557157,45255557141,692225,552961,45255557121] = 1234498154921984 := by decide +kernel
theorem c140 : K 1234498154921984 [8676037,4338019] [204805,204802,686930219974656002,686930219974656001,552961,552981,552970,552977,552969,552977,553014,552991,552993,552969,552977,552973,552975,553042,552996,552977,553292,552997,553006,552977,553041,552996,692225,45255557122,552961,204806,204801,692225,45255557122,552961,204805,204801] = 1234511039823872 := by decide +kernel
theorem c141 : K 1234511039823872 [1084505,542253,271127,33891,271136,542274,1084550] [274433,204807,552989,552969,552970,552999,552972,552969,552977,553065,552974,552970,552972,552969,552977,553009,552986,552994,274441,177414145,177414166,177414173,177414180,177414163,552961,552977,552969,552977,177414145,177414172,177414163,552961,177414167,552961,177414160,177414170,274438,11585458339842,11585458339842,11585458339963,11585458339842,11585458339872,11585458339861,552991,274438,552991,553001,552977,553036,552991,552983,552989,274439,692225,45255557122,552961,204805,204802,270342,552996,692225,45255557122,552961,692270,552961,45255557121,274438,204806,204801,483329,548865,135169,88145921,200710,204801,553019,483329,692225,200707,204801,204803,692278,483329,552961,483329] = 1236091587788800 := by decide +kernel
theorem c142 : K 1236091587788800 [34705632,138822532,2221160528] [552977,88145924,552961,31763529735,552970,483329,548865,88145930,483340,552961,483329,70389766,88145926,88145921,483337,88145936,11649900744705,31763529736,11649900744714,88145924,88145921,31763529736,31763529741,483351,88145924,483329,483339,483329,483339,88145937,483340,88145925,483342,88145925,31763529750,31763529729,483329,692225,552961,70389765,552961,88145924,552961,2081672704098319,692255,552961,31745773570,88145923,31745773569,31745773582,692232,36326932481,31745773571,552967,552981,552969,692232,88145925,692278,552961,88145925,692240,552961,692238,483329,548865,70389766,552986,483329,692225,70389763,70389763,483358,552961,483329,88145921,70389766,204817,88145934,88145921,483343,483342,88145926,88145922,31763529741,88145968,88145921,31763529734,483357,88145924,483329,483339,483329,483339,483340,88145933,483346,88145925,483340,88145925,31763529750,31763529729,483334,483350,88145935,10467708895233,483343,483342,177414145,88145925,177414206,88145924,88145921,31763529734,177414185,483329,88145924,483329,483342,177414152,177414160,483331,483362,177414145,88145925,483342,88145925,31763529764,177414152,483329] = 1236092946743296 := by decide +kernel
theorem c143 : K 1236092946743296 [4442321058] [88145934,88145921,9299730432006,141762619,88145924,141762561,11585491042306,141762570,141762593,88145926,88145923,141762567,141762598,88145923,88145922,9299730432050,9299730432007,141762567,88145930,141762571,141762569,88145932,141762598,88145925,141762575,141762569,45507354641,45507354643,10467708895236,10467708895234,2682143525437453,88145968,88145921,45507354677,88145924,45507354625,45507354661,45507354663,88145925,2982379171938315,45507354698,88145923,88145922,2982379171938381,45507354646,45507354670,88145925,45507354687,88145925,45507354643] = 1236092955131904 := by decide +kernel
theorem c144 : K 1236092955131904 [4442321059] [10467708895316,10467708895234,10467708895238,2682143525437443,2682143525437454,88145945,88145921,45182353409,88146014,764074218690510858,88145988,88145922,88146060,88145921,2965885976510466,88146039,88146035,88145923,88146071,88145922,11585222606850,88146000,88145921,2948216497897518,2948216497897493,88145986,88145991,88145979,88146007] = 1236092963520512 := by decide +kernel
theorem c145 : K 1236092963520512 [1110580265] [483329,483385,483339,483329,483339,10467708895242,483329,10467708895240,483330,483329,483339,10467708895242,88145924,88145921,483337,483406,483342,483337,483329,483346,483337,88145931,12819038513862662780289152,88145923,88145922,31763529783,31763529735,31763529740,45055624444346186793047,88145924,88145921,11585491042306,31763529730,31763529747,31763529730,31763529746,31763529742,2948220759375918,2948220759375893,483338,88145924,483329,195603004666538033155,483350,483329,483341,483329,483359,88145925,483337,483348,483337,483329,483372,88145925,483351,483330,483395,88145925,31763529782,31763529738,31763529729,31763529752,483335] = 1236092997074944 := by decide +kernel
theorem c146 : K 1236092997074944 [2221160532] [483363,483422,483348,483329,483341,483329,483359,483367,483352,10467708895238,483346,483349,483484,483347,483329,483337,483348,483337,483329,483372,483381,483359,10467708895238,10467708895238,483336,483356,483527,483347,483329,483350,483337,483329,483351,483330,483395,483389] = 1236093013852160 := by decide +kernel
theorem c147 : K 1236093013852160 [2221160533,1110580267,277645067,69411267,34705634] [10467708895285,2682143525437463,2682143525437441,484546,88145921,483363,88145925,483352,88145925,483353,88145925,31763529769,31763529738,31763529729,483334,692242,552960] = 1236094809014272 := by decide +kernel
theorem c148 : K 1236094809014272 [555290160] [204802,204801,692247,552961,552982,692237,692255,552961,88145925,40887386114,194372338687612682264,692339,552961,88145924,552961,2965886244880385,552977,692239,194373500871386464258,552961,88145925,552982,40350515204,552962,40350515204,45453738006,552961,45453737995,553042,692225,88145923,88145922,11585222606850,692240,692242,36326932481,552967,553003,552979,552967,552977,692231,88145925,692269,692242,552961,88145925,692244,692243,552961,692234,123936773,123936801,692225,692247,194372338687612682242,123936769,123936782,692232,692240,123936771,88145931,40887386114,194372338687612682308,123936769,123936788,123936770,123936786,123936782,692225,88145925,10481684447235,45453738016,194372338687612682242,8131499327500,8131499327489,8131499327499,8131499327500,2981210940833807,2981210940833801,2981210940833827,2965812945420328,2965812945420295,2965812945420291,2965812945420294,2965812945420292,692308,2965886244880387,8131499327490,2965886244880386,2965886244880387,123936769,88145924,123936769,2964804735336451,123936789,123936769,123936790,45453737992,123936791,123936770,123936835,692225,88145925,692264,692242,123936769,88145925,692240,692250,692244,8131499327491,692233,692244,8131499327491,123936772,552961] = 1236094876123136 := by decide +kernel
theorem c149 : K 1236094876123136 [4442321288] [552984,552969,553093,553000,552979,552967,552977,552981,552990,552975,552969,552974,552972,553003,552979,552975,553195,553010,552977,552969,552977,692225] = 1236094884511744 := by decide +kernel
theorem c150 : K 1236094884511744 [4442321289,2221160645] [692242,692278,692297,692347,692244,2965886244880386,2965886244880387,692251,692242,692461,692263,692264,692242,692243,692244,692305,692249,692242,692240,692250,692244,692243,692244,692234,692252,692263,692265,692243,552961] = 1236094909677568 := by decide +kernel
theorem c151 : K 1236094909677568 [1110580323,277645081,138822541,69411271,8676409] [552980,692232,692252,552961,692240,552961,692238,692459,552961,2965886244880387,692244,692243,552961,2965886244880385,552980,552969,552979,552975,553032,552987,692225,692301,692241,692244,692252,692243,692244,692234,692244,692250,552961,552978,552969,552977,692225,692257,692243,552961,692252,552961,692240,88145921,553006,552972,552969,552977,692225,88145925,692253,692260,692243,552961,88145925,692247,552961,692240,692250,483329,548865] = 1236100177723392 := by decide +kernel
theorem c152 : K 1236100177723392 [4338205] [204807,552984,483340,548865,177414171,552961,483344,548865,483416,483354,483338,483329,552966,483329,22601072657,552971,483329,22601072645,483342,552961,483329,552997,483329,552975,483329,11636192641029,483348,552961,483329,483376,483362,483371,483434,552978,483329,553007,483329,692225,204804,204803,692256,692247,483347,692258,483331,692233,692268,141762561,692244,141762583,141762569,141762577,692225,692257,692243,141762561,483329,22601072644,483377,692225,22601072645,483347,22601072645,692240,692260,8131499327491,692233,483329,692357,9299730432005,692253,692260,692243,9299730432006,692239,9299730432007,692244,692253,9299730432005,692247,9299730432001,692240,692250,483329,692248,692266,483329,552961,483329] = 1236108767657984 := by decide +kernel
theorem c153 : K 1236108767657984 [2169103,542276,1084554,34705760,69411522,2221168736,8884674948] [88145921,204806,204801,135193,40890335233,200710,204801,40890335272,40890335254,483335,200706,204801,204804,483405,40890335233,200708,204801,204802,40890335261,40890335273,123936770,123936769,483335,70389760,40890335232,204801,204801,266245,45435981839,483329,45435981835,40890335237,10481684447234,40890335317,40890335234,10477123993607,40890335259,40890335234,10477123993606,483349,40890335236,483329,764074236977610755,483360,40890335237,483339,40890335238,483337,40890335237,483375,45435981828,36308193282,40890335235,36308193281,36308193302,45435981837,45435981855,36308193281,40890335236,40890335234,40890335245,40890335351,2665650582650883,11576634638368,2665650582650912,2665650582650890,40890335240,11645337341953,11645337341966,11645337341961,11645337341987,40890335241,40890335235,40890335240,40890335241,40890335247,40890335233,40890335312,40890335233,763773987608264707,40890335289,40890335304,40890335240,40890335287,40890335319,40890335244,40890335247,40890335256] = 1236230658326528 := by decide +kernel
theorem c154 : K 1236230658326528 [8884674949,4442337475,1110584369] [45435981828,763788144055222277,11649899761665,763788144055222274,36291481609,45435981837,195530363094621552642,11649899761665,45435981825,763788144055222276,764069614737031183,763788144055222274,195530363094621552697,763788144055222317,763788144055222275,195602718587373158401,763788144055222274,11645337341953,11645337341966,11645337341961,11645337341987,11645337341959,763788144055222276,763788144055222275,195602420684364578817,763788144055222274,195602420684364578817,763788144055222350,763788144055222275,2947125559361537,763788144055222274,195530363094621552644,11576634638374,195530363094621552642,2947125559361539,40890335751,483329,45435981829,483329,50074369194698447454211,40890335250,483330,483329,483350,483337,483329,483351,483330,483395,40890335237,483337,40890335257,483330,483390,40890335238,40890335250,483330,40890335233,483387,40890335237,40890335253,40890335243,10477123993644,10477123993608,10477123993601,10477123993625,10477123993613,10477123993607,483329] = 1236230704463872 := by decide +kernel
theorem c155 : K 1236230704463872 [555292185,277646093,138823047,138823048,2221168784,8884675140] [45435981830,483389,45435981826,45435981841,483361,45435981827,45435981827,483357,45435981828,45435981826,45435981845,11645337342000,11645337341962,11645337341959,483329,40890335233,45435981830,204821,266245,40890335239,40890335233,11658773921793,687209358203879426,687209358203879430,36309176386,40890335236,40890335234,40890335235,40890335284,40890335235,764073133171015681,40890335239,40890335237,40890335254,40890335269,40890335235,40890335238,40890335237,40890335254,40890335233,40890335271,40890335233,195526140901016600578,40890335242,40890335282,40890335238,40890335270,40890335260,40890335241,40890335237,40890335248] = 1236231463632896 := by decide +kernel
theorem c156 : K 1236231463632896 [8884675141,4442337571] [266245,36309176321,687209358203879429,687209358203879425,45418287105,36309176321,687209358203879425,36309176329,11649899761677,45418287135,36309176321,36309176321,686927878932267013,687209358203879425,11498232676353,686927878932267009,687209358203879425,687209358203879547,687209358203879425,687209358203879425,687209358203879426,195602718587373158401,687209358203879425,140775426,140775448,140775427,140775430,140775428,687209358203879429,687209358203879425,687209358203879425,687209358203879426,11649614614529,687209358203879425,11649614614530,11649614614563,11649614614537,11649614614537,11649614614535,687209358203879430,687209358203879425,687209358203879425,687209358203879426,195602718587373158401,687209358203879425,2385271057612833,2385271057612810,2965895657029717,687209358203879509,687209358203879425,687209358203879425,687209358203879426,40620916737,687209358203879425,195526140901016600579,2947125559361537,195526140901016600655,40890335822] = 1236231476215808 := by decide +kernel
theorem c157 : K 1236231476215808 [2221168786] [36309176325,123936769,40890335236,123936769,195526140901016600578,40890335242,123936780,123936769,40890335242,123936770,123936769,123936799,40890335238,40890335241,123936770,123936769,40890335238,123936794,40890335237,40890335243,2682143778078739,2682143778078721,123936792,36309176323,2982388315656194,687209358203879427,687209358203879427,2946026047733761,2946026047733762,40620916750,2667841016102941,40620916741,40620916738,687209358203879428,686927878932267010,687209358203879434,687209358203879426,687209358203879445,686927878932267009,686927878932267009,40890336259] = 1236231492993024 := by decide +kernel
theorem c158 : K 1236231492993024 [2221168787,555292197,277646099,2221168800] [36309176325,36309176322,40890335235,40890335235,40890335241,36309176322,36309176337,40890335233,36309176321,40890335233,36309176321,36309176321,40890335351,40890335283,40890335253,40890335247,40890335353,40890335241,40890335253,40890335247,40890335233,40890335356,40890335297,40890335257,36309176331,36309176390,36309176324,36309176436,36309176323,36309176351,36309176385,36309176323,36309176336,36309176327,36309176382,36309176321,36309176351,40890335246,36309176326,40890335250,36309176322,204803] = 1236231727874048 := by decide +kernel
theorem c159 : K 1236231727874048 [4442337602] [204801,266245,10467994042379,11649900744709,11649900744741,11649900744743,11649900744705,11649900744705,10467994042379,11498501046273,11498501046275,11498501046273,11498501046274,755027166450810978,10467994042385,158662684,140775426,50074296256404202323969,140775466,140775459,140775433,140775427,140775427,140775431,763492508606009345,10467994042392,176488449,158662680,50074296256404202323977,45255819266,44628770919,44628770827,2965895657029634,10421269757978,10421269757984,10467994042403,2947125827731474,2947125827731457,194301724752325246978,2965899951996932,2947125827731457,10421286469657,10421286469664,2947125827731474] = 1236231736262656 := by decide +kernel
theorem c160 : K 1236231736262656 [4442337603] [266246,11649900744704,11649900744705,759266874697646082,10467961536517,2683321168691203,50055922732177007116367,2948220759375918,2948220759375893,763492508606009354,10467961536515,10467961536515,10467961536526,2685433218859023,10467961536513,2685433218859018,10467961536513,10467961536513,195531229646988443651,10467961536516,10467961536513,2947125827731459,10467961536641,10467961536611,10467961536525,10467961536590,10467961536576,10467961536537,10467961536521,10467961536529,10467961536530] = 1236231744651264 := by decide +kernel
theorem c161 : K 1236231744651264 [2221168802] [123936770,11649900744707,123936769,2947125827731462,10467994042369,123936775,176488469,2947125827731457,2947125827731458,123936769,2947125827731457,123936789,123936769,123936777,123936788,123936777,123936769,123936812,123936782,123936780,123936795,123936791,123936777,123936769,123936777,123936795,123936770,123936830,123937002,11649900744708,11649900744706,194372937912843173890,2682143778078725,2682143778078720,2682143778078721,11649900744705,2682143778078742,2682143778078721,2682143778078937,2682143778078901,2682143778078750,2682143778078848,2682143778078809,2682143778078728,2682143778078721,2682143778078745,2682143778078733,2682143778078727,2682143778078726,2682143778078754,2682143778078728,2682143778078721,2682143778078745,2682143778078733,2682143778078727,2682143778078721] = 1236231761428480 := by decide +kernel
theorem c162 : K 1236231761428480 [2221168803] [11649900744709,11649900744706,11649900744741,10467994042390,45037321814365302947841,11649900744705,764056562096603138,764056562096603140,11649900744705,764056562096603138,11649900744705,11649900744705] = 1236231778205696 := by decide +kernel
theorem c163 : K 1236231778205696 [555292201] [11649900744710,11649900744833,11649900744723,11649900744797,11649900744707,11649900744831,11649900744707,11649900744735,11649900744783,11649900744705,11649900744740] = 1236231845314560 := by decide +kernel
theorem c164 : K 1236231845314560 [8884675232] [10467994042381,50074296256404202323977,10467994042450,11649900744709,11649900744738,11649900744741,10467994042380,50074296256404202323983,10467994042553,158662673,50074296256404202323969,10467994042576,158662702,158662665,50074296256404202323972] = 1236231849508864 := by decide +kernel
theorem c165 : K 1236231849508864 [8884675233] [10467994042384,11649900744709,11649900744738,11649900744741,11649900744705,10467994042379,176488449,50074296256404202323985,10467994042538,763791644453830663,50074296256404202323969,2685506451472386,10467994042546,50074296256404202324028] = 1236231853703168 := by decide +kernel
theorem c166 : K 1236231853703168 [4442337617,2221168809] [11649900744710,10467994042382,176488449,50074296256404202323984,45255819266,10467994042526,176488449,11649900744705,45255819266,11649900744772,11649900744762,10467994042412,176488449,158662684,158662660,158662673,50074296256404202323969,45255819266,11649900745169,10467994042389,176488449,11649900744705,45255819266,11649900744772,11649900744762,11649900744705,10467994042418,176488491,176488449,158662659,50074296256404202323969,45255819266] = 1236231878868992 := by decide +kernel
theorem c167 : K 1236231878868992 [1110584405,555292203,138823051,34705763,17352882,555292256] [11649900744710,11649900744728,10467994042387,176488465,176488478,11649900744705,11649900744762,45255819265,11649900744744,11649900744758,11649900745015,40890335263,483328,204801,204801,266247,40890335244,483330,483329,483339,40890335242,40890335233,483346,176488449,483346,176488455,176488450,2684411553316867,2947121499406385,2947121499406359,763792748578930690,483329,12819038513861567563563011,40890335237,40890335233,177475585,2684411553316867,177475585,763792748578930690,483329,12819038513861567563563011,141824003,45507416065,40890335236,40890335234,2948225339359233,40890335233,10477123993603,2948225339359233,10477123993601,2948225339359234,483329,195603004666806403075,40890335247,483330,483329,40890335248,483341,483338,483329,483352,483354,483333,483329,483345,483342,483377,40890335237,483340,483342,483329,483346,40890335262,483330,483329,40890335249,483331,40890335242,483393,40890335238,40890335254,483330,483329,40890335249,483331,40890335242,40890335233,483396,40890335237,40890335241,483369] = 1236235536302080 := by decide +kernel
theorem c168 : K 1236235536302080 [4442338056] [266246,483347,483329,483346,483354,483345,483329,483350,483337,483329,483351,483330,483395,141824003,45507416065,483581,195603004666806403075,483349,483329,483358,483338,483329,483364,483333,483329,483390,266245,483346,483329,483350,483337,483329,483351,483330,483395,177475585,141824003,45507416065,2948225339359421,2948225339359281,2948225339359253,2948225339359245,2948225339359254,483333,195603004666806403075,483356,483338,483329,483355,483342,483329,483368,483338,483329,483405] = 1236235544690688 := by decide +kernel
theorem c169 : K 1236235544690688 [4442338057,2221169029,1110584515] [266246,483346,483350,483330,483380,483355,483330,177475585,177475624,177475602,483329,141824003,45507416065,2948225339359352,2948225339359236,483329,195603004666806403075,483362,483333,483329,483372,483338,483329,483365,483330,483403,266247,177475906,177475609,177475602,177475600,177475610,177475604,177475603,177475604,177475594,141824006,45507416065,2948225339359329,2948225339359235,2948225339359236,36362784772,11649954353153,764056562364973063,2667849874276382,2667849874276389,2667849874276365,2667849874276369,764056562364973067,764056562364973059,764056562364973060,195603004666806403075,483654] = 1236235603410944 := by decide +kernel
theorem c170 : K 1236235603410944 [277646129,138823065,69411533,34705767,138823072,277646146] [40890335233,40890335256,483330,483329,483353,483338,483329,483359,483333,483329,483385,40890335237,483345,483342,483329,40890335265,483330,483329,483400,40890335238,40890335264,483330,483329,40890335236,483398,40890335237,40890335250,40890335237,10477123993642,10477123993601,483358,40890335268,483330,483329,204807,266249,483365,483347,483329,266251,483399,483354,483338,483329,266251,483397,483360,483333,483329,266252,141824034,140775489,140775428,483492] = 1236238019330048 := by decide +kernel
theorem c171 : K 1236238019330048 [277646147] [10467961536529,483347,10467961536518,10467961536518,483336,10467961536517,2682143778078743,2682143778078721,483335,483373,483362,483371,483434,483377,483370,483360,483434,483978,483399] = 1236238153547776 := by decide +kernel
theorem c172 : K 1236238153547776 [277646148] [204801,204804,266245,177475598,45507416081,483348,483352,483342,483329,266246,177475597,45507416087,483347,483369,483338,483329,266250,177475606,141824003,45507416065,140775481,140775434,140775427,140775429,11649954353153,483474] = 1236238287765504 := by decide +kernel
theorem c173 : K 1236238287765504 [277646149,138823075] [10467961536517,483368,483349,483368,483424,483393,10467961536517,483355,10467961536518,10467961536519,483343,10467961536517,10467961536533,2682143778078765,2682143778078728,2682143778078721,483332,484177,483410] = 1236238690418688 := by decide +kernel
theorem c174 : K 1236238690418688 [34705769] [204804,204803,266246,483387,483363,483330,266247,36291481648,483629,10467961536517,483376,10467961536517,483355,10467961536518,10467961536519,483343,10467961536517,10467961536533,2682143778078765,2682143778078728,2682143778078721,483332,10467961536534,484152,483409] = 1236239764160512 := by decide +kernel
theorem c175 : K 1236239764160512 [277646160] [204801,204802,266247,177475626,141824009,45507416065,140775477,140775427,45506367533,45506367496,266372,123936799,123936773,123936769,177475621,123936771,177475593,141824003,45507416065,123936842,123936793,123936776,123936769,123936790] = 1236239898378240 := by decide +kernel
theorem c176 : K 1236239898378240 [277646161,138823081,69411541,34705771,8676443] [10467961536515,10467961536634,10467961536547,10467961536601,10467961536531,10467961536513,10467961536601,10467961536561,10467961536531,10467961536521,10467961536532,10467961536537,2682143778078747,2682143778078721,2682143778078933,2682143778078804,2682143778078728,2682143778078721,2682143778078871,2682143778078762,2682143778078728,2682143778078721,2682143778078724,2682143778078870,2682143778078793,2682143778078721,2682143778078755,2682143778078753,2682143778078721,2682143778078750,2682143778078771,2682143778078721,483514] = 1236246206611456 := by decide +kernel
theorem c177 : K 1236246206611456 [2169111,271139,135570,1084568,4338276,138824864,277649730] [40890335233,204806,204801,692253,552960,135169,11585493991425,200710,204801,552987,177414175,552994,552988,552989,692226,11585493991426,552961,200709,204801,204801,692260,552961,11585493991425,70389762,552961,11585493991425,31745773570,11585493991426,552961,204801,266248,266241,552976,123998216,123998239,123998213,123998209,552966,266244,266241,177414164,123998216,177414177,123998211,177414153,552961,266245,266241,123998230,123998242,123998210,553035,266247,266241,552988,552980,123998214,123998210,552961] = 1236719055667200 := by decide +kernel
theorem c178 : K 1236719055667200 [1110598924] [552987,552969,552970,552999,552972,552969,552977,553065,552974,552970,552972,552969,552977,553009,552986,552994,553005,552972,552969,552977,552993,552971,552975,553112,552977,552969,552977,552968,552975,553037,552991,552977,552988,2965886497521809,2965886497521787,2965886497521667,2965886497521713,2965886497521689,2965886497521666,2965886497521739,2965886497521696,2965886497521685,552991] = 1236719089221632 := by decide +kernel
theorem c179 : K 1236719089221632 [1110598925,555299463,69412433,277649736] [552980,552970,552972,552969,552977,553009,552986,552987,552969,552977,552968,552975,553037,552991,552977,553266,552991,553001,552977,553036,552991,552983,552989,552988,552986,552988,552982,552989,692226,204801,204803,266245,266241,123998219,692273,692234,266246,266241,123998225,692253,692234,141762561,266247,266241,692253,692234,123998210,123998210,692250,692237,36023046148,692226,36023046147] = 1236719860973568 := by decide +kernel
theorem c180 : K 1236719860973568 [277649737,138824869,69412435,17353109] [2965886497521813,2965886497521787,2965886497521667,2965886497521713,2965886497521689,2965886497521666,2965886497521739,2965886497521696,2965886497521685,692255,2965886497521666,2965886497521667,692537,692270,692263,692234,692243,692238,692305,692248,692234,692239,692242,692246,692237,692236,692312,692241,692238,692251,692237,692236,692246,692280,692237,692261,692262,692264,692237,552961] = 1236722947981312 := by decide +kernel
theorem c181 : K 1236722947981312 [8676555,2169139,542285,271143,33893] [204806,204801,266247,266241,692249,692237,552961,123998216,123998210,552961,2965886497521666,552997,553001,552977,2965886497521695,2965886497521685,552961,552991,692225,2965886497521699,2965886497521685,692225,2965886497521666,2965886497521667,692240,552979,2965886497521669,692270,552961,2965886497521665,552989,552989,692226,692259,692237,552961,692254,552961,11585493991436,204806,204801,692258,483329,548865] = 1238050092875776 := by decide +kernel
theorem c182 : K 1238050092875776 [135576] [135172,135169,200710,200705,200706,200705,200707,200705,552961,483329,70389762,204807,552994,483329,70389766,552987,483329,70389766,36309176353,483332,552961,483329,204803,553008,483329,45435981843,552974,483329,45435981830,483375,552961,483329,204804,483400,483406,483406,483506,552961,483329,204807,552989,483329,552993,483329,483381,552961,483329,204825,204805,552991,483329,483392,552961,483329,204827,204804,483391,141762585,141762581,141762583,141762577,141762589,483330,552989,483329,204806,204801,692225] = 1238324970782720 := by decide +kernel
theorem c183 : K 1238324970782720 [135577,67789,33895,8474,542400,1084802,2169606] [135172,135169,135171,200707,200705,200708,200705,483329,70389762,70389763,204804,483410,692225,70389766,483357,70389766,692244,692264,31745773571,692228,483329,204805,36309176348,692376,36309176326,692262,692264,692237,36309176327,692243,36309176324,692251,692245,36309176326,692254,36309176321,483340,204807,483385,177414164,177414176,483329,483391,483486,692253,204803,204804,692243,483347,692259,692252,692259,692237,483329,204831,204803,692259,692238,692263,692245,123936811,123936776,123936769,692231,692254,123936771,692228,692245,692245,123936769,692258,483329,204806,204801,552961,483329,274432,135168,135168] = 1244767421726720 := by decide +kernel
theorem c184 : K 1244767421726720 [34713712] [552989,483335,548865,483357,483342,483329,552967,483329,552982,483329,274438,45434998800,552961,483339,548865,483385,483349,483338,483329,552966,483329,552991,483329,274438,159711245,483366,483355,483333,483329,159711251,141832208,141832203,141832207,157614087,141832194,141832204,141832201,141832209,141832241,483329,483378,552961,483329,274438,553013,552973,483332,548865,69406733,45435981840,552961,483339,548865,483385,483349,483338,483329,552966,483329,552991,483329,177344513,274438,2983542570418191,177344513,177344530,2965881664897026,483329,177344541,483331,177344521,177344545,141832193,177344527,141832210,141832201,141832209,177344513,177344540,177344531,141832193,483329,177344530,177344544,483329,552961,483329,274438,177344563,552961,177344530,483329,548865] = 1244768495468544 := by decide +kernel
theorem c185 : K 1244768495468544 [277709704] [69406730,159711245,483366,483355,483333,483329,159711251,36308193296,36308193291,36308193295,157614087,36308193282,36308193292,36308193289,36308193297,36308193329,483329,483378,45434998789,159711247,45434998785,45434998802,2965881916555266,483329,45434998813,483331,45434998793,159711250,11649899761678,11649899761739,11649899761732,483329,483389,274438,159711246,45132087297,11585440776216,483329,483358,483330,159711256,45132087297,158662659,11489642872854,11585440776194,157614098,157614099,157614084,157614082,2965895606763588,2948216481185827,2948216481185820,483333,483388,274438,159711258,45132087316,158662659,2964782153269249,11585440776194,157614104,157614091,157614086,11585172340829,11585172340742,11585172340749,11585172340743,195603004662226419715,124006427,124006410,124006401,159711239,124006434,45132087300,45132087297,158662659,2947121247748143,2947121247748110,11585440776195,124006401,195603004662226419715,483482,274438] = 1244768629686272 := by decide +kernel
theorem c186 : K 1244768629686272 [277709705,138854853,69427427,17356857,8678429,4339215,271201] [159711258,158662682,483375,483359,483336,483329,552967,483329,69406733,45434998803,274456,483385,141832211,141832213,141832215,141832209,141832221,483330,552983,483329,274438,553008,483329,692225] = 1244922040549376 := by decide +kernel
theorem c187 : K 1244922040549376 [135601,67801,33901,16951,2119,265,133,67,34,1120] [135171,135169,135172,69406727,274438,692239,483329,159711268,692225,158662659,692225,45255819266,157614101,157614096,692225,11585529905154,44986335235,483329,692240,483347,274438,692245,159711240,692225,36308193281,45255819266,36308193305,157614093,36308193282,157614082,692225,11585529905154,36308193281,692259,124006403,692233,159711234,692225,158662659,692225,45255819266,124006401,44986335235,692255,692252,692259,692237,483329,274438,159711283,692225,158662676,692225,45255819266,483329,44986335255,692231,483331,692228,69406728,69406725,692245,159711240,692225,36309176321,45255819266,36309176345,157614093,36309176322,157614082,692225,11585529905154,36309176321,692259,31744790531,692233,159711234,692225,158662659,692225,45255819266,31744790529,44986335235,692255,692252,692259,692237,141692929,274438,9308874149890,141692951,141692957,692226,692254,692237,141692929,692249,141692929,274449,692252,692257,159711234,692225,141692929,45255819266,141692945,157614102,141692930,692226,11585529905154,141692929,483329,69406730,69406723,36308193305,692252,483329,274438,692254,692258,483329,552961,483329,135174,135169,135169,69406727,204829,270337,135175,135169,200711,692264,552961,692244,483329,548865,622593,688129,552961,618497,483329,548865,344064] = 3412884092616704 := by decide +kernel
theorem c188 : K 3412884092616704 [4484] [65537,65537,131079,131073,196614,196610,622593,552961,483329,18019909634,204807,622633,552961,483329,204803,88285189,553006,483329,622593,552961,483329,344065,204806,131075,131073,135172,177274881,196611,552961,483329,18019909634,204807,553030,483329,177274881,204804,88285188,177274936,483329,552961,483329,344065,204806,622593,552961,483329] = 3421680185638912 := by decide +kernel
theorem c189 : K 3421680185638912 [4485] [70320130,135174,70320129,88215576,552972,483329,622593,552961,483329,70320148,88215557,552977,483329,88215557,40872509441,40872509451,36327002114,483332,552961,483329,622610,552961,483329,70320134,88215553,22080061458,552972,483329,552987,483329,483375,552961,483329,70320151,11635671629837,552969,483329,195601821381556502543,483365,552961,483329,70320152,2983546882031623,2983546882031630,483352,36309106707,36309106709,36309106711,36309106705,36309106717,483330,552983,483329,70320134,553008,483329,622593,552961,483329,622633,552961,483329,70320134,552994,483329,622593,552961,483329,135196,45435912193,88215557,45435912193,22080061454,22080061444,45435912224,483329,40890404870,40890404877,10394442858516,483329,40890404869,2683311488172034,10477124063277,10477124063233,2665650582650882,483330,11635671629856,763788144055287810,45435912211,483329,45435912193,764069614736965651,764069614736965634,483352,763788144055287816,764073123490496513,763788144055287810,764073123490496515,2947125542649896,2947125542649871,483331,40890404886,45435912198,763791648513785859,40890404869,11645337272321,40890404886,483335,45435912198,40890404865,552961,483329,22080061457,552994,483329,45435912213,552979,483329,45435912198,2983546882031618,483360,552961,483329,622621,552961,483329,344065,135174,135169,135169,622648,552961,483329] = 3430476278661120 := by decide +kernel
theorem c190 : K 3430476278661120 [2243,561,281,141,71,9,5,3] [204801,135176,262159,344074,552972,483329,622593,552961,483329,262146,22349414409,552972,483329,344069,552977,483329,344069,141901847,483332,552961,483329,622593,552961,483329,262150,622620,552961,483329,344065,204807,262146,22349414404,45400457217,344069,141901857,483329,552961,483329,262147,22349414404,22349414404,45400457248,483329,159588353,344069,2683311757524994,159588382,124076034,124076033,2665650852003842,483330,552961,483329,262150,22349414404,552994,483329,344065,622593,552961,483329,204807,262150,22349414407,344084,135170,135174,200711,262146,11635940982801,552969,483329,11635940982785,344069,176422914,483344,552961,483329,262147,11635940982792,195529764887030071297,483352,11635940982785,195529764887030071298,344069,50074296256404185481219,11507916406810,124076035,175374340,11507916406785,175374337,483329,552961,483329,262150,11635940982803,552979,483329,344065,204807,159518721,262148,11635940982787,159518721,141762561,344069,763491413389279234,483329,262150,11635940982787,159518721,159518740,483335,344065,552961,483329,204807,262150,11635940982791,344086,622593,552961,483329,135174,135170,200711,622636,552961,483329,204807,88215553,344065,692225,622593,552961,483329,274433,339969,65543,65537,65537,131078,131073,131073,52494372,344065,135175,135169,196614,70389762,52494343,344093,274433,339969,204801,270337,335873,135169,200705,266241] = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (cv w c12 (cv w c13 (cv w c14 (cv w c15 (cv w c16 (cv w c17 (cv w c18 (cv w c19 (cv w c20 (cv w c21 (cv w c22 (cv w c23 (cv w c24 (cv w c25 (cv w c26 (cv w c27 (cv w c28 (cv w c29 (cv w c30 (cv w c31 (cv w c32 (cv w c33 (cv w c34 (cv w c35 (cv w c36 (cv w c37 (cv w c38 (cv w c39 (cv w c40 (cv w c41 (cv w c42 (cv w c43 (cv w c44 (cv w c45 (cv w c46 (cv w c47 (cv w c48 (cv w c49 (cv w c50 (cv w c51 (cv w c52 (cv w c53 (cv w c54 (cv w c55 (cv w c56 (cv w c57 (cv w c58 (cv w c59 (cv w c60 (cv w c61 (cv w c62 (cv w c63 (cv w c64 (cv w c65 (cv w c66 (cv w c67 (cv w c68 (cv w c69 (cv w c70 (cv w c71 (cv w c72 (cv w c73 (cv w c74 (cv w c75 (cv w c76 (cv w c77 (cv w c78 (cv w c79 (cv w c80 (cv w c81 (cv w c82 (cv w c83 (cv w c84 (cv w c85 (cv w c86 (cv w c87 (cv w c88 (cv w c89 (cv w c90 (cv w c91 (cv w c92 (cv w c93 (cv w c94 (cv w c95 (cv w c96 (cv w c97 (cv w c98 (cv w c99 (cv w c100 (cv w c101 (cv w c102 (cv w c103 (cv w c104 (cv w c105 (cv w c106 (cv w c107 (cv w c108 (cv w c109 (cv w c110 (cv w c111 (cv w c112 (cv w c113 (cv w c114 (cv w c115 (cv w c116 (cv w c117 (cv w c118 (cv w c119 (cv w c120 (cv w c121 (cv w c122 (cv w c123 (cv w c124 (cv w c125 (cv w c126 (cv w c127 (cv w c128 (cv w c129 (cv w c130 (cv w c131 (cv w c132 (cv w c133 (cv w c134 (cv w c135 (cv w c136 (cv w c137 (cv w c138 (cv w c139 (cv w c140 (cv w c141 (cv w c142 (cv w c143 (cv w c144 (cv w c145 (cv w c146 (cv w c147 (cv w c148 (cv w c149 (cv w c150 (cv w c151 (cv w c152 (cv w c153 (cv w c154 (cv w c155 (cv w c156 (cv w c157 (cv w c158 (cv w c159 (cv w c160 (cv w c161 (cv w c162 (cv w c163 (cv w c164 (cv w c165 (cv w c166 (cv w c167 (cv w c168 (cv w c169 (cv w c170 (cv w c171 (cv w c172 (cv w c173 (cv w c174 (cv w c175 (cv w c176 (cv w c177 (cv w c178 (cv w c179 (cv w c180 (cv w c181 (cv w c182 (cv w c183 (cv w c184 (cv w c185 (cv w c186 (cv w c187 (cv w c188 (cv w c189 (ce w c190)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 21952 0 c :=
  excs_nil
theorem sb {V : Type*} [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((21952 : ℕ) : ℤ) :=
  class_sb (wf_left w) closed exc_ok (by decide) (by decide) w' A g hw hs hg hd
end D3x6_4x5

theorem grp : SBH [(44444333333, 21952)] :=
  sbh_cons (d := [3,3,3,3,3,3,4,4,4,4,4]) (s := 21952) (n := 44444333333)
    (fun V _ _ => @D3x6_4x5.sb V _ _) (by norm_num) (
  sbh_nil)
end Enum
end A340708F

theorem OMA.solution : OMA.R_oeis_a340708_R2_H2_R1.H1 := A340708F.Enum.grp
