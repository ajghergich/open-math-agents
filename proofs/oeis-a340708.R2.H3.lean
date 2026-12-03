import OMAReductions.R_oeis_a340708_R2

/-!
OEIS A340708 (largest reduced denominator of a network of 19 or 20 unit
resistors), step H3 of oeis-a340708.R2:
in the top degree classes every resistance between two nodes has reduced denominator at
most the target.  Exhaustive search; the few graphs with too many spanning trees get one
explicit potential per pair of nodes.

The statement is the catalog's (OEIS A340708).  The attaining networks (step H1 of
oeis-a340708.R2) are by Air-crypto (pull request 175551).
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
theorem den {V : Type*} [Fintype V] [DecidableEq V] {w' : V → V → ℕ} {A : Finset V} {s t : V}
    {r : ℚ} (hw : Symm w') (hs : Simple w' A) (hd : degs w' A = (cls.degs : Multiset ℕ))
    (hsA : s ∈ A) (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w' A) (hr : IsRes w' A s t r) :
    r.den ≤ 22233 :=
  class_den (wf_left w) closed exc_ok (by decide) hw hs hd hsA htA hst hc hr
end D3x2_4x8

namespace D4x10
def cls : Cls := mkCls 10 [4,4,4,4,4,4,4,4,4,4]
def bound : Nat := 39917
def exc : List Nat := [1034927321856,1037023770624]
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [64,130,262,526,8432] [274458,483333,548865,614401,344065,274437,483334,344067,552961,618497,483329,548865,204806,270341,27163492353,270342,274433,123936769,552963,618497,274453,31763669008,552961,618497,274437,552985,618497,274436,274433,552978,622593,552961,483329,548865,614401,344065,204805,204801,483339,344067,344065,344081,8067073835011,8067073835012,483335,141762568,344067,344072,344066,141762570,344072,141762577,344068,622604,483329,87302152,483329,11524813793074936594956296,36326088707,40674467842,622601,483329,40674467841,483357,622593,40674467842,483329,552961,618497,483329,548865,274433,339969,204805,204801,270341,344072,141901835,483334,552961,483329,270338,274435,159588353,344068,141832193,159588364,141832193,483329,552961,483329,622593,552961,483329] = 1035087118336 := by decide +kernel
theorem c1 : K 1035087118336 [8433] [135175,105971713,200709,204801,123867137,266243,270337,274433,141762561,622605,105971726,672801306126516242,123867137,274436,274433,27182301192,123867154,622607,105971713,123867137,274435,274433,274433,552974,618497,204806,88215553,105971713,552969,88215555,88215560,88215554,552970,105971713,88215556,622604,552961,204804,31763599361,31763599377,31763599360,31763599361,44722353849796186865672,27164475393,31763599365,27164475395,44722353849796186865669,31763599361,9304293834760,9304293834798,9304293834762,9304293834762,622609,31763599361,11529517640188769051607063,31763599364,2066227800834058,622593,31763599365,174768470793068740617,622593,31763599364,622632,31763599364,31763599375,552970,618497,105971713,204804,204801,204801,610070998528688130,105971725,105971734,105971721,159588364,159588375,159588367,2647998787092487,105971713,552975,622593,552961,274433,204806,105971736,105971726,44722353849796186865669,274437,141762561,141762577,105971713,141762568,105971714,105971718,175845375340824690693,141762561,622593,274437,11524795274553644312559645,10472542765072,45018799639400226750493,2631424055640092,622611,274436,274433,533493247563399181,27182301186,7998119477255,622604,7998119477256,44722353848692380270597,175845376440336318473,622593,622604,105971722,274436,274433,156249932995193077768,174696677068902629378,622593,105971715,44722281509623365632015,552961,618497,204804,204802,270341,552969,136718101778229755924,40000132328747110236176,552961,552968,270348,274434,159588353,173395699726596636684,2631376810999827,45037106770773074444292,11529536159555598610071558,159588356,44740945556789976629262,686893811101007881,159588353,610070929574330371,159588353,159588383,552961,274437,27164475393,27164475402,552970,274442,10472524939265,9101926072335,10472524939281,552977,274436,274433,9101926072331,552969,622593,552961,105971713,204804,204801,204801,270340,270337,483343,548865,614401] = 1039382085632 := by decide +kernel
theorem c2 : K 1039382085632 [4217,2109,1055,33,17,9,5,3] [344065,135174,135169,31511871489,483329,200707,200705,204801,204801,40674398209,70389762,31511871490,204804,204802,266243,36309176325,31511871503,31511871489,136501088986378600452,31511871495,266242,36309176323,36309176321,159588353,31511871496,136501088986378600454,159588353,31511871495,266244,36309176321,123936769,40674529282,266242,36309176321,40926126081,156101315311313158154,36309176329,266243,36309176321,36309176322,672523121061068809,687159819850022914,36309176326,36309176321,31511871490,36309176325,31763668998,31763668993,31511871491,31763668999,6971858157574,31763668999,31763668992,31763668993,10412698636289,610332600406507521,31763668997,31511871491,31763668996,36309176323,36309176322,10477124132867,31511871492,174763670320922886149,10477124132865,40351502338,10477124132868,10477124132864,10477124132865,36309176321,610332600406507521,10477124132869,31511871491,45018659761721407832069,10477124132865,36309176324,36309176322,610051134019665927,529534940993814533,36309176321,2683329759612929,2684424976273411,9317480861697,36309176321,36309176321,610332600406507521,610051134019665929,687174182506987524,610332600406507521,610051134019665923,610051134019665922,610332600406507521,45018804160656414277634,45018804160656414277635,31511871489,31511871489,622593,483329,204804,204801,204801,266243,600461128993472523,622593,10412681728007,622593,483329,10412681728001,88285186,483329,87298056,483329,10412681728001,10412681728001,622593,483329,10412681728001,175916587423272140812,600461128993472519,40890474497,44722353848713737404419,45018804160656414277634,483329,622593,44722498526834586681346,483329,8067074818050,10412681728003,8067074818057,10411589369858,622598,10412681728002,10412681728003,483329,344065,31511871489,483329,552961,618497,483329,548865,274433,339969,135173,135169,135169,9170932793345,483329,622593,552961,483329,204801,270337,335873,135173,135169,135169,200709,200705,266245,413712,479233,544769,610305,344065,409601,475137,540673,274433,339969,405505,471041,204801,270337,335873,401409,135169,200705,266241,331777] = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (ce w c2)))
def e1 : tauLe cls 40960 1037023770624 = true := by decide +kernel
def q1 : List (Nat × Nat × List Nat) := [(40500,15,[21600,0,10800,10800,10800,8100,13500,10800,10800,10800]),(40500,15,[21600,10800,0,10800,10800,8100,10800,13500,10800,10800]),(40500,15,[21600,10800,10800,0,10800,8100,10800,10800,13500,10800]),(40500,15,[21600,10800,10800,10800,0,8100,10800,10800,10800,13500]),(40500,12,[23625,10125,10125,10125,10125,0,13500,13500,13500,13500]),(40500,20,[18225,10125,7425,7425,7425,8100,0,10800,10800,10800]),(40500,20,[18225,7425,10125,7425,7425,8100,10800,0,10800,10800]),(40500,20,[18225,7425,7425,10125,7425,8100,10800,10800,0,10800]),(40500,20,[18225,7425,7425,7425,10125,8100,10800,10800,10800,0]),(40500,15,[10800,21600,0,10800,10800,10800,8100,13500,10800,10800]),(40500,15,[10800,21600,10800,0,10800,10800,8100,10800,13500,10800]),(40500,15,[10800,21600,10800,10800,0,10800,8100,10800,10800,13500]),(40500,20,[10125,18225,7425,7425,7425,0,8100,10800,10800,10800]),(40500,12,[10125,23625,10125,10125,10125,13500,0,13500,13500,13500]),(40500,20,[7425,18225,10125,7425,7425,10800,8100,0,10800,10800]),(40500,20,[7425,18225,7425,10125,7425,10800,8100,10800,0,10800]),(40500,20,[7425,18225,7425,7425,10125,10800,8100,10800,10800,0]),(40500,15,[10800,10800,21600,0,10800,10800,10800,8100,13500,10800]),(40500,15,[10800,10800,21600,10800,0,10800,10800,8100,10800,13500]),(40500,20,[10125,7425,18225,7425,7425,0,10800,8100,10800,10800]),(40500,20,[7425,10125,18225,7425,7425,10800,0,8100,10800,10800]),(40500,12,[10125,10125,23625,10125,10125,13500,13500,0,13500,13500]),(40500,20,[7425,7425,18225,10125,7425,10800,10800,8100,0,10800]),(40500,20,[7425,7425,18225,7425,10125,10800,10800,8100,10800,0]),(40500,15,[10800,10800,10800,21600,0,10800,10800,10800,8100,13500]),(40500,20,[10125,7425,7425,18225,7425,0,10800,10800,8100,10800]),(40500,20,[7425,10125,7425,18225,7425,10800,0,10800,8100,10800]),(40500,20,[7425,7425,10125,18225,7425,10800,10800,0,8100,10800]),(40500,12,[10125,10125,10125,23625,10125,13500,13500,13500,0,13500]),(40500,20,[7425,7425,7425,18225,10125,10800,10800,10800,8100,0]),(40500,20,[10125,7425,7425,7425,18225,0,10800,10800,10800,8100]),(40500,20,[7425,10125,7425,7425,18225,10800,0,10800,10800,8100]),(40500,20,[7425,7425,10125,7425,18225,10800,10800,0,10800,8100]),(40500,20,[7425,7425,7425,10125,18225,10800,10800,10800,0,8100]),(40500,12,[10125,10125,10125,10125,23625,13500,13500,13500,13500,0]),(40500,15,[8100,13500,10800,10800,10800,21600,0,10800,10800,10800]),(40500,15,[8100,10800,13500,10800,10800,21600,10800,0,10800,10800]),(40500,15,[8100,10800,10800,13500,10800,21600,10800,10800,0,10800]),(40500,15,[8100,10800,10800,10800,13500,21600,10800,10800,10800,0]),(40500,15,[10800,8100,13500,10800,10800,10800,21600,0,10800,10800]),(40500,15,[10800,8100,10800,13500,10800,10800,21600,10800,0,10800]),(40500,15,[10800,8100,10800,10800,13500,10800,21600,10800,10800,0]),(40500,15,[10800,10800,8100,13500,10800,10800,10800,21600,0,10800]),(40500,15,[10800,10800,8100,10800,13500,10800,10800,21600,10800,0]),(40500,15,[10800,10800,10800,8100,13500,10800,10800,10800,21600,0])]
def p1 : excOK cls 39918 1037023770624 q1 = true := by decide +kernel
def e0 : tauLe cls 40960 1034927321856 = true := by decide +kernel
def q0 : List (Nat × Nat × List Nat) := [(40960,2,[20480,0,10240,10240,10240,10240,10240,10240,10240,10240]),(40960,20,[22528,12288,0,10240,9216,9216,13312,13312,11264,11264]),(40960,20,[22528,12288,10240,0,9216,9216,13312,13312,11264,11264]),(40960,20,[22528,12288,9216,9216,0,10240,11264,11264,13312,13312]),(40960,20,[22528,12288,9216,9216,10240,0,11264,11264,13312,13312]),(40960,20,[18432,8192,9216,9216,7168,7168,0,10240,11264,11264]),(40960,20,[18432,8192,9216,9216,7168,7168,10240,0,11264,11264]),(40960,20,[18432,8192,7168,7168,9216,9216,11264,11264,0,10240]),(40960,20,[18432,8192,7168,7168,9216,9216,11264,11264,10240,0]),(40960,20,[12288,22528,0,10240,9216,9216,13312,13312,11264,11264]),(40960,20,[12288,22528,10240,0,9216,9216,13312,13312,11264,11264]),(40960,20,[12288,22528,9216,9216,0,10240,11264,11264,13312,13312]),(40960,20,[12288,22528,9216,9216,10240,0,11264,11264,13312,13312]),(40960,20,[8192,18432,9216,9216,7168,7168,0,10240,11264,11264]),(40960,20,[8192,18432,9216,9216,7168,7168,10240,0,11264,11264]),(40960,20,[8192,18432,7168,7168,9216,9216,11264,11264,0,10240]),(40960,20,[8192,18432,7168,7168,9216,9216,11264,11264,10240,0]),(40960,2,[10240,10240,20480,0,10240,10240,10240,10240,10240,10240]),(40960,20,[9216,9216,18432,8192,0,10240,7168,7168,11264,11264]),(40960,20,[9216,9216,18432,8192,10240,0,7168,7168,11264,11264]),(40960,20,[9216,9216,22528,12288,11264,11264,0,10240,13312,13312]),(40960,20,[9216,9216,22528,12288,11264,11264,10240,0,13312,13312]),(40960,20,[7168,7168,18432,8192,11264,11264,9216,9216,0,10240]),(40960,20,[7168,7168,18432,8192,11264,11264,9216,9216,10240,0]),(40960,20,[9216,9216,8192,18432,0,10240,7168,7168,11264,11264]),(40960,20,[9216,9216,8192,18432,10240,0,7168,7168,11264,11264]),(40960,20,[9216,9216,12288,22528,11264,11264,0,10240,13312,13312]),(40960,20,[9216,9216,12288,22528,11264,11264,10240,0,13312,13312]),(40960,20,[7168,7168,8192,18432,11264,11264,9216,9216,0,10240]),(40960,20,[7168,7168,8192,18432,11264,11264,9216,9216,10240,0]),(40960,2,[10240,10240,10240,10240,20480,0,10240,10240,10240,10240]),(40960,20,[7168,7168,11264,11264,18432,8192,0,10240,9216,9216]),(40960,20,[7168,7168,11264,11264,18432,8192,10240,0,9216,9216]),(40960,20,[9216,9216,11264,11264,22528,12288,13312,13312,0,10240]),(40960,20,[9216,9216,11264,11264,22528,12288,13312,13312,10240,0]),(40960,20,[7168,7168,11264,11264,8192,18432,0,10240,9216,9216]),(40960,20,[7168,7168,11264,11264,8192,18432,10240,0,9216,9216]),(40960,20,[9216,9216,11264,11264,12288,22528,13312,13312,0,10240]),(40960,20,[9216,9216,11264,11264,12288,22528,13312,13312,10240,0]),(40960,2,[10240,10240,10240,10240,10240,10240,20480,0,10240,10240]),(40960,20,[11264,11264,9216,9216,13312,13312,22528,12288,0,10240]),(40960,20,[11264,11264,9216,9216,13312,13312,22528,12288,10240,0]),(40960,20,[11264,11264,9216,9216,13312,13312,12288,22528,0,10240]),(40960,20,[11264,11264,9216,9216,13312,13312,12288,22528,10240,0]),(40960,2,[10240,10240,10240,10240,10240,10240,10240,10240,20480,0])]
def p0 : excOK cls 39918 1034927321856 q0 = true := by decide +kernel
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 40960 39918 c :=
  excs_cons ⟨e0, q0, p0⟩ (excs_cons ⟨e1, q1, p1⟩ (excs_nil))
theorem den {V : Type*} [Fintype V] [DecidableEq V] {w' : V → V → ℕ} {A : Finset V} {s t : V}
    {r : ℚ} (hw : Symm w') (hs : Simple w' A) (hd : degs w' A = (cls.degs : Multiset ℕ))
    (hsA : s ∈ A) (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w' A) (hr : IsRes w' A s t r) :
    r.den ≤ 39918 :=
  class_den (wf_left w) closed exc_ok (by decide) hw hs hd hsA htA hst hc hr
end D4x10

namespace D3x4_4x7
def cls : Cls := mkCls 11 [3,3,3,3,4,4,4,4,4,4,4]
def bound : Nat := 39917
def exc : List Nat := [247059849714336,248020042372256]
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
theorem c0 : K 0 [256,514,1030,131968,263938,527878,16892128,67568516,135137034,540548140] [483343,413699,479233,413715,344075,344065,344065,622593,688129,483329,483338,622596,344066,344065,344065,622601,344067,344065,124076034,483332,344069,344065,344066,622609,692225,622593,413697,479233,483349,483340,622612,688129,413697,479233,622601,413699,413704,413698,622602,483329,413700,692236,622593,344065,409601,475137,204802,36290297868,413699,36290297862,344067,344065,344065,409603,159588368,344066,344065,344065,413697,159588357,344066,344066,344072,344065,344066,409603,159588353,692225,123936778,123936781,344070,344065,344065,40926126105,40926126084,344066,344065,344065,344077,344065,40926126087,344069,344065,344066,40926126097,692225,344084,344065,344065,344065,344077,344065,344065,344085,344066,344065,344088,344065,344066,344082,344065,344065,692239,344084,344072,344065,344071,344065,344065,692225,344085,344085,344065,692236,344069,344091,344066,692243,344068,344065,692256,344067,344065,344065] = 246774660857856 := by decide +kernel
theorem c1 : K 246774660857856 [540548141,270274071,33784259,16892130,135137048] [413697,413749,413715,413697,413704,413705,413724,413697,413713,413716,413715,413704,413698,413708,413697,413704,413716,413711,692236,692324,413697,413712,413697,413704,413705,413720,413698,413704,413705,692236,413709,413704,413698,413708,413697,413704,413716,413711,692236,413713,692236,692247,413700,413734,692363,413697,413712,413697,413713,413716,413715,413704,413698,413708,413697,413704,413716,413711,692236,413709,413697,413713,413699,413704,413718,413721,692225,413724,692236,413700,692225,413699,692264,413700,413710,344065,409601,413725,413697,344069,413711,413697,344077,344065,409604,409601,413705,413704,413698,413708,413697,692225,344069,344097,344066,692281,344068,344065,692288,344067,344065,344065,692239,413707,344069,413704,413711,413716,692240,344067,344066,409604,413710,692236,344074,344065,409604,622603,688129,483328] = 246778351845376 := by decide +kernel
theorem c2 : K 246778351845376 [540548196,1081096394] [204801,204801,483338,10412662849537,622593,344066,344065,344065,344065,622613,344067,344065,344065,124076038,622593,2665651102679057,622607,483329,10412662849537,622593,483347,344068,344065,344071,344065,344065,177414159,483342,344088,344095,344065,124076040,177414193,483329,344068,344065,177414171,344067,344065,344065,622606,106110977,622609,622602,622601,622625,106110977,622597,622599,106110979,106110984,106110978,622602,106110984,622609,106110980,106111001,106110977,106110993,106110979,106110984,106110998,106111001,622593,45471703066,45471703239,45471703056,45471703041,45471703057,45471703060,45471703185,45471703180,45471703068,45471703054,45471703054,45471703042,45471703043,45471703116,45471703054,622593] = 246778452508672 := by decide +kernel
theorem c3 : K 246778452508672 [1081096395,540548198] [483329,622610,622601,622625,483329,483356,622619,622629,483341,622620,622603,622621,483329,483338,622599,622743,622616,622614,622614,622611,622637,622616,483329,622601,483336,622599,622627,483329,483353,483350,483337,483356,483410,622607,344064] = 246778553171968 := by decide +kernel
theorem c4 : K 246778553171968 [2162192796] [622605,344067,344065,344065,31512010754,124076036,622593,31512010755,31512010761,31512010753,622605,483329,344069,344065,344066,31512010756,483331,31512010770,31512010754,159727623,622604,622598,344068,344065,31512010754,31512010753,31512010757,31512010753,31512010753,622593,483329,31512010756,483334,622599,344070,344066,31512010754,31512010752,31512010755,31512010752,124076035,31512010754,31512010754,124076035,31512010761,31512010754,31512010754,40926265354,31512010761,31512010754,622608,483329,344068,344065,31512010756,483352,344080,344099,344065,11645103579140,124076036,11645103579141,11645103579145,11645103579154,344078,344065,344065,124076034,124076033,11645103579141,11645103579154,483339,344068,344065,483339,11645103579157,483337,344077,344065,344066,11645103579143,483337,344077,344065,344065,11645103579140,11645103579163,483333,11645103579140,483334,344075,11645103579140,11645103579137,11645103579141,11645103579137,11645103579141,11645103579137,483329,11645103579140,483334,483337,344068,344065,11645103579140,11645103579137,11645103579141,11645103579137,483329,11645103579140,483343,344069,11645103579141,11645103579136,11645103579139,11645103579136,11645103579142,11645103579153,11645103579141,11645103579156,344085,344066,11645103579139,11645103579136,124076035,11645103579139,11645103579140,11645103579155,344084,344065,11645103579139,11645103579136,124076034,11645103579139,11645103579137,11645103579140,11645103579137,483338,344068,344065,11645103579140,622603] = 246778569949184 := by decide +kernel
theorem c5 : K 246778569949184 [2162192797,1081096399,67568525,33784263] [622610,622602,622621,344069,622651,344067,344065,344065,622617,622614,622614,344069,622683,344066,344066,344065,622627,622637,344068,344065,622616,344066,344065,344066,159727657,622593,622738,344068,344065,622608,622616,622601,622609,622622,622609,622620,344069,622601,622632,622600,344076,344066,622769,344069,622634,622613,344074,344067,159727658,159727631,159727633,622654,344068,344065,622613,483329,692225,622593] = 246780230893568 := by decide +kernel
theorem c6 : K 246780230893568 [4223033,2111517,16892144,135137160] [413697,479233,204805,204801,204801,622624,688129,413700,692225,622593,622611,692236,622593,413700,483329,483343,483350,483337,692236,692247,692239,2948238744354823,483329,622607,688129,413697,479233,2948238744354817,622593,88285186,483329,622633,688129,483329,483338,622599,692236,622593,88285189,40890474511,692233,31763669003,10477124132886,10477124132874,692241,692247,692239,622602,688129,483329,88285188,483329,622617,692225,622593,483349,40890474509,483330,483334,40890474503,692225,692262,692250,692236,483338,692244,483331,622609,688129,88285189,622600,45453877277,622593,31763669003,622602,11645355237415,622609,622613,692225,622593,483329,88285188,483329,413711,479233,344065,409601,475137,483344,413701,479233,344070,344065,344065,409603,409601,483337,159588356,344066,344065,344065,413697,479233,344069,344065,344066,409603,413697,159588353,692225,344084,344065,344065,344065,413697,344072,344066,344065,413702,413697,344069,344065,344066,409603,413697,344076,344065,344065,409603,409601,692225,344084,344072,344065,344071,344065,344065,692225,413697,344069,413707,413697,344067,344066,413701,413698,692225,344068,344065,409605,413698,409612,413697,692225,344067,344065,344065,483329,483349,344068,344065,344071,344065,344065,692242,483342,344080,344099,344065,124076041,692272,483329,344068,344065,483339,483350,483337,692236,344067,344065,344065,692239,413707,479233,344065,409601,622593,688129] = 246808416616448 := by decide +kernel
theorem c7 : K 246808416616448 [540548644] [204802,622609,344066,344065,344065,344065,413701,622597,344066,344066,344065,409603,413704,413698,622602,344069,344065,344066,409602,409603,622593,344087,344075,344065,344071,344065,344065,177414151,413697,344069,413707,413697,344076,344066,409605,413704,413698,413708,413697,177414145,344068,344065,409605,409603,177414145,344067,344065,344065,409603,622593,123936779,622596,344066,344065,344065,344065,622616,344067,344065,344065,31763668999,622593,622621,123936769,344069,344065,344066,123936776,123936790,159727623,622604,45489528851,344068,344065,344071,344065,344065,45489528850,45489528846,344080,344099,344065,11645355237385,344114,344065,344065,11645355237378,45489528876,344068,344065,11645355237387,45489528883,344067,344065,344065,622625,622614,344073,622600,344083,344065,622612,344066,344065,344065,344065,622618,622602,622621,344069,622651,344067,344065,344065,622617,622614,622614,344069,622683,344066,344066,344065,622627,622637,344068,344065,622616,344066,344065,344066,159727657,622593] = 246808483725312 := by decide +kernel
theorem c8 : K 246808483725312 [540548645,270274323,67568581,33784291] [413697,622611,413698,413697,622597,413699,413704,413698,622602,622605,622604,622627,622714,622625,622631,622627,622637,413697,413710,413697,413708,413698,413710,413697,413714,413711,413716,622608,622611,413699,413705,622606,413698,413698,622602,622604,622599,413705,622607,413700,622609,622601,413699,413697,622609,413701,413698,622608,413704,159797259,622613,413700,413733,413727,413697,413721,413716,413698,413708,413697,413749,413723,413731,622603,344065,409601,692225,622593] = 246810295664640 := by decide +kernel
theorem c9 : K 246810295664640 [8446073,4223037,2111519,263940,527882] [483329,204806,204801,622644,688129,483329,344068,344065,692250,622593,688129,622629,688129,483329,483338,622599,692236,622593,344069,159727631,692233,124076043,40926265366,40926265354,692241,692247,692239,622602,688129,483329,344068,344065,622617,692225,622593,106110978,106110998,622593,688129,622614,688129,106110980,692225,622593,622628,688129,622617,688129,622610,692236,622593,692274,692288,692247,692239,622602,688129,106110977,106111008,692253,106110980,692243,106110979,106110977,692274,106110980,692245,106110986,622603,688129,622635,106110979,622593,622620,106110980,106110978,622593,622614,106110988,40908300315,622603,106110980,692225,622593,483329,344065,622623,688129,483329,622600,483330,483334,622599,692225,622593,344069,31512010756,31512010759,159727620,692233,124076047,40926265367,40926265354,692230,692262,31512010759,10476872474634,692230,692236,622602,688129,483329,344068,344065,483338,622602,31512010767,177553418,483331,2983556313980930,622603,692225,622593,31512010763,31512010759,159727620,483330,692225,31512010756,692240,31512010755,31512010756,10476872474634,692230,483329,31512010756,692240,483331,622599,688129,344069,31512010756,31512010752,31512010754,31512010752,622593,31512010757,124076038,622602,31512010754,31512010757,45489668119,2983556313980930,622593,31512010756,622609,692225,622593,483329,344068,344065,31512010756,413707,479233,344065,409601] = 247046518865920 := by decide +kernel
theorem c10 : K 247046518865920 [8446128,67569032,135138066] [135169,141623297,200710,204801,159518721,344080,141623301,159518721,177414145,413697,344069,141623302,413699,159518721,177414145,141623297,159518721,141623311,344068,344065,344065,344065,141623302,344069,344065,344065,141623302,344077,344066,344065,36326932482,141623313,344067,344065,344065,159518735,344083,344072,344065,159518725,344066,344065,344065,344085,159518738,344067,344065,344078,159518745,344066,344066,344085,344065,159518738,344066,344065,344066,159518734,141623297,159518721,413697,141623311,159518721,141623303,159518721,159518729,141623312,159518721,413697,159518725,159518727,413699,413704,413698,159518730,413704,159518737,413700,141623308,159518721,141623308,141623304,413699,141623333,141623304,141623324,141623316,141623321,413710,141623307,413699,413697,413713,141623313,413708,413704,413698,413708,413697,413704,413716,413711,413716,413703,413711,413697,413724,413710,141623307,141623309,413709,413710,36344758274,141623297,413699,141623325,413700,141623306,413700,141623307,159518721,141623297,344065,409601,159518739,413698,413697,159518725,413699,413704,413698,159518730,141623297,159518721,344067,344065,344065,409602,141623306,159518730,413699,36344758274,141623297,159518721,344069,141623324,141623323,159518721,344066,344066,344065,36326932499,36326932504,159518721,141623297,159518721,413697,344069,413704,40908230667,141623302,159518721,141623297,344066,344067,409604,141623307,413700,40890404865,36344758285,40890404865,141623297,159518721,141623297,692225] = 247051619139584 := by decide +kernel
theorem c11 : K 247051619139584 [270276134] [204802,123867137,141623297,141623312,123867139,141623297,344067,344065,344065,692239,123867150,141623316,344068,344065,31763599368,141623314,692239,123867137,141623297,344067,344065,344065,123867160,141623297,106110979,123867137,141623297,141623305,106110979,106110977,123867146,141623297,123867145,123867151,123867214,123867169,123867146,123867204,123867146,123867145,692236,141623297,141623309,141623304,141623338,141623304,141623324,692239,141623349,141623311,141623311,141623323,692225,141623307,141623304,141623332,692362,141623297,141623309,692251,141623297,141623338,692225,692239,141623307,123867137,141623297] = 247051753357312 := by decide +kernel
theorem c12 : K 247051753357312 [270276135,135138068,540552276,2162209108] [344065,141623308,344069,344065,344065,31763599362,31763599361,141623297,141623304,123867146,141623297,344067,344065,344065,123867145,123867145,141623297,344075,344065,36326932482,123867146,123867150,141623303,344068,344065,141623303,31763599372,31763599370,31763599366,31763599369,141623297,123867137,141623297,692225,123867153,344080,344099,344065,31763599369,692272,123867137,344068,344065,123867147,123867158,123867145,692236,344067,344065,344065,692239,123867170,123867150,344075,123867162,123867147,123867142,123867145,692225,344069,11645355167790,692302,344068,344065,31763599376,692244,692251,692236,123867146,344068,344065,692244,123867139,141623313,123867137,204801,40926056449,40926056458,36291280897,40926056449,344066,344065,344065,344065,36291280914,344069,344065,344065,10477124063239,10477124063233,36291280912,40926056463,36291280897,40926056449,11649882849295,344071,11649882849288,344067,344065,344065,11649882849295,11649882849318,344068,344065,11649882849339,344069,11649882849286,344082,344066,344106,344066,344065,11649882849310,344067,344065,344065,40926056462,106110977,40926056449,40926056467,40926056484,40926056455,45471703058,40926056449,40926056457,40926056494,40926056458,40926056458,45471703057,40926056449] = 247052239896576 := by decide +kernel
theorem c13 : K 247052239896576 [4324418218] [9304293834837,9304293834895,9304293834764,9304293834754,9304293834766,9304293834753,9304293834764,9304293834760,9304293834787,9304293834764,2982383735341089,2982383735341255,2982383735341073,2982383735341056,2982383735341057,2982383735341073,2982383735341077,2982383735341068,2982383735341319,2982383735341084,2982383735341070,2982383735341071,2982383735341069,2982383735341069,2982383735341132,2982383735341071] = 247052248285184 := by decide +kernel
theorem c14 : K 247052248285184 [4324418219] [] = 247052256673792 := by decide +kernel
theorem c15 : K 247052256673792 [1081104555,540552278] [40926056449,40926056524,40926056522,40926056511,40926056476,40926056459,40926056494,40926056458,40926056458,40926056970,40926056457,40926056456,40926056458,40926056509,40926056704,344064] = 247052357337088 := by decide +kernel
theorem c16 : K 247052357337088 [8648836464] [344079,344065,344065,10477124063240,10477124063233,40926056494,344069,344065,344066,10477124063264,10477124063242,40926056465,40926056454,344068,344065,40926056472,40926056466,40926056458,344075,344066,10477124063262,10477124063269,10477124063242,344110,344065,10477124063242,10477124063248,10477124063242,10477124063238,40926056485,344068,344065,40926056458,40926056461,40926056455] = 247052361531392 := by decide +kernel
theorem c17 : K 247052361531392 [8648836465,4324418233] [344100,344099,344065,344125,344065,344065,344115,344097,344066,344122,344066,344065,344109,344065,344129,344065,344066,344101,344065,344065,344164,344157,344065,344142,344192,344066,344170,344065,344237,344150,344067,344123,344066,344144,344065,40926056510] = 247052374114304 := by decide +kernel
theorem c18 : K 247052374114304 [34595345872] [344140,344126,344065,344118,344065,344065,344167,344157,344066,344148,344066,344065,344188,344065,344110,344065,344066,344116,344065,344065] = 247052375162880 := by decide +kernel
theorem c19 : K 247052375162880 [34595345873,17297672937,8648836469,4324418235,1081104559,67569035,33784518,540552304] [344214,344195,344065,344277,344173,344066,344244,344065,344228,344186,344067,344216,344066,344157,344065,40926056478,692225,141623296,204801,204801,204801,763793865773809666] = 247054102167552 := by decide +kernel
theorem c20 : K 247054102167552 [1081104610,4324418444] [106110977,106110977,692289,141623297,692246,106110977,141623311,106110989,692236,141623297,106110979,141623325,692225,106110980,141623307,106111002,106110978,106111004,106110998,692225,141623297,692263,141623310,141623324,141623384,141623304,141623331,141623327,141623366,141623450,141623322,141623332,141623319,141623308,141623337,141623338,141623320,141623329,141623329,141623323,141623326,141623669,141623328,141623350,141623327,141623317,141623318,692225] = 247054144110592 := by decide +kernel
theorem c21 : K 247054144110592 [4324418445,2162209223,540552306] [692275,692274,692277,692256,692240,692297,692259,692247,692240,692277,692242,692277,692239,692250,692349,692274,692263,692239,692253,692253,692349,692464,692244,692254,692242,141623308,344064] = 247054236385280 := by decide +kernel
theorem c22 : K 247054236385280 [4324418456] [141623371,344068,344065,141623324,344073,344065,344065,141623309,141623337,344082,141623324,141623323,344067,344066,344148,344066,344065,36326932499,36326932504,141623329,344067,344065,344065,141623335,141623303,141623317,141623342,344069,344195,344065,36326932487,36326932485,141623474,344068,344065,141623320,141623335,141623335,344069,141623323,141623334,344066,344067,141623316,141623353,344067,344066,36326932521,36326932497,36326932498,141623297,692225] = 247054244773888 := by decide +kernel
theorem c23 : K 247054244773888 [4324418457,2162209229] [692271,344069,692235,692263,692242,344081,344065,692263,344069,692269,692263,692239,344077,344066,692279,344068,344065,177553444,692252,344067,344065,344065,692249,692245,692275,692244,692251,692236,344078,692322,344069,692403,344068,344065,692256,344083,177553463,177553429,692320,344067,344066,692241,344075,344065,692239,141623303] = 247054269939712 := by decide +kernel
theorem c24 : K 247054269939712 [1081104615,135138077,67569039,8446130,135138096,270276194,1081104780] [36326932510,692251,692269,692263,692239,141623307,344068,344065,141623343,141623350,692243,344069,692253,141623297,692239,344073,344066,36326932513,692270,141623297,344067,344065,344065,141623322,692270,141623297,692250,141623297,141623331,692225,692241,692245,141623303,344069,177553445,36326932499,11649918500903,692446,141623297,344068,344065,141623322,141623313,141623314,692225,692240,141623304,344069,141623311,177553428,141623319,692225,344067,344066,692252,141623300,413696,204801,204801,687212803321364483,759270397359292417,195602724300451348482,141623297,88285184] = 247059839975424 := by decide +kernel
theorem c25 : K 247059839975424 [4324419124] [141623305,88285189,88285185,88285185,141623303,2647998787092509,141623303,2647998787092489,2647998787092490,141623302,88285192,88285186,88285185,9299730432009,2647998787092497,141623304,88285187,88285185,88285185,2647998787092488,141623298,88285201,88285185,2647998787092492,9299730432002,9299730432007,2647998787092483,2647998787092496,2647998787092485,2647998787092489,2647998787092497,2647998787092481,2647998787092496,2647998787092481,2647998787092494,2647998787092481,2647998787092483,2647998787092481,2647998787092489,2647998787092483,141623300,88285188,88285185,2647998787092490,141623297,2647998787092483,2647998787092491,2647998787092481,2647998787092483,2647998787092481,156322010436241326082,141623297,2647998787092488,2647998787092481,2647998787092488,2647998787092484,2647998787092481,141623297,88285190,88285187,2647998787092495,141623297,88285187,88285186,2647998787092488,2647998787092488,2647998787092481,9299730432002,141623300,141623342,45453877252,45453877249,141623305,141623333,141623323,45453877251,45453877249,141623304,141623331,141623321,45453877253,141623302,45453877261,45453877250,45453877287,45453877250,141623330,45453877251,45453877249,45453877249,45453877263,141623314,141623304,141623329,45453877253,2982379171938329,45453877381,2982379171938327,141623413,45453877252,45453877249,45453877274,141623297,141623331,141623316,141623353,45453877253,141623317,45453877250,141623315,45453877251,45453877250,141623333] = 247059848364032 := by decide +kernel
theorem c26 : K 247059848364032 [34595353000] [] = 247059849412608 := by decide +kernel
theorem c27 : K 247059849412608 [138381412004] [] = 247059849674752 := by decide +kernel
theorem c28 : K 247059849674752 [138381412005] [] = 247059849936896 := by decide +kernel
theorem c29 : K 247059849936896 [69190706003,17297676501,8648838251,2162209563] [141624314] = 247059873529856 := by decide +kernel
theorem c30 : K 247059873529856 [540552391,67569049] [413697,413716,413697,413708,413698,413710,413697,413714,413711,413716,141623312,413708,413697,36344758277,141623317,413699,413697,413710,141623314,413700,36344758285,141623303,141623308,413711,413727,413697,36344758274,141623306,413699,413697,141623331,413700,141623307,413700,36344758294,141623303,141623324,141623320,141623317,141623694,141623325,141623389,141623307,141623313,141623314,141623311,141623317,141623319,413697,413709,141623305,413700,36344758287,141623300,141623326,413700,141623301,413700,36344758297,141623297,413746,413731,413722,141623332,692225] = 247060477509632 := by decide +kernel
theorem c31 : K 247060477509632 [270276200,1081104804,2162209610,34595353776] [204801,204801,204802,759552971847630850,36291280916,413709,692236,36291280897,413699,36291280925,692225,413700,36291280907,692274,692263,692239,692253,692253,36291280903,36291280928,11447481532458,36291280907,36291280927,11447481532418,11447481532431,36291280898,36291280918,692225,413697,36291280927,692225,413700,692245,36291280903,11447481532434,692225,11447481532417,692225,36291280897,11447481532417,88285184,88285185,195531211995192885250,9299730432025,692251,692269,692263,692239,9299730432024,9299730432010,692241,692288,692247,692239,9299730432014,9299730432001,692405,9299730432005,692253,692244,692239,9299730432009,9299730432002,9299730432033,692270,9299730432004,9299730432002,9299730432011,9299730432031,692238,9299730432003,9299730432002,9299730432000,9299730432001] = 247060663107584 := by decide +kernel
theorem c32 : K 247060663107584 [34595353777,17297676889,8648838445,4324419223,1081104806] [9299730432016,692270,692262,692250,692236,692274,692241,692245,692250,692235,9299730432021,9299730432063,2982379171938343,692446,9299730432006,9299730432018,2982379171938343,9299730432010,692443,9299730432005,9299730432000,9299730432001,692299,692240,692246,9299730432011,9299730432015,692294,9299730432003,9299730432002,692252,9299730432007,9299730432002,692238,9299730432004,413696] = 247060712390656 := by decide +kernel
theorem c33 : K 247060712390656 [34595353824] [413722,692231,413700,692248,413699,413697,692252,413700,413710,692236,413733,692253,413700,692243,413699,413697,692274,413700,692245,413706,2930573275430921,413739,413711,413719,2930573275430919,2930573275430917,413698,413698,2930573275430916,2930573275430917,413699,413697,413739,413740,413712,2930573275430918,692225,692274,2930573275430946,692225,692241,692245,2930573275430914,692236,692256,763758534835961948,2930573275430914,764038910301044759,2930573275430927,763758534835961857,2930573275430914,2930573275430935,763758534835961857,692278,2930573275430951,2930573275430948,2930573275430963,2930573275430927,2930573275430925,2930573275430918,2930573275430924,2930573275430919,764038910301044745,2930573275430919,2930573275430918,2650197810348046,2930573275430914,764038910301044744,2930573275430919,2930573275430929,2650197810348110,2930573275430914,692225,692246,2930573275430927,692225,2930573275430914,2930573275430935,763758534835961857,692225,763758534835961867,2930573275430914,2930573275430916,763758534835961857,2930573275430914,2930573275430917,763758534835961857,2930573275430918,692225,2930573275430921,763758534835961857,692225,2930573275430918,692249,2930573275430935,692225,2930573275430914] = 247060713439232 := by decide +kernel
theorem c34 : K 247060713439232 [34595353825,17297676913,8648838457,4324419229,2162209615,135138101,67569051,16892263,2111533,33784544,135138180] [413697,2930573275430941,2930573275430913,413700,2930573275430932,2930573275430913,413700,2930573275430927,2930573275430913,413700,2930573275430917,2930573275430913,2930573275430913,692241,2930573275430943,2930573275430913,2930573275430913,692225,413700,2930573275430918,413700,2930573275430917,692225,2930573275430913,2930573275430943,2930573275430913,2930573275430918,177623041,2930573275430923,2930573275430913,2930573275430917,2930573275430913,2930573275430913,692225,413700,2930573275430926,692225,2930573275430913,413700,2930573275430917,2930573275430926,2930573275430913,692225,141623297,344065,409601,204805,204801,204801,50074441537221135826948,141623314,413699,141623302,344067,344065,344065,409603,409601,344092,344065,344065,344065,413697,344072,344066,344065,413702,413697,344069,344065,344066,409603,413697,344076,344065,344065,409603,409601,692225,141623297,141623312,344071,141623304,344067,344065,344065,692231,413697,344069,141623302,413699,413697,344076,344066,409605,413704,11649918500865,413708,413697,692225,141623297,344067,344065,344065,409603,141623311,344068,344065,344065,344065,141623302,344069,344065,344065,141623302,141623304,344081,344066,344065,36326932482,141623319,344067,344065,344065,141623323,692225,344088,344075,344065,344071,344065,344065,692242,344098,344099,344065,692283,344069,344097,344066,692281,344068,344065,692288,344067,344065,344065,692239,141623307,413697,141623311,141623304,413699,413697,141623348,141623304,141623305,141623333,141623323,692225,413697,141623307,413699,413697,413715,141623308,413708,413697,413708,413698,413710,413697,413714,413711,413716,692240,141623297,141623309,413711,692253,141623297,413699,413697,141623331,692225,413700,692245,141623303,344065,409601] = 247082220781568 := by decide +kernel
theorem c35 : K 247082220781568 [1081105448] [204802,344083,344065,344065,413697,344072,344066,413701,413698,344069,344065,344066,409602,409602,409612,413697,344067,344065,344065,344083,344072,344065,344071,344065,344065,177414145,413697,344069,413707,413697,344067,344066,413701,413698,177414145,344068,344065,409605,413698,409612,413697,177414145,344067,344065,344065,36291280910,344068,344065,344065,344065,413701,344072,344066,344065,409603,2381912679186434,9299730432002,413698,9299730432001,413708,413697,36291280897,344067,344065,344065,409603,11649882849295,344071,11649882849288,344067,344065,344065,11649882849287,413697,344069,11649882849286,413699,413697,344076,344066,409605,413704,2982379171938305,413708,413697,344066,344066,344065,413700,2982379171938305,413708,413697,11649882849281,344067,344065,344065,409603,344085,344073,344065,344076,344065,344065,344066,344065,344065,413697,344069,413705,413704,413698,413708,413697,344067,344066,413701,413698,344074,344066,413700,413709,413698,344068,344065,409605,409603,344066,344065,344066,409602,409603,344067,344065,344065] = 247082254336000 := by decide +kernel
theorem c36 : K 247082254336000 [2162210898] [344084,344065,344065,344065,344092,344065,344065,344128,344066,344065,344123,344065,344066,344127,344065,344065,344109,344075,344065,344071,344065,344065,344083,344065,344065,344065,344098,344099,344065,344125,344065,344065,344115,344097,344066,344122,344066,344065,344109,344065,344129,344065,344066,344101,344065,344065,344117,344073,344065,344087,344065,344065,344066,344065,344065,344094,344129,344065,344090,344065,344111,344127,344066,344088,344066,344106,344065,344127,344065,344066,344132,344065,344065] = 247082271113216 := by decide +kernel
theorem c37 : K 247082271113216 [2162210899,1081105450,34595374432] [344096,344092,344065,344086,344065,344065,344081,344065,344065,344065,344152,344126,344065,344118,344065,344065,344167,344157,344066,344148,344066,344065,344188,344065,344110,344065,344066,344116,344065,344065,413714,413713,413697,413705,413704,413698,413708,413697] = 247082322493440 := by decide +kernel
theorem c38 : K 247082322493440 [34595374433,17297687217,8648843609,4324421805,2162210903,270276363,67569091,33784546] [413697,413710,413697,413708,413698,413710,413697,413714,413711,413716,413723,413707,413698,413719,413697,413704,413719,413706,413733,413705,413705,413721,413698,413708,413697,413727,413714,413710,413731,413697,413727,413698,413714,413697,413710,413732,413720,413733,413727,413697,413721,413716,413698,413708,413697,413749,413723,413731,413749,413711,413719,413716,413698,413716,413697,413739,413740,413712,344075,409601,692225,141623296] = 247084099829760 := by decide +kernel
theorem c39 : K 247084099829760 [540552752] [204802,204801,344081,141623305,344067,344065,692225,413697,344069,141623306,413709,692236,141623297,413699,344067,344066,413700,413698,692225,141623297,344067,344065,141623316,344075,141623321,344067,344065,344065,344081,344065,344065,344065,141623380,344068,344065,141623324,344073,344065,344065,141623309,141623337,344082,141623324,141623323,344067,344066,344148,344066,344065,36326932499,36326932504,141623329,344067,344065,344065,692243,344088,344087,344065,692255,344067,344065,344065,692225,692268,344069,692235,692263,692242,344081,344065,692263,344069,692269,692263,692239,344077,344066,692279,344068,344065,177553444,692252,344067,344065,344065,141623297] = 247084166938624 := by decide +kernel
theorem c40 : K 247084166938624 [540552753,270276377,135138189,67569095,135138192] [413697,141623316,413699,692225,141623306,413709,692236,141623297,413699,692277,692269,692263,692239,141623307,141623319,141623343,141623350,692243,413697,141623311,413711,692253,141623297,413699,413697,141623331,692225,413700,692245,141623303,413739,413711,413719,413716,413698,413716,413697,413739,413740,413712,692235,141623297,692255,141623297,413709,692240,141623297,413699,141623309,177623056,141623314,692225,413700,141623304,344065,409601] = 247085442007040 := by decide +kernel
theorem c41 : K 247085442007040 [540552772] [204801,141623311,344068,344065,344065,344065,141623316,344069,344065,344065,141623303,141623333,141623323,344072,344066,344065,36326932489,141623322,344067,344065,344065,141623307,141623317,344071,141623304,344067,344065,344065,177414161,141623340,344068,344065,141623305,141623333,141623323,177414145,344069,141623302,344077,344066,177414182,141623297,344067,344065,344065,177414159,344112,344084,344065,344086,344065,344065,344081,344065,344065,344065,344163,344181,344065,344171,344065,344065,344247,344108,344066,344101,344066,344065,344117,344065,344104,344065,344066,344107,344065,344065,141623312] = 247085509115904 := by decide +kernel
theorem c42 : K 247085509115904 [4324422184,34595377480] [141623309,141623305,141623305,141623333,141623323,106110977,106110993,106110977,106110988,106110978,106110990,106110977,106110994,106110991,106110996,141623312,106110988,106110977,9304293834757,141623317,106110979,106110977,106110990,141623314,106110980,9304293834765,141623303,141623308,141623304,45471703043,45471703041,141623348,141623304,141623305,141623333,141623323,141623302,141623304,141623331,141623321,45471703041,141623307,45471703043,45471703041,45471703059,141623308,45471703204,141623297,141623309,45471703055,45471703071,141623322,45471703043,45471703041,141623331,141623316,45471703044,141623328] = 247085518553088 := by decide +kernel
theorem c43 : K 247085518553088 [69190754962,138381509926] [] = 247085519339520 := by decide +kernel
theorem c44 : K 247085519339520 [138381509927,17297688741,8648844371,2162211093,34595377504] [141624330,141623307,141623305,141623333,141623323,141623373,141623304,141623324,141623318,141623307,141623329,141623323,141623320,141623338,141623312] = 247085543718912 := by decide +kernel
theorem c45 : K 247085543718912 [34595377505,17297688753,8648844377,4324422189,2162211095] [141623463,141623339,141623314,141623329,141623334,141623308,141623371,141623330,141623331,141623316,141623353,141623324,141623320,141623317,141623694,141623325,141623389,141623307,141623313,141623314,141623311,141623317,141623319] = 247085576224768 := by decide +kernel
theorem c46 : K 247085576224768 [270276387,67569097] [344065,141623402,344068,344065,141623304,141623346,141623314,344073,344065,344065,141623301,141623315,141623371,141623330,344078,141623319,141623320,344067,344066,344169,344066,344065,36326932503,36326932500,141623353,344067,344065,344065,141623307,141623313,141623314,141623317,141623303,141623319,141623334,344069,344239,344065,36326932492,36326932485,141623527,344068,344065,141623311,141623332,141623303,141623333,141623308,141623378,344069,141623314,141623326,344066,344067,141623308,141623337,344067,344066,36326932533,36326932497,36326932499,141623297,692225] = 247086247313408 := by decide +kernel
theorem c47 : K 247086247313408 [540552784] [204801,204802,344099,344079,344065,692255,344067,344065,344065,692225,692276,344069,692262,692269,692263,692239,344078,344065,692301,344069,692242,692242,344080,344066,692247,344068,344065,177553441,692246,344067,344065,344065,36291280932,692239,344069,692265,36291280897,344067,344065,344065,692247,9299730432025,692251,692269,692263,692239,36291280907,344068,344065,36291280943,36291280950,692243,344069,692253,36291280897,692239,344073,344066,9299730432033,692270,36291280897,344067,344065,344065] = 247086314422272 := by decide +kernel
theorem c48 : K 247086314422272 [2162211140] [106110977,106110991,106110992,692236,692275,692276,692269,692263,692239,692334,106110977,106111001,692231,106110980,692248,106110979,106110977,692252,106110980,106110990,692236,106111003,106110990,106110978,106111004,106110992,692237,106111020,106110991,106110999,106110996,106110978,106110996,106110977,106111019,106111020,106110992,692235,692249,106110980,692240,692256,106110980] = 247086331199488 := by decide +kernel
theorem c49 : K 247086331199488 [2162211141] [692253,9304293834777,692236,9304293834757,692235,9304293834756,692277,692269,692263,692239,692284,692288,692247,692239,692453,9304293834753,9304293834784,692253,9304293834757,9304293834765,692235,9304293834756,9304293834752,9304293834753,692274,9304293834756,692245,9304293834763,692235,9304293834759,692616,9304293834753,692255,692236,9304293834765,692240,9304293834757,692239,9304293834756,9304293834765,692272,9304293834756,9304293834764] = 247086347976704 := by decide +kernel
theorem c50 : K 247086347976704 [34595378272,69190756546] [692278,692269,692263,692239,692296,692242,692242,692328,692253,692244,692239,692444,692258,692260,692244,692252,692232,692252,692245,692292,692262,692250,692236,692274,692241,692245,692250,692235,692632] = 247086349549568 := by decide +kernel
theorem c51 : K 247086349549568 [69190756547,17297689137,8648844569,4324422285,2162211143,540552786] [692274,692264,692241,692245,692242,692256,692462,692606,692246,692245,692260,692285,692240,692256,692252,344067] = 247086448640000 := by decide +kernel
theorem c52 : K 247086448640000 [34595378368] [692256,692253,692260,692244,344069,692254,692282,692262,692250,692236,344077,344065,692450,344069,692269,692264,692241,692245,344073,344066,177553429,692357,344068,344065,177553468,177553419,692300,344067,344065,344065,692240] = 247086449688576 := by decide +kernel
theorem c53 : K 247086449688576 [34595378369,17297689185,8648844593,4324422297,2162211149,1081105575,135138197,67569099,16892275,8446138] [692256,692247,692255,692258,692236,692238,692257,692240,692235,344075,692484,344069,177553461,692545,344068,344065,692316,692250,692240,692242,692235,344075,177553448,177553432,692336,344067,344066,692232,692258,692244,344071,344065,692248,692234,141623310,413696] = 247093763506176 := by decide +kernel
theorem c54 : K 247093763506176 [270276448] [204801,204801,141623317,413711,692253,141623297,413699,413697,141623331,692225,413700,692245,141623303,692274,692264,692241,692245,692242,692256,141623297,141623325,141623389,141623307,141623313,141623314,141623311,141623317,141623319,692225,413697,141623318,692225,413700,692248,141623297,413746,413731,413722,692260,141623297,141623314,177623056,141623315,692225,413700,692244,141623300,692246] = 247093897723904 := by decide +kernel
theorem c55 : K 247093897723904 [270276449,135138225,67569113,33784557,16892279,2111535,131971,65986,527896,4223176,16892708,67570836] [88285186,9299730432036,692270,692269,692264,692241,692245,141623303,88285188,88285185,141623314,45453877279,141623297,141623331,141623389,141623307,141623313,141623314,692225,88285189,692244,141623297,692242,88285187,88285186,9299730432035,692271,141623297,88285187,88285185,88285185,692238,141623315,692262,141623297,692247,141623297,692235,141623319,692225,692234,692248,141623297,88285189,45453877288,45453877262,9299730432030,9299730432007,2982379171938341,692502,141623297,88285188,88285185,692239,692242,141623297,141623317,141623313,141623315,692225,692247,692244,141623300,88285189,141623331,692225,88285187,88285186,692258,141623297,413697,344065,409601,622593,688129,483328,135169,135169,40674328577,622593,106041344,40674328576] = 248019865829376 := by decide +kernel
theorem c56 : K 248019865829376 [270283348,1081133396,4324533588] [204801,45471633409,40674328578,45471633442,45471633422,45471633422,45471633410,45471633411,45471633484,45471633422,40926126081,40674328577,40926126081,175926199474097160229,40926126081,40674328598,175926199474097160203,40926126107,40674328577,45471633409,40926126081,40674328577,40926126081,40674328577,88285185,88285186,45471633409,45471633429,45471633411,45471633410,45471633433,45471633422,45471633422,45471633410,45471633411,40890474501,45471633421,45471633421,40890474509,45471633445,40890474501,40890474539,40890474614,40890474515,40890474508,40890474599,40890474499,40890474497,40890474590,40890474497,40890474498,40890474497,40890474499,40890474497,45471633409,40890474501,40890474518,45202214965,763789312572723215,764070791844335626,763789312572723201,763789312572723201,764070791844335639,45471633418,40890474499,40890474499,45471633422,40890474497,45471633409,40890474497,40890474508,45471633412,40890474500,40890474497,40674328576] = 248020041990144 := by decide +kernel
theorem c57 : K 248020041990144 [34596268712] [2385275638579362,10477124132937,40674328615,10477124132873,10477124132874,40674328588,40674328613,40674328577,10477124132868,10477124132910,10477124132874,10477124132881,2385275638579233,10477124132915,2385275638579216,10477124132871,10477124132865,2385275638579222,40674328616,10477124132868,10477124132874,10477124132874,40674328588,10477124132868,10477124132896,40674328577,40674328577,10477124132867,10477124132866,10477124132865,10477124132885,2385275638579202,2385275638579217,40674328577,40674328577] = 248020043038720 := by decide +kernel
theorem c58 : K 248020043038720 [34596268713,17298134357,8649067179,2162266795,540566699,135141675,33785419,8446355,2111589,67570880,135141762] [10477124132910,10477124132874,2385275638579399,10477124133038,10477124132874,10477124132870,2385275638579252,2385275638579301,10477124133013,10477124132865,2385275638579216,2385275638579262,2385275638579304,2385275638579210,40674328579,10477124132867,40674328578,40674328619,10477124132892,10477124132872,40674328586,40674328578,10477124132868,2385275638579202,10477124132907,10477124132891,10477124132872,10477124132879,2385275638579202,40674328578,10477124132868,10477124132866,10477124132891,10477124132872,40674328586,10477124132866,10477124132865,40674328577,40674328577,40674328577,45471633409,40674328578,622593,483329,40674328577,344065,204806,204801,31511941121,483329,204802,204801,11645103509505,483329,622593,40674328578,483329] = 248043756584960 := by decide +kernel
theorem c59 : K 248043756584960 [2162268208] [483338,344071,344065,344065,344065,344077,344065,344065,124076034,124076033,483351,344069,344065,344066,483337,344080,344065,344065,483337,483337,483348,159588356,344066,344065,344065,344065,159588376,344067,344065,344065,124076039,124076033,159588381,483329,344069,344065,344066,483336,483350,40890474503,159588364,483347,344068,344065,344071,344065,344065,344083,344065,344065,344065,483342,344080,344099,344065,124076041,344114,344065,344065,124076034,124076033,483364,344068,344065,483339,483350,483337,344077,344065,344066,483346,344077,344065,344065,483345] = 248043773362176 := by decide +kernel
theorem c60 : K 248043773362176 [2162268209] [10412663832590,10412663832577,344066,344065,344065,344065,344091,344065,344065,2665651103662087,2665651103662102,10412663832600,344068,344066,344065,2665651103662102,2665651103662113,10412663832580,10412663832577,344087,344075,344065,344071,344065,344065,344082,344065,344065,344065,344109,344087,344065,344122,344065,344065,344113,344099,344066,344152,344066,344065,344127,344065,344101,344065,344066,344086,344065,344065,344126,344092,344065,344086,344065,344065,344081,344065,344065,344065,344152,344126,344065,344118,344065,344065,344167,344157,344066,344148,344066,344065,344188,344065,344110,344065,344066,344116,344065,344065] = 248043790139392 := by decide +kernel
theorem c61 : K 248043790139392 [1081134105,8649072848] [483329,483366,344068,344065,344081,344065,344065,344081,344065,344065,344065,483374,483339,483350,483337,344080,344143,344065,124076051,344149,344065,344065,124076047,124076033,124076049,483410,344068,344065,344086,344065,344066,344086,344065,344065,483349,483363,483339,483350,483337,483491,483351,483389,483343,483357,483334,483337,483402,483338,483340] = 248043827888128 := by decide +kernel
theorem c62 : K 248043827888128 [8649072849] [483371,483340,483340,483372,483339,483350,483337,483366,483338,483359,483362,483342,483666,483350,483389,483343,483357,483384,483342,483356,483344,483334,483337,483335,483343,483458,483350,483337] = 248043832082432 := by decide +kernel
theorem c63 : K 248043832082432 [4324536425] [483403,483360,483339,483350,483337,483368,483339,483337,483348,483404,483338,483337,483356,483355,483374,483339,483334,483337,483834,483347,483334,483337,483402,483338,483340,483356,483344,483334,483337,483335,483343,483458,483350,483337,483359,483334,483337,483340,483354,483454,483350,483342] = 248043840471040 := by decide +kernel
theorem c64 : K 248043840471040 [34596291408,69192582818] [] = 248043842043904 := by decide +kernel
theorem c65 : K 248043842043904 [138385165638] [] = 248043842306048 := by decide +kernel
theorem c66 : K 248043842306048 [138385165639,17298145705,8649072853,4324536427,1081134107,540567054,34596291520] [484168,344064,483352,483343,483344,483334,483337,344069,344161,344065,124076054,344175,344065,344065,124076049,124076033,124076039,124076047,483458,344068,344065,483344,483348,483340,344077,344065,344066,483340,483359,483337,344083,344065,344065,483349,483342] = 248043958960128 := by decide +kernel
theorem c67 : K 248043958960128 [34596291521,17298145761,8649072881,4324536441,2162268221,1081134111,67570882] [483381,483339,483329,483339,344076,483342,483372,483339,483329,483339,483340,344071,344065,483337,483406,483342,483337,483329,483346,483337,344075,344226,344066,124076087,124076039,124076044,344203,344065,124076073,124076051,124076034,124076050,124076046,483407,344068,344065,483351,622602] = 248044561891328 := by decide +kernel
theorem c68 : K 248044561891328 [540567064] [204803,204801,483343,344068,344065,622611,344066,344065,344065,483339,344078,622647,344067,344065,124076034,483345,344068,344065,483338,622599,483356,622603,344066,344065,344066,622614,10412663832578,344090,344089,344065,344084,344065,344065,344092,344065,344065,344065,344132,344119,344065,344169,344065,344065,344107,344151,344066,344206,344066,344065,344124,344065,344137,344065,344066,344087,344065,344065,622612,483329,622644,483341,10412663832577,622593,344066,344065,344065,344065,622639,483343,483338,622599,2665651103662087,483348,622603,344069,159727631,10412663832599,40926265353,40926265354,10412663832588,10412663832613,10412663832577,622593,344067,344065,344065,124076038,622593,2665651103662102,622612,483329,10412663832577,622593] = 248044629000192 := by decide +kernel
theorem c69 : K 248044629000192 [8649073040] [622608,622602,622621,483329,483360,483339,483350,483337,622604,622625,483343,483338,622599,483356,622603,622603,622609,483329,622600,483330,483334,622599,622736,622606,622608,622616,622601,622609,622622,622609,622620,483329,622601,622598,483330,483334,622599,622631,483329,483338,622602,483353,483344,483334,483337,483335,483343,483458,483350,483337,622609] = 248044633194496 := by decide +kernel
theorem c70 : K 248044633194496 [8649073041,4324536521] [483394,483357,483338,483359,483403,483338,483337,483356,483355,483361,483347,483391,483337,483343,483799,483347,483344,483334,483337,483335,483343,483458,483350,483337,483357,483343,483393,483348,483352,483343,483350,483464,483357,483335,622604] = 248044645777408 := by decide +kernel
theorem c71 : K 248044645777408 [34596292176,69192584354] [622613,622617,622614,622614,622628,622631,622627,622637,622822,622627,622633,622636,622612,622609,622608,622616,622601,622609,622622,622609,622620,622825,622613,622616,622610,622620,622623,622607] = 248044647350272 := by decide +kernel
theorem c72 : K 248044647350272 [69192584355,17298146089,8649073045,4324536523,1081134131] [623002,622627,622623,622620,622623,622604,622607,622609,622624,622613,622605,622646,622607,622620,622600,622629,622614,622660,622613,622976,483329] = 248044696109056 := by decide +kernel
theorem c73 : K 248044696109056 [270283533,135141767,67570884] [344065,622623,483334,622600,483330,483334,622599,483335,483343,622593,344069,159727636,124076070,40926265367,40926265354,622756,344067,344065,344065,124076039,622593,622623,622620,622623,483329,344068,344065,483338,622602,483356,483337,622609,344066,344065,344066,483346,159727647,483331,159727621,622604,159727643,483330,483337,483406,483342,483337,483329,483346,483337,622599,344068,344065,622619,622616,483329,622608,483330,622609,483331,622597,344069,622603,622641,622601,124076034,622593,124076043,622602,622670,622612,622607,622609,344067,344066,159727655,124076041,124076039,124076054,40926265399,40926265352,622671,483329,344068,344065,622610,483331,622602,40674328586] = 248045635633152 := by decide +kernel
theorem c74 : K 248045635633152 [540567080] [204802,204802,344081,10412699484164,40674328592,40674328577,344066,344065,344129,40674328578,344075,344105,40674328595,344067,344066,40674328609,40674328613,40674328577,344066,344066,344065,10412699484161,40674328597,40674328577,344086,159588387,344080,344065,159588353,344066,344065,159588373,159588377,159588374,159588374,344069,159588391,344067,159588369,344073,40890474539,159588468,344066,344066,344065,159588396,159588372,344068,344065,344066,344065,159588353,40674328578,40926126157,40674328577,40926126081,344066,344065,344065,344065,40926126158,40926126090,40926126090,10412699484172,40926126117,344069,40674328615,10477124132873,10477124132874,40674328588,40674328613,40674328577,344068,344065,10477124132893,10477124132874,10412699484172,10477124132868,10412699484193,9317447172096,9317447172097,344067,344065,344065,10477124132871,10477124132865,10412699484182,40926126119,40674328577,40926126081,40674328577] = 248045702742016 := by decide +kernel
theorem c75 : K 248045702742016 [8649073296] [40674328769,40674328577,40674328638,40674328609,40674328613,40674328577,40674328741,40674328588,40674328608,40674328580,40674328941,40674328620,40674328607,40674328616,40674328606,40674328583,40674328983,40674328577] = 248045706936320 := by decide +kernel
theorem c76 : K 248045706936320 [34596293188,69192586378] [] = 248045708509184 := by decide +kernel
theorem c77 : K 248045708509184 [69192586379,17298146595] [] = 248045711130624 := by decide +kernel
theorem c78 : K 248045711130624 [34596293192] [] = 248045712179200 := by decide +kernel
theorem c79 : K 248045712179200 [69192586386] [] = 248045712703488 := by decide +kernel
theorem c80 : K 248045712703488 [138385172774] [] = 248045712965632 := by decide +kernel
theorem c81 : K 248045712965632 [138385172775,17298146597,8649073299,2162268325,1081134163,540567082] [40674329735,40674328578,344064] = 248045836959744 := by decide +kernel
theorem c82 : K 248045836959744 [34596293312] [10412699484340,344164,40674328594,40674328608,40674328611,40674328577,344068,344065,10412699484212,10412699484260,344122,344065,344065,10412699484167,10412699484253,40674328619,344067,344066,40674328606,40674328638,40674328577,344066,344066,344065,10412699484192,10412699484190,10412699484183,40674328578,40674328577] = 248045838008320 := by decide +kernel
theorem c83 : K 248045838008320 [34596293313,17298146657,8649073329,4324536665,2162268333,1081134167,135141771,33785443,8446361,135141792,540567172,8649074768] [344388,10412699484219,10412699484271,10412699484170,344304,344065,10412699484177,10412699484216,10412699484315,10412699484185,40674328579,344067,344066,40674328595,40674328618,40674328601,40674328578,344068,344065,10412699484176,10412699484201,10412699484185,10412699484235,40674328578,344067,344066,40674328603,40674328606,40674328581,40674328577,622593,483329,40674328577,204800,483336,40674328577,622593,622599,622598,483330,483334,622599,40674328578,40674328607,622596,483329,40674328577,622601,622619,622603,622610,622597,622614,483329,40674328577,622593] = 248051880951808 := by decide +kernel
theorem c84 : K 248051880951808 [34596299076] [483474,483350,483389,483343,483357,483334,483337,483402,483338,483340,483356,483344,483334,483337,483335,483343,483458,483350,483337] = 248051882000384 := by decide +kernel
theorem c85 : K 248051882000384 [34596299077,17298149539,4324537385,2162268693,1081134347,8649074784] [483359,483351,483740,483345,483329,483339,483345,483329,483339,483340,483366,483342,483329,483339,483342,483340,483347,483337,483329,483346,483337,483386,483343,483329,483339,483340,483343,483337,483329,483346,483337,483353,483330,483346,483342,483407,622593,40674328578,483329,622603,88285187,88285185,622593,622601,31763669002,622593,622598,31763668994,31763668998,622599,2665651103662082,2665651103662111,622596,483329,40674328577,622593,622598,88285188,622593,622601,483330,2665651103662082,622613,483329,622600,483330,483329,483339,2665651103662085,622596,40674328578,88285187,88285186,40890474521,40674328587,10477124132875,10477124132865,10477124132875,40674328581,10477124132871,40674328578,10477124132868,40674328577,622593,483329,40674328577] = 248051948060672 := by decide +kernel
theorem c86 : K 248051948060672 [34596299140] [483352,483343,483344,483334,483337,483844,483377,483344,483348,483340,483356,483419,483343,483351,483359,483337,483359,483334,483337,483461,483338,483340,483359,483337,483365,483342] = 248051949109248 := by decide +kernel
theorem c87 : K 248051949109248 [69192598282] [483380,483339,483329,483339,483356,483372,483339,483329,483339,483340,483357,483337,483406,483342,483337,483329,483346,483337] = 248051949633536 := by decide +kernel
theorem c88 : K 248051949633536 [69192598283,17298149571,4324537393,2162268697,1081134349,540567175,540567176] [483329,483344,483329,483339,483345,483329,483339,483340,483343,483337,483329,483346,483337,483495,483351,622603,40674328578,483329,622609,622601,483330,622616,483329,622600,483330,483329,483339,622602,40674328608,40674328613,40674328607,40674328586,40674328583,622593,622618,622612,622611,622641,622601,622597,622614,622670,622612,622607,622609,483329,40674328577,622593,483350,483329,483341,483329,483359,622593,622606,483330,483329,483350,483337,483329,622593,622603,622613,622607,483329,40674328578,40674328600,40674328687,40674328578,622593,483329,40674328577,204800] = 248052145192960 := by decide +kernel
theorem c89 : K 248052145192960 [4324537416] [204801,483461,483348,483384,483342,483356,483344,483334,483337,483335,483343,483458,483350,483337,483357,483343,483393,483348,483366,483348,483708,483344,483329,483339,483342,483340,483347,483337,483329,483346,483337,483386,483340,483340,483342,483350,483361,483346,483337,483329,483346,483337,483341,483350,483349,483330,483353,483335,483404] = 248052153581568 := by decide +kernel
theorem c90 : K 248052153581568 [4324537417] [159588373,159588368,159588376,159588361,159588369,159588382,159588369,159588380,483329,483347,483344,483334,483337,483335,483343,483458,483350,483337,159588369,483340,483343,159588353,159588383,159588380,159588383,483329,159588373,483331,159588357,159588381,483330,483337,159588353,159588374,483337,159588556,159588377,159588376,159588377,159588375,159588372,159588365,483329,159588365,483330,483329,483339,159588362,483340,483337,483329,483346,483337,159588359,159588372,159588367,159588369,483329,483345,483337,483329,483346,483337,483341,483350,483349,483330,483353,483335,483404,159588353] = 248052161970176 := by decide +kernel
theorem c91 : K 248052161970176 [34596299344] [10412663833220,10412663832577,10412663832705,10412663832619,10412663832606,10412663832599,10412663832578] = 248052163018752 := by decide +kernel
theorem c92 : K 248052163018752 [34596299345,17298149673,8649074837,4324537419,1081134355] [10412663832857,10412663832578,10412663832962,10412663832612,10412663832586,10412663832736,10412663832578,10412663832916,10412663832577,483329] = 248052212301824 := by decide +kernel
theorem c93 : K 248052212301824 [4324537424] [88285185,483351,483342,483342,483343,88285189,88285272,88285185,31763669028,31763669002,31763668998,31763669001,88285345,88285185,88285185,31763668994,31763668993,483393,88285188,483329,483343,483351,483359,483337,88285202,483329,88285186,483347,88285198,483329,88285185,483356,483335,483386,483337,483340,88285195,483341,483337,483406,483342,483337,483329,483346,483337,88285194,88285185,483364,483337,483350,88285193,31763669073,31763668993,31763669003,88285352,88285186,31763669011,88285257,88285185,31763669032,31763669009,31763668994,31763669017,31763668999,483404,88285188,483329,483350] = 248052220690432 := by decide +kernel
theorem c94 : K 248052220690432 [34596299400] [483365,483339,483334,483337,483335,483343,483350,40890474501,40890474516,10477124132927,10477124132874,40890474663,40890474507,40890474505,10477124132896,10477124132874,10477124132870,40890474650,40890474498,40890474497,10477124132872,10477124132865,483464,40890474500,483329,483338,40890474506,483356,483337,483365,483342,40890474508,483329,40890474498,483346,40890474527,483331,40890474501,40890474510,483329,40890474498,40890474515,483331,40890474501,40890474508] = 248052221739008 := by decide +kernel
theorem c95 : K 248052221739008 [34596299401,17298149701,8649074851] [40890474523,483330,483337,483406,483342,483337,483329,483346,483337,40890474517,483330,40890474497,483410,483348,483330,483346,483342,40890474501,40890474497,483402,483346,483330,483353,483335,40890474501,40890474507,10477124132964,10477124132865,10477124132875,10477124132877,10477124132871,40890474729,40890474498,40890474535,10477124132873,10477124132955,10477124132872,40890474578,40890474498,40890474519,40890474503,10477124132867,10477124132914,10477124132872,10477124132868,483402,40890474500,483329,40890474514,483331,40890474506] = 248052229079040 := by decide +kernel
theorem c96 : K 248052229079040 [69192598816] [2665651103662259,2665651103662293,2665651103662144,2665651103662132,2665651103662180,2665651103662157,2665651103662100,2665651103662173] = 248052229603328 := by decide +kernel
theorem c97 : K 248052229603328 [69192598817] [2665651103662109,2665651103662112,2665651103662116,2665651103662151,2665651103662180,2665651103662081,2665651103662142,2665651103662110,2665651103662142,2665651103662174,2665651103662081,2665651103662112,2665651103662081,2665651103662112,2665651103662110,2665651103662103,2665651103662119,2665651103662084,2665651103662081,2665651103662109,2665651103662081,2665651103662140,2665651103662081,2665651103662085,2665651103662081,2665651103662081,2665651103662095,2665651103662081,2665651103662116,2665651103662081,2665651103662086,2665651103662081,2665651103662081,2665651103662080,2665651103662082,2665651103662081,2665651103662109,2665651103662103,2665651103662082,2665651103662081] = 248052230127616 := by decide +kernel
theorem c98 : K 248052230127616 [138385197636] [2665651103662482,2665651103662191,2665651103662090,2665651103662393,2665651103662136,2665651103662235,2665651103662105] = 248052230389760 := by decide +kernel
theorem c99 : K 248052230389760 [138385197637,69192598819,17298149705,8649074853,4324537427,1081134357] [2665651103662163,2665651103662106,2665651103662208,2665651103662085,2665651103662137,2665651103662100,2665651103662182,2665651103662086,2665651103662158,2665651103662080,2665651103662096,2665651103662121,2665651103662105,2665651103662155,2665651103662087,2665651103662111,2665651103662090,2665651103662164,2665651103662159,2665651103662152,2665651103662084,2665651103662081,2665651103662121,2665651103662122,2665651103662105,2665651103662083,2665651103662149,2665651103662085,2665651103662081,2665651103662152,2665651103662081,2665651103662082,2665651103662107,2665651103662110,2665651103662085,2665651103662086,2665651103662081,2665651103662121,2665651103662105,2665651103662082,2665651103662081,2665651103662082,2665651103662081,2665651103662081,483329] = 248052279410688 := by decide +kernel
theorem c100 : K 248052279410688 [69192598912] [483357,483337,483406,483342,483337,483329,483346,483337] = 248052279934976 := by decide +kernel
theorem c101 : K 248052279934976 [69192598913] [483329,483344,483329,483339,483345,483329,483339,483340,483343,483337,483329,483346,483337,483495,483351,483350,483340,483347,483337,483329,483346,483337,483341,483350,483484,483350,483357,483337,483329,483346,483337,483353,483330,483346,483342,483344,483330,483353,483335,483552,483354,483340] = 248052280459264 := by decide +kernel
theorem c102 : K 248052280459264 [34596299457,17298149729,8649074865,4324537433,2162268717,1081134359,135141795,33785449,16892725,8446363] [483349,483329,483337,483348,483337,483329,483372,483346,483329,483350,483337,483329,483351,483330,483395,483350,483337,483329,483337,483355,483330,483390,484164,483348,483338,483329,483352,483346,483342,483329,483346,483360,483338,483329,483353,483340,483396,622593,40674328578,483329] = 248060131147776 := by decide +kernel
theorem c103 : K 248060131147776 [2111591,263949,131975,32994,65990,1055856,67574848,135149698,2162395184,17299161480] [344065,204806,204801,483355,483329,159727626,483330,483329,483350,483337,483329,10412699484181,483438,483343,483338,483329,483352,622599,344068,344065,622610,483330,10412699484162,622652,483329,622616,483330,483329,622609,483331,10412699484165,622594,40674328578,344067,344066,159727669,159727627,40674328587,40926265377,40926265352,40926265345,40926265369,40674328581,40926265349,40674328578,40926265346,40674328577,622593,483329,40674328577,622610,483330,483329,40674328578,483350,483338,483329,622598,40674328578,483329,344069,483345,483342,483329,159727649,483330,483329,10412699484219,10412699484165,483330,622593,40674328578,483329,692225,622593,413696,479232,135170,135169,135169,11516557459457,88215554,483329,11516557459458,413697,479233,413724,413697,483338,483340,483340,483372,483339,483350,483337,692236,413697,479233,413709,413697,483334,413707,413698,413705,413697,483339,413700,692229,483346,413706,479236,483334,483337,692225,413700,692243,413699,413697,483338,413700,159588379,413698,413697,159588357,413699,413704,413698,159588362,483329,483360,483339,483350,483337,159588364,159588385,483343,483338,159588359,483356,159588363,413697,479233,159588361,413699,413697,479234,483334,159588359,413701,413698,159588368,483329,413700,483353,413706,479236,483334,483337,413699,413697,483343,413700,413716,413698,413708,413697,483338,413700,159588363,692225] = 250174079238144 := by decide +kernel
theorem c104 : K 250174079238144 [34598322962] [413713,413705,413697,413713,413699] = 250174080286720 := by decide +kernel
theorem c105 : K 250174080286720 [34598322963,8649580741] [413697,413710,413697,413715,413698,413705,413697,413714,413713,413727,413712,413697,413727,413698,413714,413697,413710,413732,413720,413733,413727,413697,413721,413716,413698,413708,413697,413749,413723,413731,413719,413697,413729,413699,413704,413723,413722,413720,413729,413697,413716,413698,413699,413731,413716,413731,413741,413728,413697,413736,413698,413699,413743,413742,413721,692225] = 250174085529600 := by decide +kernel
theorem c106 : K 250174085529600 [4324790371] [413717,413699,692225,413721,692236,413700,692225,413699,692277,692269,692263,692239,692284,692288,692247,692239,692453,413697,413728,692253,413700,692243,413699,413697,692274,413700,692245,413706,413749,413711,413719,413716,413698,413716,413697,413739,413740,413712,692235,413742,413728,413697,413736,413698,413699,413743,413742,413721,692225,692255,692236,413709,692240,413700,692225,413699,177623070,692252,413700,413707] = 250174093918208 := by decide +kernel
theorem c107 : K 250174093918208 [1081197593,540598797] [483329,692280,692288,692247,692239,483338,483343,692272,483329,692233,483355,483337,483413,692262,483349,483344,483334,483337,692225,692262,692250,692236,483338,692244,483331,2948238745337873,2948238745337944,2948238745337973,2948238745337873,2948238745337866,2948238745337883,2948238745337857,2948238745337864,2948238745337862,2948238745337861,2948238745337859,2948238745337877,2948238745337867,2948238745337861,2948238745337859,2948238745337864,2948238745337893,692225,483329,2948238745337857,2948238745337857,413697,479233] = 250174194581504 := by decide +kernel
theorem c108 : K 250174194581504 [4324790384] [413716,413697,413697,483329,413701,413698,483331,413705,413697,479235,413711,413697,413697,413705,413697,413715,413698,413705,413697,413720,413697,413697,413713,413697,413727,413698,413714,413697,413719,413703,413697,413708,413697,413697,413723,413727,413697,413721,413716,413698,413708,413697,483338,483377,483344,483348,483340,483356,483419,483343,483351,483359,483337,483359,483334,483337,483461,483338,483340,483359,483337,483365,483342,413707,479233,483344,483329,483339,413707,479236,483329,483339,483340,413702,413697,479234,479233,483346,483337,413706,413710,413698,413710,413697,483338,413700,692229] = 250174202970112 := by decide +kernel
theorem c109 : K 250174202970112 [4324790385,69196646176] [413717,413703,413697,692225,483329,413700,483334,483337,692225,413699,413697,413715,413703,413697,692235,413723,692253,413700,692243,413699,413697,413721,413712,413697,413698,413697,413736,413711,413719,413716,413698,413716,413697,692225,483329,483344,483334,483337,483461,483338,483340,483359,483337,483365,483342,692235,692249,692251,692236,692263,483329,483350,483342,692235,692240,413704,479233,483347,692232,692240,483331,413706,479235,479234,483346,483342,692225,413700,692250,413699,413697,483335,413700,413726,413703,413697,692235,413723,692253,413700,692243,413699,413697,413724,413699,692225,413718,692255,413700,692225,413699,413724,413699,413698,413738,413728,413697,413736,413698,413699,692225] = 250174211883008 := by decide +kernel
theorem c110 : K 250174211883008 [69196646177] [692306,692284,692255,692243,692235,692704,692517,692255,692236,692255,692253,692245,692235,692300,692254,692238] = 250174212407296 := by decide +kernel
theorem c111 : K 250174212407296 [34598323089,17299161545,8649580773,4324790387,1081197597,540598799,33787425,135149704] [413697,413742,413742,413697,413756,413710,413698,413710,413697,413744,413733,413737,692229,692252,692240,692235,413706,692284,413700,692250,413699,413697,177623078,692262,413700,692244,413703,692265,692229,413709,177623064,692256,413700,692225,413699,692268,413700,692234,413713,483329,413697,622593,688129] = 250175670976512 := by decide +kernel
theorem c112 : K 250175670976512 [1081197640] [204801,622611,413699,413697,622613,622598,622605,622608,622627,11516557459486,622596,622603,622624,622614,413697,11516557459458,622593,622633,413699,413697,622620,413700,413698,622593,11516557459473,622596,413708,11516557459464,11516557459462,11516557459461,159797249,622603,413700,11516557459457,622593,413724,177414155,177414195,177414208,177414167,177414159,177414202,177414240,413697,413723,177414175,413700,177414145,413699,177414176,413700,177414155,413716,413741,413728,413697,413736,413698,413699,413743,413742,413721,177414145,413719,413710,413697,413725,413711,177414154,177414170,413700,177414159,177414175,413700,622599] = 250175704530944 := by decide +kernel
theorem c113 : K 250175704530944 [1081197641,540598821,17299162304] [11516557459459,45489529066,45489528847,45489528898,45489528841,45489529060,45489528853,45489528873,45489528962,45489528865,11516557459473,11516557459544,11516557459573,11516557459473,11516557459466,11516557459483,11516557459457,11516557459464,11516557459462,11516557459461,11516557459459,11516557459477,11516557459467,11516557459461,11516557459459,11516557459464,11516557459493,2667863280255084,2667863280255055,2667863280255000,2667863280254995,2667863280254985,2667863280255008,2667863280254999,2667863280254985,2667863280254995,2667863280255016,45489528834,11516557459457,11516557459457,622593,11516557459458,413697,11516557459458] = 250175807291392 := by decide +kernel
theorem c114 : K 250175807291392 [34598324610] [622606,413698,413697,413697,622605,413699,413697,622609,413701,413698,622608,413711,413705,413697,413729,413699,622593,622606,413708,622593,413698,622631,413699,413697,622620,413700,413698,622593,622757,622603,622609,622630,622607,622620,622633,622601,622607,622609,622613,622660,622604,622598,622606,622611,622618,622883] = 250175808339968 := by decide +kernel
theorem c115 : K 250175808339968 [34598324611,69196649224] [413697,622602,413699,413697,622597,622614,413701,413698,622602,413704,159797260,622607,413700,413743,413742,413697,413756,413710,413698,413710,413697,413744,413733,413737,622597,622632,413699,413697,622607,622609,413700,413698,622593,622607,413704,159797269,622597,413700,413716,413703,413697,413708,413697,413697,413723,413727,413697,413721,413716,413698,413708,413697,413724,413699,413698,413718,413729,413697,413716,413698,413699,413724,413699,413698,413738,413728,413697,413736,413698,413699,413720,413699,413698,413734,413745,413697,413717,413698,413699] = 250175809912832 := by decide +kernel
theorem c116 : K 250175809912832 [138393298450] [] = 250175810174976 := by decide +kernel
theorem c117 : K 250175810174976 [138393298451] [] = 250175810437120 := by decide +kernel
theorem c118 : K 250175810437120 [34598324613,17299162307,4324790577,2162395289,1081197645,540598823,67574853,33787427,8446857,4223429,135149760,270299522] [413697,413742,413742,413697,413756,413710,413698,413710,413697,413744,413733,413737,413738,413767,413697,413726,413713,413698,413705,413697,413756,413717,413737,413787,413758,413697,413749,413723,413698,413714,413697,413779,413746,413728,413766,413758,413697,413737,413698,413699,413743,413727,413728,622593,11516557459459,11516557459459,413697,692225,622593,483329,11516557459458,413697,479233,204800] = 250190837579776 := by decide +kernel
theorem c119 : K 250190837579776 [8649584736] [413715,413697,413697,483339,413701,413698,483336,413706,413697,479235,622596,622606,483330,413700,622608,413698,413697,413697,483337,413700,483334,622602,413698,413698,479235,483337,159797249,622593,622604,413698,413697,413697,622606,413699,413697,622597,622614,413701,413698,622602,413725,413709,413697,413709,413697,413697,413745,413742,413697,413756,413710,413698,413710,413697,622602,483329,622605,483330,483329,483339,622602,622627,622610,622607,622609,483329,622606,483353,622603,413697,479233] = 250190841774080 := by decide +kernel
theorem c120 : K 250190841774080 [8649584737,4324792369] [413719,413703,413697,177414157,483329,413700,483339,177414152,413699,413697,479235,483352,413700,413714,413697,413709,413697,413697,483337,413700,483334,483340,413701,413698,479235,483337,413705,413697,479235,177414145,413727,413709,413697,413709,413697,413697,413745,413742,413697,413756,413710,413698,413710,413697,177414154,177414180,413700,177414162,413699,413697,177414159,177414169,177414160,177414155,413706,177414204,413700,177414170,413699,413697,483335,483347,177414152,177414160,483331,177414176,177414149,177414231,483329,483351,177414155,177414167,483331,413710,479233,622593] = 250190854356992 := by decide +kernel
theorem c121 : K 250190854356992 [2162396185,1081198093,540599047,67574881,33787441,16893721,8446861,4223431,527929,263965,131983,8249,264000,528002,1056006] [413733,413709,413697,413709,413697,413697,413745,413742,413697,413756,413710,413698,413710,413697,622602,622617,413708,622618,413698,413697,413697,159797272,622654,413699,413697,622612,622605,413700,622609,413698,413698,622608,622608,413709,622593,413698,2948238745337875,622608,413699,413697,2948238745337861,2948238745337861,622593,622609,413700,413698,622593,413744,413699,413698,413752,413758,413697,413737,413698,413699,622593,2948238745337859,2948238745338039,2948238745337894,2948238745337875,2948238745337920,2948238745337861,2948238745337879,2948238745337867,2948238745337861,2948238745337862,2948238745337864,2948238745337887,2948238745337857,2948238745337858,2948238745337862,2948238745337862,2948238745337859,2948238745337858,2948238745337871,2948238745337893,2948238745337870,2948238745337875,2948238745337881,2948238745337869,2948238745337864,2948238745337858,622607,2948238745337858,413697,2948238745337858,483329,413697,692225,622593,11516557459459,483329,413697,344065,409601,475137,135168] = 255327215812608 := by decide +kernel
theorem c122 : K 255327215812608 [16896112,135168904] [483345,344071,344065,344065,344065,413697,479233,344069,344065,344066,409603,413697,479235,344073,344065,344065,409603,409601,475139,692225,483348,344068,344065,344071,344065,344065,123092997,692228,413697,479233,344068,344065,409605,413698,483331,409609,413697,479235,692225,344067,344065,344065,409603,409601,344089,344075,344065,344071,344065,344065,692245,413697,344069,413707,413697,344078,344066,409605,413697,413708,413698,413710,413697,692235,344068,344065,409605,413698,409609,413697,692235,344067,344065,344065,409603,409601,483338,413697,344065,483344,159518724,344066,344065,344065,344065,123092995,413700,479233,344069,344065,344066,409602,409602,483331,409609,413697,40890404865,159518721,483347,344068,344065,344071,344065,344065,123092997,344069,344065,344065,344065,413697,479233,344068,344065,409605,413698,483331,409609,413697,479235,344066,344065,344066,409603,413697,479235,344067,344065,344065,409603,409601,159518721,159518742,413698,413697,344069,159518728,344075,344065,159518744,344066,344065,344065,344065,413711,344069,413705,413697,413708,413698,413710,413697,159518731,344066,344066,344065,409603,413705,159518734,413698,413698,159518730,344068,344065,409605,413698,159518736,344066,344065,344066,409602,409602,409612,413697,40890404865,159518721,483329,413697,344065,692225] = 255329631731712 := by decide +kernel
theorem c123 : K 255329631731712 [1081351240] [344085,344065,344065,344065,413715,344072,344066,344065,409603,409601,413708,413698,413710,413697,344079,344065,344066,409602,409602,409609,413697,344077,344065,344065,409603,409601,344093,344075,344065,344071,344065,344065,344086,344065,344065,344065,413697,344069,413707,413697,344078,344066,409605,413697,413708,413698,413710,413697,344076,344066,344065,413700,413713,413697,344077,344065,409605,413698,409609,413697,344076,344065,344066,409603,413697,344076,344065,344065,409603,409601,413729,413697,344069,344084,344065,344090,344065,344065,344084,344065,344065,344065,413711,344069,413705,413697,413708,413698,413710,413697,344077,344066,409605,413707,413698,413719,413697,344066,344066,344065,409603,413705,413721,413698,413708,413697,344068,344065,409605,413698,409618,413697,344072,344065,344066,409602,409602,409612,413697,344076,344065,344065,409603,409601,413721,344069,344095,344065,344078,344065,344065,344083,344065,344065,344065,413710,344069,413705,413697,413715,413698,413705,413697,344077,344066,409605,413697,413727,413698,413714,413697,344072,344066,344065,409603,409601,413721,413716,413698,413708,413697,344077,344065,409605,409603,344066,344065,344066,409602,409603,344067,344065,344065,409603] = 255329665286144 := by decide +kernel
theorem c124 : K 255329665286144 [1081351241,540675621,270337811,67584453] [344111,344098,344065,344095,344065,344065,344104,344065,344065,344065,344201,344161,344065,344199,344065,344065,344299,344148,344066,344169,344066,344065,344216,344065,344138,344065,344066,344152,344065,344065,413756,344065,692225] = 255330437038080 := by decide +kernel
theorem c125 : K 255330437038080 [1081351264] [413722,413697,344069,344084,344065,344090,344065,344065,344084,344065,344065,344065,413711,344069,413705,413697,413708,413698,413710,413697,344077,344066,409605,413707,413698,413719,413697,344066,344066,344065,409603,413705,413721,413698,413708,413697,344068,344065,409605,413698,409618,413697,344072,344065,344066,409602,409602,409612,413697,344076,344065,344065,409603,409601,692225,413713,344071,344079,344065,692262,344067,344065,344065,692225,413697,344069,413716,692231,413700,692248,413699,413697,344067,344066,413700,413710,413698,692233,344068,344065,409604,409620,413698,177553409,409612,413697,692225,344067,344065,344065,413723,413699,692225,344069,692272,344068,344065,692249,344067,344065,344065,692243,413697,344069,413723,692253,413700,692243,413699,413697,344076,344066,409604,409615,177553420,413700,413716,413698,413716,413697,692225,344068,344065,409604,409602,409603,692225,344067,344065,344065,409603] = 255330470592512 := by decide +kernel
theorem c126 : K 255330470592512 [1081351265,540675633,270337817,135168909,67584455,16896114] [692291,344069,692281,344068,344065,692287,344067,344065,344065,177553444,692235,692256,692253,692260,692244,344069,692254,692282,692262,692250,692236,344077,344065,692450,344069,692269,692264,692241,692245,344073,344066,177553429,692357,344068,344065,177553468,177553419,692300,344067,344065,344065,692240,413704,344065,483328] = 255333658263552 := by decide +kernel
theorem c127 : K 255333658263552 [2162702720] [483370,344068,344065,483341,344080,344065,344065,483338,483337,344077,344065,344065,344065,483345,483362,483343,483344,483334,483337,344069,344161,344065,124076054,344175,344065,344065,124076049,124076033,124076039,124076047,483458,344068,344065,483344,483348,483340,344077,344065,344066,483340,483359,483337,344083,344065,344065,483349,483342,692235,692289,483329,344068,344065,483338,483350,483337,692236,344067,344065,344065,483337,177553434,692235,692256,483329,483339,483334,483337,692225,692244,344069,692254,124076047,692265,692262,692250,692236,344077,344065,124076054,124076044,692381,483329,344068,344065,483338,483340,177553437,483331,483365,483342,692235,344067,344065,344065,692240] = 255333675040768 := by decide +kernel
theorem c128 : K 255333675040768 [2162702721,1081351361] [692287,344069,692311,344068,344065,692259,344067,344065,344065,177553443,692234,692271,692282,692262,692250,692236,344078,692237,692279,692239,692245,344068,344065,692449,344069,692284,692255,692243,692235,344083,344066,177553461,177553429,692391,344068,344065,177553431,692262,344067,344065,344065,692238,483335] = 255333725372416 := by decide +kernel
theorem c129 : K 255333725372416 [34603243584] [692271,692282,692262,692250,692236,483338,483347,692284,483329,483343,692236,692243,483331,483359,483334,483337,483461,483338,483340,483359,483337,483365,483342,692235] = 255333726420992 := by decide +kernel
theorem c130 : K 255333726420992 [34603243585,17301621793,8650810897,4325405449,2162702725,1081351363,270337841,135168921,67584461,33792231,4224029,2112015,132001,528008,1056018,16896304] [483358,692225,692247,692255,483329,483342,692232,692240,483331,692267,692242,692257,692262,692247,692240,692235,692256,692229,692697,483329,483344,483329,483339,483345,483329,483339,483340,483343,483337,483329,483346,483337,483495,483351,692235,483346,692232,692240,483331,483353,483330,483346,483342,692225,692303,692239,692242,692235,483335,692248,483331,344078,413697,479233,344065,409601,622593,688129,135168,135168] = 255741680156672 := by decide +kernel
theorem c131 : K 255741680156672 [67585220] [622614,344066,344065,344065,344065,622598,413705,622597,344066,344066,344065,409603,409601,622609,413701,413698,622608,344069,344065,344066,409602,409603,622593,413719,344069,344095,344065,344078,344065,344065,344083,344065,344065,344065,413710,344069,413705,413697,413715,413698,413705,413697,344077,344066,409605,413697,413727,413698,413714,413697,344072,344066,344065,409603,409601,413721,413716,413698,413708,413697,344077,344065,409605,409603,344066,344065,344066,409602,409603,344067,344065,344065,409603,622593,344084,622600,622598,344076,344065,622593,344066,344065,413697,344069,413705,413697,413729,413699,622593,344066,344066,344065,409603,409601,622620,413700,413698,622593,344068,344065,344066,344065,622593,622615,622598,344077,622600,622608,344079,344065,622618,344066,344065,344065,344065,622614,622606,622601,622605,622598,622609,622631,344069,622676,344067,344065,344065,622643,622607,622620,622600,622629,344069,622708,344066,344066,344065,622601,622607,622609,622613,622660,344068,344065,622610,344066,344065,344066,159727653,622593,413697,344065] = 255742217027584 := by decide +kernel
theorem c132 : K 255742217027584 [1081363536] [413722,344069,344095,344065,344078,344065,344065,344083,344065,344065,344065,413710,344069,413705,413697,413715,413698,413705,413697,344077,344066,409605,413697,413727,413698,413714,413697,344072,344066,344065,409603,409601,413721,413716,413698,413708,413697,344077,344065,409605,409603,344066,344065,344066,409602,409603,344067,344065,344065,409603,177344513,413722,413699,177344513,344069,177344560,344068,344065,177344537,344067,344065,344065,177344531,413697,344069,413723,177344541,413700,177344531,413699,413697,344076,344066,409604,409615,45453807628,413700,413716,413698,413716,413697,177344513,344068,344065,409604,409602,409603,177344513,344067,344065,344065,409603,344087,177344558,344068,344065,344067,344065,177344513,413697,344069,413718,177344543,413700,177344513,413699,344067,344066,409604,409632,413697,45453807617,45453807628,413709,413698,413699,177344513,344068,344065,177344513,344067,344065] = 255742250582016 := by decide +kernel
theorem c133 : K 255742250582016 [1081363537,540681769,270340885,135170443,33792611,135170448] [177344576,344069,177344599,344068,344065,177344547,344067,344065,344065,45453807651,177344522,177344559,177344570,177344550,177344538,177344524,344078,177344525,177344567,177344527,177344533,344068,344065,177344737,344069,177344572,177344543,177344531,177344523,344083,344066,45453807669,45453807637,177344679,344068,344065,45453807639,177344550,344067,344065,344065,177344526,413703,344065,622593] = 255744096075776 := by decide +kernel
theorem c134 : K 255744096075776 [2162727184] [123867146,622596,344066,344065,344065,344065,123867144,622599,622612,344067,344065,344065,622601,31763599370,622593,622598,31763599362,31763599366,622599,622631,123867137,344069,344065,344066,123867149,123867156,159727626,622601,123867176,344068,344065,123867149,344080,344065,344065,123867146,123867145,344077,344065,344065,344065,123867153,123867170,123867151,123867152,123867142,123867145,344069,344161,344065,31763599382,344175,344065,344065,31763599377,31763599361,31763599367,31763599375,123867266,344068,344065,123867152,123867156,123867148,344077,344065,344066,123867148,123867167,123867145,344083,344065,344065,123867157,123867150,622603] = 255744112852992 := by decide +kernel
theorem c135 : K 255744112852992 [2162727185,1081363593] [622614,622598,344077,622600,622608,344079,344065,622618,344066,344065,344065,344065,622614,622606,622601,622605,622598,622609,622631,344069,622676,344067,344065,344065,622643,622607,622620,622600,622629,344069,622708,344066,344066,344065,622601,622607,622609,622613,622660,344068,344065,622610,344066,344065,344066,159727653,622593,123867137] = 255744163184640 := by decide +kernel
theorem c136 : K 255744163184640 [540681797,270340899] [622612,622601,622605,622598,622609,622631,123867137,123867185,123867152,123867156,123867148,622604,622603,123867138,123867142,622599,622630,622607,622620,123867137,123867146,622602,123867164,123867145,622609,622603,622601,123867138,622616,123867137,622600,123867138,622593,123867147,622602,622782,622618,622612,622611,622641,622601,622597,622614,622670,622612,622607,622609,123867137,622601,622598,123867138,622593,123867147,622602,622628,123867137,622606,123867154,123867137,123867147,123867153,123867137,123867147,123867148,123867151,123867145,123867137,123867154,123867145,123867303,123867159,622603,344065] = 255744364511232 := by decide +kernel
theorem c137 : K 255744364511232 [4325454400] [344109,344098,344065,344095,344065,344065,344104,344065,344065,344065,344201,344161,344065,344199,344065,344065,344299,344148,344066,344169,344066,344065,344216,344065,344138,344065,344066,344152,344065,344065,45489459260] = 255744372899840 := by decide +kernel
theorem c138 : K 255744372899840 [4325454401,34603635216] [45489459279,344068,344065,45489459210,45489459251,344067,344065,344065,45489459254,45489459237,45489459236,344096,11645355167803,344266,344065,11645355167766,344236,344065,344065,11645355167751,11645355167772,45489459322,344068,344065,11645355167817,45489459276,344067,344065,344065,45489459224,344147,344187,344065,344119,344065,344065,344117,344065,344065,344065] = 255744382337024 := by decide +kernel
theorem c139 : K 255744382337024 [69207270434] [344344,344221,344065,344291,344065,344065] = 255744382861312 := by decide +kernel
theorem c140 : K 255744382861312 [69207270435,17301817609,8650908805,4325454403,1081363601] [344069,344273,344066,344318,344066,344065,344255,344065,344127,344065,344066,344107,344065,344065,45489459229] = 255744431620096 := by decide +kernel
theorem c141 : K 255744431620096 [34603635264] [45489459477,45489459219,45489459291,45489459231,45489459232,45489459680] = 255744432668672 := by decide +kernel
theorem c142 : K 255744432668672 [69207270530] [45489459231,45489459278,45489459214,45489459209,45489459235] = 255744433192960 := by decide +kernel
theorem c143 : K 255744433192960 [69207270531,17301817633,8650908817,4325454409,2162727205,1081363603,270340901,135170451,33792613] [45489459201,45489459719,45489459218,45489459209,45489459235,45489459282,45489459424,45489459232,45489459210,344078,622593] = 255745975123968 := by decide +kernel
theorem c144 : K 255745975123968 [8650909184,34603636740] [622612,622598,344077,622600,622608,344079,344065,622618,344066,344065,344065,344065,622614,622606,622601,622605,622598,622609,622631,344069,622676,344067,344065,344065,622643,622607,622620,622600,622629,344069,622708,344066,344066,344065,622601,622607,622609,622613,622660,344068,344065,622610,344066,344065,344066,159727653,622593,344140,344187,344065,344119,344065,344065,344117,344065,344065,344065] = 255745980366848 := by decide +kernel
theorem c145 : K 255745980366848 [69207273482] [344344,344221,344065,344291,344065,344065] = 255745980891136 := by decide +kernel
theorem c146 : K 255745980891136 [69207273483,17301818371,4325454593,2162727297] [344069,344273,344066,344318,344066,344065,344255,344065,344127,344065,344066,344107,344065,344065,622621,622612,344077,622611,622626,622614,344068,344065,622593,344066,344065,622610,622608,622643,622607,622620,622600,622629,344069,622652,344067,622623,622605,344075,159727667,622721,344066,344066,344065,622611,622605,622624,622620,344068,344065,344066,344065,622593] = 255746008678400 := by decide +kernel
theorem c147 : K 255746008678400 [1081363649] [622612,622619,622626,622614,344069,622604,622617,622611,344068,344065,622624,344066,344065,344065,344065,622620,622609,622630,622607,622620,622633,622601,622607,622609,622613,622660,344069,159727637,622821,344067,344065,344065,622605,622661,622611,622605,622624,622620,344069,159727639,622666,344066,344066,344065,622605,622613,622614,344068,344065,622607,344066,344065,344066,622612] = 255746042232832 := by decide +kernel
theorem c148 : K 255746042232832 [34603636800] [622610,622608,622643,622607,622620,622600,622629,622606,622609,622630,622607,622620,622633,622601,622607,622609,622613,622660,622885,622612,622620,622622,622605,622661,622611,622605,622624,622620] = 255746043281408 := by decide +kernel
theorem c149 : K 255746043281408 [69207273602] [622621,622612,622611,622641,622601,622597,622614,622670,622612,622607,622609,622888,622637,622615,622626,622613,622607,622609,622666,622607] = 255746043805696 := by decide +kernel
theorem c150 : K 255746043805696 [69207273603,17301818401,8650909201,4325454601,2162727301,1081363651,270340913,135170457,67585229,33792615,8448154] [623112,622675,622606,622612,622605,622612,622607,622609,622666,622604,622616,622606,622660,622610,622610,622642,622610,622607,622609,622600,622620,622607,622637,622603,623039,344065,413696] = 255752417574912 := by decide +kernel
theorem c151 : K 255752417574912 [8650910720,69207285768] [622608,413698,413697,413697,622605,413699,413697,622609,413701,413698,622608,622605,622598,622609,622597,622601,622599,622638,622756,622603,622609,622630,622607,622620,622633,622601,622607,622609,622613,622660,413697,413710,413697,413724,413698,413718,413697,413718,413716,413719,622601,622628,413699,413697,622601,622607,413700,622609,413698,413698,159797275,622593,622605,622599,413706,622624,413700,622606,622601,413699,413697,622597,622614,413701,413698,622602,413704,159797260,622607,413700,413743,413742,413697,413756,413710,413698,413710,413697,413744,413733,413737,622597,413716,413703,413697,413708,413697,413697,413723,413727,413697,413721,413716,413698,413708,413697] = 255752422293504 := by decide +kernel
theorem c152 : K 255752422293504 [69207285769,69207285770] [415210] = 255752423342080 := by decide +kernel
theorem c153 : K 255752423342080 [138414571542] [413722,413724,413697,413717,413720,413698,413711,413697,413745,413711,413728,413746,413722,413697,413733,413728,413698,413731,413697,413742,413731,413722,413749,413735,413697,413715,413745,413698,413712,413697,413754,413715,413722] = 255752423604224 := by decide +kernel
theorem c154 : K 255752423604224 [138414571543,17301821443,4325455361] [413741,413742,413697,413756,413710,413698,413710,413697,413744,413733,413737,413738,413767,413697,413726,413713,413698,413705,413697,413756,413717,413737,413787,413758,413697,413749,413723,413698,413714,413697,413779,413746,413728,622603] = 255752434352128 := by decide +kernel
theorem c155 : K 255752434352128 [34603642896] [622610,413708,622593,413698,622631,413699,413697,622620,413700,413698,622593,622606,622609,622630,622607,622620,622633,622601,622607,622609,622613,622660,622885,622612,622620,622622,622605,622661,622611,622605,622624,622620] = 255752435400704 := by decide +kernel
theorem c156 : K 255752435400704 [34603642897,17301821449,8650910725,4325455363] [413697,413742,413742,413697,413756,413710,413698,413710,413697,413744,413733,413737,622597,159797268,622654,413699,413697,622612,622605,413700,622609,413698,413698,622608,622604,622616,622606,413700,159797267,622615,413700,622642,413699,413697,622607,622609,413700,413698,622593,622607,413704,159797269,622597,413700,413754,413758,413697,413737,413698,413699,413743,413727,413728,622593] = 255752451129344 := by decide +kernel
theorem c157 : K 255752451129344 [34603642912] [622607,622609,622630,622607,622620,622633,622601,622607,622609,622613,622660,622609,622599,622637,622601,622607,622609,622604,622615,622620,622864,622606,622607,622609,622654,622611,622605,622628,622605,622613,622614] = 255752452177920 := by decide +kernel
theorem c158 : K 255752452177920 [69207285826] [622631,622600,622601,622607,622600,622597,622614,622670,622605,622599,622638,622603,622616,622606,623111,622675,622606,622612,622605,622612,622607,622609,622666,622604,622616,622606,622660,622610,622610] = 255752452702208 := by decide +kernel
theorem c159 : K 255752452702208 [69207285827,17301821457,8650910729,4325455365,2162727683,540681921] [622889,622637,622608,622603,622606,622616,622606,622660,622621,622607,622638,622601,622616,622606,622606,622637,622621,623007,413697] = 255752551792640 := by decide +kernel
theorem c160 : K 255752551792640 [69207286016,138414572034] [622609,413703,622608,413698,413697,413697,622634,413699,413697,622601,622607,413700,622609,413698,413698,159797275,622593,413727,413709,413697,413709,413697,413697,413745,413742,413697,413756,413710,413698,413710,413697,622602,622617,413708,622618,413698,413697,413697,159797272,622654,413699,413697,622612,622605,413700,622609,413698,413698,622608,623032,622605,622601,622607,622672,622606,622612,622605,622635,622608,622603,622606,622616,622606,622660] = 255752552579072 := by decide +kernel
theorem c161 : K 255752552579072 [138414572035] [622605,622597,622614,622627,622610,622607,622609,622628,622601,622616,622606,622606,622637,623208] = 255752552841216 := by decide +kernel
theorem c162 : K 255752552841216 [34603643009,17301821505,8650910753,4325455377,2162727689,1081363845,540681923,135170481,67585241,33792621,16896311,2112039,264005,132003,66002,1056048,8448392,16896786] [413697,622634,413699,413697,622607,622616,413700,622602,413698,413698,159797269,622593,622605,413708,622621,413700,413756,413761,413697,413749,413732,413698,413722,413697,413757,413724,413731,622603,159797271,622650,413699,413697,622601,622609,622610,413700,622599,413698,413698,622604,622617,413705,159797268,622609,413700,344069,409601,692225,622593,483328,135168,135168,135168] = 256776767275008 := by decide +kernel
theorem c163 : K 256776767275008 [540697184] [622613,124076051,622599,622626,622614,483329,344068,344065,622624,344066,344065,344065,344065,622620,483330,483334,622599,622630,622607,622620,483329,483338,622602,483356,483337,622609,344069,159727637,124076084,40926265364,40926265357,40926265351,622721,344067,344065,344065,622605,124076040,622593,622611,124076035,622597,622624,622620,483329,344068,344065,622607,344066,344065,344066,622612,692225,622593,692252,622593,344069,692241,622593,622607,688129,344068,344065,622593,688129,622616,688129,692236,622593,692246,622593,688129,692245,692235,622609,688129,622613,692225,622593,344069,692234,692262,622593,688129,344069,159727648,692225,692233,622606,688129,344068,344065,692225,622593,483329] = 256776834383872 := by decide +kernel
theorem c164 : K 256776834383872 [540697185,270348593,135174297,67587149,33793575,16896788,17302311936] [622622,688129,692236,622593,692246,622593,688129,692245,692235,622609,688129,622613,692225,622593,483329,692249,483331,692249,692262,483329,692233,622606,688129,483349,692232,692240,483331,622599,688129,622612,622607,622609,692225,622593,483329,622610,692225,622593,692265,692229,692311,692248,692247,692268,692247,692234,692246,622602,688129,483329,483356,622603,622608,483331,622602,622613,622610,483329,692233,622593,344065,106041344] = 256781064339456 := by decide +kernel
theorem c165 : K 256781064339456 [34604623874] [622610,106041356,622593,106041346,622631,106041347,622593,622620,106041348,106041346,622593,622606,622609,622630,622607,622620,622633,622601,622607,622609,622613,622660,622885,622612,622620,622622,622605,622661,622611,622605,622624,622620] = 256781065388032 := by decide +kernel
theorem c166 : K 256781065388032 [34604623875,8651155969,4325577985,2162788993] [106041345,106041390,106041390,106041345,106041404,106041358,106041346,106041358,106041345,106041392,106041381,106041385,622597,40908230676,622654,106041347,622593,622612,622605,106041348,622609,106041346,106041346,622608,622604,622616,622606,106041348,40908230675,622615,106041348,622642,106041347,622593,622607,622609,106041348,106041346,622593,622607,106041352,40908230677,622597,106041348,106041402,106041406,106041345,106041385,106041346,106041347,106041391,106041375,106041376,622593,692225,622593,692272,622593,688129,622615,688129,692236,622593,692246,622593,688129,692245,692235,622609,688129,622613,692225,622593,692251,692234,692262,622593,688129,106041345,692256,692229,106041357,45471633432,692256,106041348,692225,106041347,692268,106041348,692234,106041361,622593,688129,622621,106041347,622593,622613,106041348,622604,692225,622593] = 256781095796736 := by decide +kernel
theorem c167 : K 256781095796736 [1081394497,540697249] [622621,688129,692236,622593,692246,622593,688129,692245,692235,622609,688129,622613,692225,622593,622609,692230,622593,692236,622593,692244,692235,622609,688129,692244,622593,688129,622610,692225,622593,692249,692235,692249,692262,692262,692233,622606,688129,692255,692240,692235,622599,688129,622612,622607,622609,692225,622593,622604,622616,622606,692225,622593,622610,692225,622593,692265,692229,692311,692248,692247,692268,692247,692234,692246,622602,688129,692243,692238,692306,692267,692247,692234,692256,692244,622607,688129,622640,622608,622610,622613,622610,622615,692233,622593,106041345] = 256781196460032 := by decide +kernel
theorem c168 : K 256781196460032 [270348625,135174313,67587157,33793579,8448395,4224198] [622628,688129,106041348,692242,622593,688129,40908230674,692230,692240,692235,622599,688129,106041348,622609,692225,622593,692263,106041348,106041347,692225,692251,692229,106041357,45471633432,692256,106041348,692225,106041347,622593,688129,692254,692240,692235,692256,692229,692311,692238,692238,692306,692267,692247,692234,622606,688129,622617,622607,622609,622616,622605,622645,622608,622610,622613,622610,692225,622593,106041345,40908230680,622650,106041347,622593,622601,622609,622610,106041348,622599,106041346,106041346,622604,622617,106041353,40908230676,622609,106041348,692229,622593,40908230688,692225,692229,622602,688129,106041348,692225,622593,622611,692229,622593,106041348,483329,344064] = 256796094627840 := by decide +kernel
theorem c169 : K 256796094627840 [2162789888] [622614,483330,622615,31511941126,622605,483337,622600,483330,483329,483339,622602,483340,483337,483329,483346,483337,622599,344069,31511941124,31511941133,159727620,31511941131,124076069,124076033,124076043,40926265362,40926265345,40926265355,40926265357,40926265351,31511941126,31511941121,10476872404996,10476872404993,10476872405100,31511941162,10476872405003,10476872404999,622638,344067,344065,344065,31511941122,622603,124076040,622593,31511941123,622593,124076034,622609,124076035,622597,31511941125,622593,622607,622609,31511941123,31511941121,31511941123,622622,483329,344068,344065,622606,483353,622603,344066,344065,344066,31511941124,483336,31511941136,31511941122,159727624,622603,31511941131,483335,483329,31511941123,159727620,483330,483329,31511941127,31511941124,31511941121,483331,10476872404993,483335,483329,31511941124,31511941140,10476872405003,31511941143,31511941124,10476872405003,10476872404999,483349,31511941124,483347,622599,344068,344065,31511941122,31511941121,622593,483330,31511941124,31511941121,622593,622607,31511941122,31511941121,31511941121,31511941123,622597,483329,31511941124,622606,483331,622602,344069,31511941124,31511941120,31511941122,31511941120,622593,31511941125,622602,31511941122,622627,31511941124,622599,344067,344066,31511941122,31511941120,31511941123,31511941120,124076035,31511941122,31511941122,124076040,31511941130,31511941122,31511941122,40926265355,40926265351,31511941124,31511941122,622604,483329,344068,344065,31511941124,692229,622593] = 256796111405056 := by decide +kernel
theorem c170 : K 256796111405056 [2162789889,1081394945,540697473,270348737,135174369,67587185,33793593,16896797,8448399,528025,264013,132007,16501,8251,4126,528256,1056514] [622625,688129,692258,622593,688129,692249,692240,692235,622599,688129,622612,622607,622609,692225,622593,344069,692250,692251,692229,692311,692248,692247,622593,688129,344069,692238,692238,159727636,159727640,159727630,692225,692267,692247,692234,622606,688129,344068,344065,622603,177553415,622602,692225,622593,692264,159727626,159727637,159727631,692225,692263,692239,692250,692302,692242,692243,692244,692234,692260,692229,622602,688129,344069,622617,622606,622604,622599,622655,622601,692233,622593,344069,622617,177553429,177553424,622603,622610,692229,622593,344068,344065,692233,622593,483329,31511941122,344065,413697,479233,344065,409601,204800,135168] = 272781962903552 := by decide +kernel
theorem c171 : K 272781962903552 [16904240] [483345,622596,344066,344065,344065,344065,123092995,622593,483330,483334,622599,413697,479233,344069,344065,344066,409602,409602,483336,409610,413697,159727617,622593,413719,413697,413697,483329,344068,344065,483345,344073,344065,344065,123092997,483332,483334,483337,344066,344065,344065,344065,123092995,123092993,483343,413697,479233,344068,344065,409605,413698,483336,409610,413697,479235,344069,344065,344066,409602,409602,483331,409609,413697,479235,344073,344065,344065,409603,409601,475139,622593,622614,413698,413697,413697,344077,622600,622598,622609,344068,344065,622633,344066,344065,344065,344065,622607,622620,413697,344069,413705,413697,413724,413698,413718,413697,622607,344066,344066,344065,409603,409601,622601,622607,413700,622609,413698,413698,159797275,622593,344068,344065,409605,413698,622602,344066,344065,344066,409602,409602,409614,413697,159727617,622593,483329,413697,344065,204807,177344513,413723,159588357,177344513,483329,344068,344065,483342,40890474509,483330,483334,40890474503,177344513,159588353,177344513,413697,479233,344068,344065,409604,483334,159588362,409602,413698,45453807617,483331,40908300289,159588353,177344513,159588353,413728,413703,413697,177344523,344069,177344585,344068,344065,177344566,344067,344065,344065,45453807676,45453807628,177344522,413697,344069,413718,177344538,413700,177344535,413699,413697,177344523,344073,344066,409604,409626,413697,45453807617,45453807630,413709,413728,413698,413731,413697,177344524,344068,344065,409604,409614,413698,45453807617,409612,413697,177344522,344067,344065,344065,409603,409601,483335,413697,344065,622593] = 272784110387200 := by decide +kernel
theorem c172 : K 272784110387200 [1081871424] [204801,622619,413708,622593,413698,344069,622601,622609,622630,622607,622620,344068,344065,159727637,622629,344066,344065,344065,344065,622605,413703,344069,413737,159727617,159727621,159727638,413699,413697,413756,413710,413698,413710,413697,622602,344066,344066,344065,409603,409601,622612,622605,413700,622609,413698,413698,622608,344068,344065,409604,409602,622593,344066,344065,344066,409602,409603,622593] = 272784143941632 := by decide +kernel
theorem c173 : K 272784143941632 [1081871425,540935713,270467857,135233929,67616965,33808483,8452121,4226061,2113031,264129,132065] [622615,622609,31763668994,31763668998,622599,622630,622607,622620,123936769,344068,344065,123936783,123936788,159727626,123936796,123936777,622609,344066,344065,344065,344065,622611,123936771,622597,622621,123936770,622615,622612,123936777,622600,123936770,622593,123936779,622602,123936780,123936777,123936769,123936786,123936777,622599,344069,159727643,31763669052,31763668993,31763669003,10477124132882,10477124132865,10477124132875,10477124132877,10477124132871,622830,344067,344065,344065,622615,31763669000,622593,622606,31763668994,622609,31763668995,622597,622612,622607,622609,622666,123936769,344068,344065,622606,123936793,622603,344066,344065,344066,123936788,159727644,123936771,159727626,622603,413697,344065,483329,413697,344065,692225,622593] = 273228639502336 := by decide +kernel
theorem c174 : K 273228639502336 [66033,33017,16509,8255,129,65,33,17,576,1154,4620] [135172,135172,200711,344095,622610,688129,692236,622593,692246,622593,688129,344068,344065,622593,688129,413697,344069,692251,692229,413709,159727617,177623050,159727617,159727633,692225,413700,692225,413699,622593,688129,344068,344065,692225,622593,622636,688129,692236,622593,692246,622593,688129,344069,622604,692230,622593,692236,622593,692244,692235,622609,688129,344068,344065,692233,159727645,692225,622593,688129,622621,688129,692258,622593,688129,692249,692240,692235,622599,688129,622612,622607,622609,692225,622593,344069,692250,692251,692229,692311,692248,692247,622593,688129,344069,692238,692238,159727636,159727640,159727630,692225,692267,692247,692234,622606,688129,344068,344065,622603,177553415,622602,692225,622593,413697,344065,204807,123867137,622627,688129,106110980,692242,622593,688129,40908300306,692230,692240,692235,622599,688129,106110980,622609,692225,622593,123867137,123867155,692232,692240,123867139,692256,692229,692311,123867137,123867159,692235,692247,123867139,622606,688129,106110977,123867137,123867156,40908300289,123867144,123867137,123867160,622599,106110979,622593,123867138,622593,622609,123867139,622602,106110980,622599,106110978,106110978,622604,123867137,106110980,692229,622593,344065,413697,344065,483329,413697,344065,552961,618497,684033,483329,548865,614401,413697,479233,544769,344065,409601,475137,65536] = 4617948836659200 := by decide +kernel
theorem c175 : K 4617948836659200 [147872,591492,1182986] [131075,552988,483331,548865,344067,344065,344065,123092997,552963,483331,692231,413697,479233,544769,344067,344065,344065,409603,409601,475139,413733,413697,413697,483329,344068,344065,483345,344073,344065,344065,123092997,483332,483334,483337,344066,344065,344065,344065,123092995,123092993,483343,413697,479233,344068,344065,409605,413698,483336,409610,413697,479235,344069,344065,344066,409602,409602,483331,409609,413697,479235,344073,344065,344065,409603,409601,475139,692225,552961,552995,413699,413697,692235,344069,141901849,692270,552961,344067,344065,344065,552978,177553439,552961,692234,413697,344069,552970,413706,692250,552961,413699,413697,692235,344073,344066,409604,409626,413697,177553409,177553422,413709,141901825,141901831,413704,45507493889,413720,413697,692236,552961,344067,344065,344065,409603,409601,483335,548865,413697,479233,344065,409601,131072] = 4618326793781248 := by decide +kernel
theorem c176 : K 4618326793781248 [9463896] [135170,159449089,413729,159449093,177344513,483329,344068,344065,483342,40890335245,483330,483334,40890335239,177344513,159449089,177344513,413697,479233,344068,344065,409604,483334,159449098,409602,413698,45453807617,483331,40908161025,159449089,177344513,159449089,141692954,159449089,413698,413697,413697,344077,159449096,159449094,159449105,141692929,159449089,344066,344065,344065,344065,159449103,141692937,159449089,413697,344069,413705,413697,36344827909,141692946,413699,413697,141692935,159449095,344066,344066,344065,409603,409601,9304346333188,159449098,36327002114,413698,36327002113,36327002124,40908161025,159449089,141692929,159449089,45507285026,413699,413697,45507285003,344069,11649918570521,45507285067,344067,344065,344065,11649918570564,45507285002,413697,344069,45507285002,413706,413724,413697,45507285010,413699,413697,344088,344066,409604,409626,413697,413733,11649935347716,413712,11649918570497,413720,413697,344077,344066,344065,409603,409601,413715,11649918570497,11649918570518,413699,413697,45507285005,344067,344065,344065,409603,409601,159449095] = 4618331088748544 := by decide +kernel
theorem c177 : K 4618331088748544 [9463897,4731949,2365975,295747] [483329,159449117,159449105,124076034,124076038,159449095,159449126,159449103,159449116,483329,344068,344065,483343,483348,40890335242,483356,483337,159449105,344066,344065,344065,344065,159449107,483331,159449093,159449117,483330,159449111,159449108,483337,159449096,483330,483329,483339,159449098,483340,483337,483329,483346,483337,159449095,344069,40890335259,124076092,124076033,124076043,10477123993618,10477123993601,10477123993611,10477123993613,10477123993607,159449326,344067,344065,344065,159449111,124076040,124076033,159449102,124076034,159449105,124076035,159449093,159449108,159449103,159449105,159449162,483329,344068,344065,159449102,483353,159449099,344066,344065,344066,483348,40890335260,483331,40890335242,159449099,413697,479233,344065,409601,692225] = 4618498592473088 := by decide +kernel
theorem c178 : K 4618498592473088 [73937,36969,18485,9243,295808,591618,37863616,151454468,1211635752] [552961,131075,135172,135169,45255557121,123867138,45255557122,552961,413697,692275,552961,45255557121,692225,692249,552961,692235,413706,45255557135,45255557141,692225,552961,45255557121,692243,692238,692257,692240,692235,36093169677,36093169674,36093169666,36093169684,692250,692236,36093169677,692232,36093169671,36093169666,36093169671,692233,36093169672,36093169674,36093169667,36093169675,36093169676,692231,36093169671,36093169664,692225,36093169667,36093169668,552964,45255557121,692225,413697,36093169665,552961,45255557121,344065,409601,483329,548865,413697,479233,344065,409601,483343,548865,413699,479233,544769,344067,344065,344065,409603,409601,475139,483343,344071,344065,344065,344065,413697,479233,344069,344065,344066,409603,413697,479235,344073,344065,344065,409603,409601,475139,692225,552961,552976,344071,552968,344067,344065,344065,552969,692234,413697,344069,552966,413699,413697,344078,344066,409605,413697,413708,45507493889,413710,413697,692235,552961,344067,344065,344065,409603,409601,483338,548865,413697,479233,344065,409601,52494338,483337,40853700612,344066,344065,344065,344065,123092995,413700,479233,344069,344065,344066,409602,409602,483331,409609,413697,10467960553473,40853700609,483347,344068,344065,344071,344065,344065,123092997,45418086404,413697,479233,344068,344065,409605,413698,483331,409609,413697,479235,45418086401,344067,344065,344065,409603,409601,36291280910,344068,344065,344065,344065,36291280903,413706,344072,344066,344065,409603,409601,2381912679186434,9299730432006,413698,9299730432001,413710,413697,36291280907,344067,344065,344065,409603,409601,11649882849301,344071,11649882849288,344067,344065,344065,2982379171938313,11649882849290,413697,344069,11649882849286,413699,413697,344078,344066,409605,413697,413708,2982379171938305,413710,413697,344076,344066,344065,413700,2982379171938305,413710,413697,11649882849290,344067,344065,344065,409603,409601,413729,413697,344069,344084,344065,344090,344065,344065,344084,344065,344065,344065,413711,344069,413705,413697,413708,413698,413710,413697,344077,344066,409605,413707,413698,413719,413697,344066,344066,344065,409603,413705,413721,413698,413708,413697,344068,344065,409605,413698,409618,413697,344072,344065,344066,409602,409602,409612,413697,344076,344065,344065,409603,409601] = 4626952463843328 := by decide +kernel
theorem c179 : K 4626952463843328 [1211635753,605817877,302908939,75727235,37863618] [483329,483370,344068,344065,483341,344080,344065,344065,483338,483337,344077,344065,344065,344065,483345,483362,483343,483344,483334,483337,344069,344161,344065,124076054,344175,344065,344065,124076049,124076033,124076039,124076047,483458,344068,344065,483344,483348,483340,344077,344065,344066,483340,483359,483337,344083,344065,344065,483349,483342,413707,479233,344065,409601,692225,552960] = 4626954309337088 := by decide +kernel
theorem c180 : K 4626954309337088 [605817904] [52494338,552961,552983,11585457356801,692225,344069,141901843,2965886496538641,692233,552961,11585457356801,692225,413697,344069,552970,413711,692253,552961,413699,413697,2965886496538625,344067,344066,409604,11585457356802,409612,177553420,11585457356802,413698,45507493889,11585457356801,11585457356801,692225,552961,11585457356801,31727878146,692289,31727878145,344068,344065,31727878154,31727878166,31727878153,692236,344067,344065,344065,31727878153,177553434,692235,692256,31727878145,31727878155,31727878150,31727878153,692225,692244,344069,692254,8131499327503,692265,692262,692250,692236,344077,344065,8131499327510,8131499327500,692381,31727878145,344068,344065,31727878154,31727878156,177553437,31727878147,31727878181,31727878158,692235,344067,344065,344065,692240,552968] = 4626954376445952 := by decide +kernel
theorem c181 : K 4626954376445952 [605817905,302908953,151454477,75727239,9465905,4732953,2366477] [413697,552983,413699,413697,692235,552970,413711,692253,552961,413699,413697,9239869325374,692248,9239869325328,9239869325322,9239869325319,692232,9239869325321,9239869325317,9239869325323,692232,9239869325319,9239869325312,692225,9239869325315,9239869325316,552967,553000,552978,552999,552995,553053,552971,552977,552978,692225,413697,9239869325313,552961,692252,552961,692235,413706,9239869325315,9239869325314,141971464,9239869325323,692250,552961,413699,413697,9239869325327,552964,9239869325317,9239869325315,177623044,9239869325315,552969,692225,413700,9239869325315,9239869325316,552964,344065,409601,483329,548865,413697,479233,344065,409601] = 4626985447849984 := by decide +kernel
theorem c182 : K 4626985447849984 [1183239,591620,37863744,151454980] [483349,548865,344068,344065,344065,344065,123092995,123092993,552961,483331,413703,479233,544769,344067,344065,344065,409603,409601,475139,552978,483331,548865,344067,344065,344065,123092997,552963,483331,45418086407,413697,479233,544769,344067,344065,344065,409603,409601,475139,413726,413697,413697,483329,344068,344065,483345,344073,344065,344065,123092997,483332,483334,483337,344066,344065,344065,344065,123092995,123092993,483343,413697,479233,344068,344065,409605,413698,483336,409610,413697,479235,344069,344065,344066,409602,409602,483331,409609,413697,479235,344073,344065,344065,409603,409601,475139,552961,483329,413697,344065,692225,52494343,413723,413703,413697,692225,483329,344068,344065,483342,483344,483334,483337,692225,344067,344065,344065,123092996,483334,123093000,177553420,692225,413697,479233,344068,344065,409604,483334,483340,409605,413698,177553409,483331,409609,413697,479235,692225,344067,344065,344065,409603,409601,36291280925,413699,413697,692235,344069,9299730432025,692270,36291280897,344067,344065,344065,36291280914,177553439,36291280897,692234,413697,344069,36291280906,413706,692250,36291280897,413699,413697,692235,344073,344066,409604,409626,413697,177553409,177553422,413709,9299730432001,9299730432007,413704,2982379171938305,413720,413697,692236,36291280897,344067,344065,344065,409603,409601,483335,413697,344065,552961,483329,413697,344065,135168] = 4627089869242368 := by decide +kernel
theorem c183 : K 4627089869242368 [151454981] [483342,40854683652,344066,344065,344065,344065,123092995,413700,479233,344069,344065,344066,409602,409602,483331,409609,413697,10467961536513,40854683649,40854683649,483344,344068,344065,344079,344065,344065,176357377,413697,479233,344068,344065,409605,413698,479235,483337,409603,413697,344066,344065,344066,409602,409602,176357378,176357378,176357378,158531601,344066,344065,344065,344065,158531591,413705,344072,344066,344065,409603,10403858022402,40622030853,413698,413698,413719,413697,158531586,344066,344065,344066,409602,409602,158531590,158531585,158531585,413719,413697,344069,344084,344065,344090,344065,344065,344084,344065,344065,344065,413711,344069,413705,413697,413708,413698,413710,413697,344077,344066,409605,413707,413698,413719,413697,344066,344066,344065,409603,413705,413721,413698,413708,413697,344068,344065,409605,413698,409618,413697,344072,344065,344066,409602,409602,409612,413697,344076,344065,344065,409603,409601,344085,344073,344065,11585494122500,11585494122503,45255688201,45255688193,413697,344069,413705,413707,413698,413719,413697,344067,344066,45255688194,413698,413698,344075,344066,413700,11585494122498,413707,413698,45255688202,344066,344065,344066,409602,409602,45255688201,45255688193,45255688193,483329,483368,344068,344065,483341,483337,344078,344065,344065,483338,344078,344065,344065,344065,483344,483360,483340,483334,483337,483340,344074,344203,344065,124076042,344137,344065,344065,124076047,124076033,124076053,483454,344068,344065,483339,483340,483348,483340,344071,344065,344066,483348,483337,483365,483342,344077,344065,344065,483341,413707,479233,344065,409601] = 4627090137677824 := by decide +kernel
theorem c184 : K 4627090137677824 [75727491,151454984,1211639880] [40854683655,40854683649,177344513,413721,413697,344069,344084,344065,344090,344065,344065,344084,344065,344065,344065,413711,344069,413705,413697,413708,413698,413710,413697,344077,344066,409605,413707,413698,413719,413697,344066,344066,344065,409603,413705,413721,413698,413708,413697,344068,344065,409605,413698,409618,413697,344072,344065,344066,409602,409602,409612,413697,344076,344065,344065,409603,409601,177344513,413713,344071,344079,344065,177344550,344067,344065,344065,177344513,413697,344069,413716,177344519,413700,177344536,413699,413697,344067,344066,413700,413710,413698,177344521,344068,344065,409604,409620,413698,45453807617,409612,413697,177344513,344067,344065,344065,483329,177344578,483329,344068,344065,483338,483350,483337,177344524,344067,344065,344065,483337,45453807642,177344523,177344544,483329,483339,483334,483337,177344513,177344532,344069,177344542,124076047,177344553,177344550,177344538,177344524,344077,344065,124076054,124076044,177344669,483329,344068,344065,483338,483340,45453807645,483331,483365,483342,177344523,344067,344065,344065,177344528,413704,479233,344065,409601,40854683649,141692929,45255688194] = 4627090976538624 := by decide +kernel
theorem c185 : K 4627090976538624 [4846559524] [10477088342025,141692929,10477088342017,344066,344065,344065,344065,10477088342024,10477088342026,141692934,141692934,344069,344065,344065,141692934,2682143778078733,2682143778078721,2682143778078736,2682143778078730,141692934,141692946,40353595396,10477088342017,141692929,10477088342017,141692945,141692937,344078,141692959,344067,344065,344065,141692956,344066,344065,344065,344065,141692952,141693028,344068,344065,141692936,141692978,141692946,344073,344065,344065,141692933,141692947,141693003,141692962,344078,141692951,141692952,344067,344066,344169,344066,344065,36327002135,36327002132,141692985,344067,344065,344065,141692939,141692945,141692946] = 4627090984927232 := by decide +kernel
theorem c186 : K 4627090984927232 [4846559525,2423279763] [344107,344096,344065,344108,344065,344065,344089,344065,344065,344065,344192,344203,344065,344149,344065,344065,344287,344174,344066,344137,344066,344065,344208,344065,344139,344065,344066,344185,344065,344065,141692954] = 4627091010093056 := by decide +kernel
theorem c187 : K 4627091010093056 [605819941,302909971] [413697,141692944,413700,413697,413697,413713,413697,36344827909,141692949,413699,413697,141693089,141692936,141692947,141692977,141692940,141692941,141692967,141692946,141692967,141692963,141693021,141692939,141692945,141692946,413697,413710,413697,36344827909,141692946,413699,413697,141692935,413710,141692937,413700,36344827919,141692932,413708,413697,413722,413698,413726,413697,413710,413723,413712,413744,413722,413697,413733,413728,413698,413731,413697,413742,413731,413722,141692948,141692953,141692935,413706,413727,413697,36344827914,36344827915,141692946,413699,413697,141692948,141692940,413700,141692942,141692947,413700,141692946,344065,409601] = 4627091211419648 := by decide +kernel
theorem c188 : K 4627091211419648 [605819944,1211639890] [40854683650,45507284993,45507285015,40854683649,45507284993,344069,11649918570515,40854683658,45507285007,40854683649,45507284993,413697,344069,45507285002,413711,10467961536513,10467961536529,413699,413697,45507285014,413699,413697,11585494122497,40854683649,344066,344066,344065,409603,413710,11649918570497,40854683649,11649918570497,40854683649,45507284993,40854683649,10477088342019,45507284993,10477088342095,344068,344065,2682143778078754,2682143778078730,10477088342066,344066,344065,344065,344065,10477088342073,10477088342034,10477088342026,10477088342051,344069,2682143778078804,2682143778078730,344231,344065,2682143778078759,2682143778078730,2682143778078726,344218,344065,344065,2682143778078728,2682143778078721,10477088342152,344068,344065,10477088342026,10477088342029,10477088342023,10477088342084,344066,344065,344066,2682143778078783,2682143778078728,10477088342031,45507284993,413696] = 4627091312082944 := by decide +kernel
theorem c189 : K 4627091312082944 [38772476512] [45507285010,413699,413697,45507285003,45507285002,413711,413727,413697,45507285014,413699,413697,45507285300,45507285456] = 4627091313131520 := by decide +kernel
theorem c190 : K 4627091313131520 [38772476513,19386238257,9693119129,4846559565,2423279783,302909973,151454987,1211639904] [413697,45507285007,413706,413724,413697,45507285010,413699,413697,45507285038,413700,45507285021,413736,413722,413697,413733,413728,413698,413731,413697,413742,413731,413722,413749,413735,413697,413715,413745,413698,413712,413697,413754,413715,413722,45507285012,45507285029,413721,413758,413697,11649936396314,45507285005,413699,413697,45507285072,413700,45507285021,344065,409601,40854683649,40854683650,413721,40854683649,10490240696321,344069,40854683679,344082,344065,10467961536527,2685511031455753,40854683649,10490240696321,413697,344069,413723,10467961536513,10467961536529,413699,413697,413721,413716,413698,2685515326423042,413699,413697,2685511031455746,40854683649,344066,344066,344065,409603,413710,10490240696332,40854683649,10490240696321,40854683649,344068,344065,409604,10490240696321,40854683649,10490240696321,40854683649,40854683649] = 4627091781844992 := by decide +kernel
theorem c191 : K 4627091781844992 [2423279810] [10477088342018,10477088342094,344068,344065,2682143778078754,2682143778078730,10477088342066,344066,344065,344065,344065,10477088342073,10477088342034,10477088342026,10477088342051,344069,2682143778078804,2682143778078730,344231,344065,2682143778078759,2682143778078730,2682143778078726,344218,344065,344065,2682143778078728,2682143778078721,10477088342152,344068,344065,10477088342026,10477088342029,10477088342023,10477088342084,344066,344065,344066,2682143778078783,2682143778078728,10477088342031,10477088342017] = 4627091798622208 := by decide +kernel
theorem c192 : K 4627091798622208 [2423279811,1211639906,77544954048] [344139,2948225574305853,344099,344065,11516452732951,11516452732929,11516452732929,11516452732929,344329,2948225574305997,344068,344065,11516452732973,11516452732958,11516452732929,11516452732929,344067,344065,344065,2948225574305918,2948225574305821,344069,2948225574305833,2948225574305849,2948225574305834,2948225574305807,2948225574305793,11516452732929,344066,344066,344065,11516452732958,11516452732929,11516452732929,11516452732930,11516452732929,11516452732929,413696,413714,413712,413697,413698,413697,413736,413711,413719,413716,413698,413716,413697] = 4627091849478144 := by decide +kernel
theorem c193 : K 4627091849478144 [77544954049,77544954050] [415155] = 4627091850526720 := by decide +kernel
theorem c194 : K 4627091850526720 [155089908102] [413737,413722,413697,413733,413728,413698,413731,413697,413742,413731,413722,413753,413706,413714,413720,413698,413730,413697,413724,413730,413707,413759,413713,413713,413744,413698,413723,413697,413741,413725,413710] = 4627091850788864 := by decide +kernel
theorem c195 : K 4627091850788864 [155089908103,19386238513,9693119257,4846559629,2423279815,302909977,151454989,75727495,18931874,605820000,2423280004] [413755,413727,413697,413754,413711,413698,413716,413697,413741,413754,413717,413787,413758,413697,413749,413723,413698,413714,413697,413779,413746,413728,413790,413716,413723,413715,413698,413714,413697,413748,413745,413707,344070,409601,483328,40854683649,483329,764074236943925251,10472524939264] = 4627095053402112 := by decide +kernel
theorem c196 : K 4627095053402112 [38772480080] [10472524939295,10472524939267,10472524939266,10472524939309,10472524939295,10472524939265,10472524939304,10472524939266,10472524939267,2948238744355404,2948238744354838,2948238744354826,2948238744354843,2948238744354817,2948238744354824,2948238744354822,2948238744354821,2948238744354819,2948238744354885,2947143510982771,2947143510982666,2947143510982682,2947143510982683,2947143510982658,2947143510982664,2947143510982661,2947143510982659,2947143510982664,2947143510982700] = 4627095054450688 := by decide +kernel
theorem c197 : K 4627095054450688 [38772480081,19386240041,9693120021,4846560011,1211640003,605820002] [10472524939265,2948238744354818,10472524939265,10472524939284,10472524939335,10472524939270,10472524939322,10472524939265,2947143510982674,2948238744354820,10472524939292,10472524939291,10472524939266,10472524939282,10472524939266,10472524939274,10472524939276,2948238744354818,2948238744354827,2948238744354821,2948238744354822,2948238744354824,10472524939287,2948238744354822,2948238744354822,10472524939265,2948238744354818,2948238744354831,10472524939270,2948238744354821,10472524939265,2948238744354818,10472524939265,2948238744354828,10472524939272,2948238744354827,10472524939265,483329,344064] = 4627095170842624 := by decide +kernel
theorem c198 : K 4627095170842624 [38772480192] [483349,483408,483339,483329,483339,483340,483343,483337,483329,483346,483337,483353,483330,483346,483342,344069,2682079353569284,2682079353569293,2682079353569296,124076069,124076033,124076043,2682079353569349,2682079353569281,2682079353569388,2682079353569337,2682079353569287,344113,344065,2682079353569283,2682079353569292,124076059,2682079353569287,124076034,124076038,124076044,2682079353569287,2682079353569281,2682079353569286,2682079353569342,2682079353569313,2682079353569290,2682079353569333,2682079353569287,2682079353569281,344094,344065,344065,2682079353569282,124076059,124076033,2682079353569284,2682079353569281,124076034,124076057,124076039,2682079353569286,2682079353569281,2682079353569329,2682079353569281,2682079353569283,2682079353569314,2682079353569281,2682079353569283,483357,344068,344065,483344,483354,483353,483342,344072,344065,344066,2682079353569284,483336,2682079353569296,483331,483340,2682079353569281,344077,344065,344065,2682079353569285,483331,2682079353569287,2682079353569281] = 4627095171891200 := by decide +kernel
theorem c199 : K 4627095171891200 [38772480193,19386240097,9693120049,4846560025,2423280013,1211640007,151455001,75727501,37863751,4732969,2366485] [2682079353569291,483335,483329,2682079353569283,483335,483329,2682079353569287,483338,2682079353569281,483335,483329,2682079353569284,2682079353569300,2682079353569291,2682079353569303,2682079353569299,2682079353569287,483349,2682079353569284,483347,344075,2682079353569283,2682079353569284,483330,2682079353569282,2682079353569285,2682079353569281,2682079353569286,483330,2682079353569284,2682079353569284,2682079353569295,2682079353569285,2682079353569290,2682079353569303,2682079353569285,2682079353569287,2682079353569281,483339,2682079353569284,483340,483342,344069,344065,2682079353569282,2682079353569282,2682079353569281,483330,2682079353569284,2682079353569282,2682079353569281,2682079353569302,2682079353569282,2682079353569281,2682079353569283,2682079353569287,2682079353569282,2682079353569281,2682079353569283,483332,2682079353569284,483350,483340,344072,2682079353569284,2682079353569280,2682079353569282,2682079353569280,2682079353569283,2682079353569280,2682079353569285,124076044,2682079353569283,2682079353569317,2682079353569320,344077,344066,2682079353569282,2682079353569280,2682079353569283,2682079353569280,124076035,2682079353569282,2682079353569282,124076040,2682079353569290,2682079353569282,2680984136908803,2682079353569293,2682079353569287,2682079353569284,2682079353569282,344079,344065,2682079353569283,2682079353569280,124076034,2682079353569283,2682079353569282,124076035,2682079353569287,2682079353569281,2682079353569284,2682079353569282,2682079353569289,483329,344068,344065,2682079353569284,413701,479233,344065,409601] = 4627122886803456 := by decide +kernel
theorem c200 : K 4627122886803456 [75727552] [483343,40854683652,344066,344065,344065,344065,123092995,123092993,483330,483334,40854683655,413697,479233,344069,344065,344066,409602,409602,483336,409610,413697,10467961536513,40854683649,413719,413697,413697,483329,344068,344065,483345,344073,344065,344065,123092997,483332,483334,483337,344066,344065,344065,344065,123092995,123092993,483343,413697,479233,344068,344065,409605,413698,483336,409610,413697,479235,344069,344065,344066,409602,409602,483331,409609,413697,479235,344073,344065,344065,409603,409601,475139,413720,413697,483329,344068,344065,483342,483334,483337,344067,344065,344065,123092997,483334,344071,344065,344065,344065,123092995,483342,413697,479233,344068,344065,409605,413698,479235,483340,409606,413697,479235,344066,344065,344066,409602,409602,475139,483337,409609,413697,479235,344067,344065,344065,409603,409601,413721,413697,413697,344077,344110,344065,344107,344065,344065,344102,344065,344065,344065,413757,344069,413705,413697,413724,413698,413718,413697,344081,344066,409605,413697,413722,413698,413726,413697,344072,344066,344065,409603,409601,413733,413728,413698,413731,413697,344079,344065,409605,413698,409612,413697,344070,344065,344066,409602,409602,409614,413697,344076,344065,344065,409603,409601,483333,413697,344065] = 4627123423674368 := by decide +kernel
theorem c201 : K 4627123423674368 [75727553] [40854683655,413715,413697,483331,344068,344065,483343,344073,344065,344065,123092996,483332,483334,483337,123092995,483331,483343,344066,344065,344065,344065,413697,479233,344068,344065,409604,483339,409609,413698,483331,409609,413697,479235,344072,344065,344066,409603,413697,479235,344071,344065,344065,409603,409601,475139,413723,40854683653,413698,413697,483329,344068,344065,483342,10467961536525,483330,483334,10467961536519,483335,483343,40854683649,344066,344065,344065,344065,123092995,413707,479233,344068,344065,409604,483334,40854683658,409602,413698,479235,483337,10472524939265,40854683649,344066,344065,344066,409602,409602,483331,409607,413697,10467961536513,40854683649,413728,413703,413697,413708,413697,413697,344069,344169,344065,344151,344065,344065,344161,344065,344065,344065,413727,344069,413718,413724,413697,413717,413720,413698,413711,413697,344088,344066,409604,409626,413697,413733,413728,413698,413731,413697,344077,344066,344065,409603,409601,413715,413745,413698,413712,413697,344080,344065,409604,409614,413698,409614,413697,344075,344065,344066,409602,409602,409609,413697,344077,344065,344065,409603,409601,483335,413697,344065] = 4627123960545280 := by decide +kernel
theorem c202 : K 4627123960545280 [37863777,1211640896] [40854683656,413722,40854683653,413698,413697,483329,344068,344065,483342,10467961536525,483330,483334,10467961536519,483335,483343,40854683649,344066,344065,344065,344065,123092995,413707,479233,344068,344065,409604,483334,40854683658,409602,413698,479235,483337,10472524939265,40854683649,344066,344065,344066,409602,409602,483331,409607,413697,10467961536513,40854683649,40854683649,413725,413712,413697,413698,413697,344069,344161,344065,344199,344065,344065,344108,344065,344065,344065,413725,344069,413733,413722,413697,413733,413728,413698,413731,413697,344078,344066,409604,409610,413714,413720,413698,413730,413697,344066,344066,344065,409603,413713,413744,413698,413723,413697,344068,344065,409604,409615,413698,409620,413697,344070,344065,344066,409602,409602,409618,413697,344073,344065,344065,409603,409601,483329,413697,344065,40854683649,40854683675,413708,40854683649,413698,344069,40854683657,40854683665,40854683686,40854683663,40854683676,344068,344065,10467961536533,40854683685,344066,344065,344065,344065,40854683661,413703,344069,413737,10467961536513,10467961536517,10467961536534,413699,413697,413756,413710,413698,413710,413697,40854683658,344066,344066,344065,409603,409601,40854683668,40854683661,413700,40854683665,413698,413698,40854683664,344068,344065,409604,409602,40854683649,344066,344065,344066,409602,409603,40854683649] = 4627125067841536 := by decide +kernel
theorem c203 : K 4627125067841536 [38772508704] [2682143778078766,2682143778078730,10477088342154,344068,344065,2682143778078759,2682143778078733,2682143778078727,10477088342084,344066,344065,344065,344065,10477088342043,10477088342024] = 4627125068890112 := by decide +kernel
theorem c204 : K 4627125068890112 [38772508705,19386254353,9693127177,4846563589,2423281795,605820449,302910225,151455113,75727557,37863779,9465945,4732973,2366487,295811,147906,18932096,37864194] [10477088342118,10477088342028,10477088342017,10477088342027,10477088342029,10477088342023,10477088342094,344069,2682143778078844,2682143778078721,2682143778078731,2682143778078733,2682143778078727,344305,344065,2682143778078787,2682143778078721,2682143778078731,2682143778078733,2682143778078727,2682143778078721,344303,344065,344065,2682143778078760,2682143778078721,2682143778078770,2682143778078728,10477088342243,344068,344065,10477088342082,344066,344065,344066,2682143778078784,2682143778078733,2682143778078727,10477088342027,413697,344065,483329,413697,344065,692225,552960,135168,135168] = 4627572784627712 := by decide +kernel
theorem c205 : K 4627572784627712 [605827120] [552986,11585458339841,692225,344069,141901843,2965886497521681,692233,552961,11585458339841,692225,413697,344069,552970,413711,692253,552961,413699,413697,2965886497521665,344067,344066,409604,11585458339842,409612,177553420,11585458339842,413698,45507493889,11585458339841,11585458339841,692225,552961,11585458339841,11585458339841,692225,552961,11585458339841,552997,344087,157483024,141901857,157483009,157483034,552961,157483009,344066,344065,344065,344065,141901865,40353595470,9317482954809,553059,344068,344065,552987,157483012,157483009,157483026,157483011,552961,157483009,344067,344065,344065,552999,40353595402,552989,344082,552986,157483009,157483046,157483014,552961,157483009,157483009,344066,344066,344065,157483028,141901829,141901839,157483032,141901828,157483009,552961,157483009,692225,759271478885679106,552961] = 4627572851736576 := by decide +kernel
theorem c206 : K 4627572851736576 [605827121,302913561,151456781,75728391,37864196] [413697,552988,413699,692225,692252,552961,413709,692240,552961,413699,692251,692251,692236,692263,692243,692245,692260,692285,692240,552968,552995,552995,44716720130,44716720139,552962,552978,44716720174,552971,692238,413697,692254,552961,692235,413706,141971477,11654030098434,692259,552961,413699,413697,552981,44716720130,44716720139,177623041,44716720137,552969,692225,413700,692244,552964,44716720129,692225,552961,44716720129,344065,409601,123867136] = 4627574932111360 := by decide +kernel
theorem c207 : K 4627574932111360 [302913576,605827154] [11585458339842,123867137,11585458339843,2965891060924448,2965891060924532,2965891060924427,2965891060924426,2965891060924431,2965891060924417,2965891060924418,2965891060924425,2965891060924432,2965891060924417,123867137,123867152,123867142,123867145,123867269,123867146,123867148,123867167,123867145,123867173,123867150,123867163,156434471,156434464,8148929937413,123867137,156434438,123867139,156434439,156434433,156434434,156434436,123867139,156434438,156434433,156434434,156434437,123867139,156434434,156434434,123867162,123867256,123867158,123867150,123867173,123867143,123867165,2965891060924427,123867137,2965891060924418,123867153,123867145,123867137,123867154,123867145,123867161,123867138,194372940249271762958,123867139,194372940249271762951,2965891060924418,194372940249271762953,2965891060924418,123867138,156434439,194372940249271762954,123867139,194372940249271762946,2965891060924418,2965891060924436,2965891060924438,2965891060924425,2965826635431947,2965891060924417,2965891060924417,2965891060924418,2965891060924422,8148929937418,2965826635431946,2965891060924417,2965891060924417,2965891060924418,2965891060924417,2965891060924417,123867137,2965891060924422,123867139,194372940249271762947,2965891060924417,2965891060924418,2965891060924417,692225,2965891060924418,2965891060924419,123867137,344064] = 4627575133437952 := by decide +kernel
theorem c208 : K 4627575133437952 [38772937920] [692273,692240,123867137,123867156,123867138,123867154,123867150,692225,692250,344069,44447236128,692225,692264,31763599375,692232,44447236110,692225,31763599363,11653760614463,692242,763194498239102994,763194498239102986,11653760614411,11653760614404,11653760614421,692234,692239,692242,692235,344074,344065,31763599386,31763599379,11645355167782,763194498239102991,692357,123867137,344068,344065,123867152,11653760614404,123867145,44447236116,177553415,123867139,123867166,123867148,692230,344067,344065,344065,692235] = 4627575134486528 := by decide +kernel
theorem c209 : K 4627575134486528 [38772937921,19386468961,9693234481,4846617241,2423308621,1211654311,151456789,75728395,18932099,4733025,2366513,151456896] [123867162,44447236102,692225,44447236115,123867139,123867138,692225,44447236112,44447236110,44447236106,44447236107,44447236100,692231,44447236108,44447236106,692225,692242,123867137,44447236113,692225,123867139,692233,44447236108,692231,123867139,344072,44447236118,44447236117,11653760614418,44447236107,44447236106,44447236100,123867181,44447236110,123867147,123867138,123867150,123867148,692225,344069,44447236111,11653760614422,44447236108,177553409,44447236111,44447236104,177553409,44447236148,31763599363,31763599365,31763599361,11653760614404,31763599372,44447236100,11653760614405,31763599363,44447236112,44447236100,11645355167747,11645355167754,11645355167751,44447236108,44447236101,44447236103,11645355167745,11653760614405,11645355167748,44447236112,11653760614445,44447236122,2086161213489157,2086161213489160,40169046024,11653760614404,11653760614416,692229,344068,344065,31763599373,692245,692239,692234,692230,123867141,344068,344065,44447236109,692226,123867139,552967,413697,11585458339846,413697,36093169665,2965886497521666,36093169666,413697,344065,409601] = 4627604191576064 := by decide +kernel
theorem c210 : K 4627604191576064 [1211655176] [552980,413700,413697,413697,344077,553003,344067,344065,344065,552979,344072,344065,344065,344065,552993,413706,344069,413705,413697,141971461,552978,413699,413697,552967,344073,344066,409605,413697,413722,413698,413726,413697,344072,344066,344065,409603,409601,36345102340,141901844,413698,141901825,141901836,413705,413697,552972,344067,344065,344065,409603,409601,552991,413699,413697,413708,413697,413697,344069,141901849,553035,344067,344065,344065,552978,552999,344075,344065,344065,344065,552974,413704,344069,552970,413706,413724,413697,141971458,552971,413699,413697,552972,344073,344066,409604,409626,413697,413733,141901825,141901831,413704,413698,413731,413697,344077,344066,344065,409603,409601,36345102338,141901830,413698,141901825,413712,413697,552973,344067,344065,344065,409603,409601,413730,2965891060924420,11585458339849,11585458339841,344069,2965886497521721,344103,344065,2965886497521702,2965886497521698,2965886497521673,11585458339841,11585458339841,413697,344069,413733,413722,413697,413733,2965890792488978,413698,413698,413731,413697,2965886497521665,344067,344066,409604,11585458339842,409607,11585458339856,413698,413698,11585458339861,11585458339841,344066,344066,344065,409603,413713,2965886497521666,2965886497521685,413698,413698,759268125054140430,2965886497521666,11585458339842,344066,344065,344066,409602,409602,11585458339846,11585458339841,11585458339841,552961] = 4627604225130496 := by decide +kernel
theorem c211 : K 4627604225130496 [38772965664] [552975,553007,552978,552999,344078,141901876,553053,344067,344065,344065,552972,552973,552970,552977,552978,344066,344065,344065,344065,552975,552991] = 4627604226179072 := by decide +kernel
theorem c212 : K 4627604226179072 [38772965665,19386482833,9693241417,4846620709,2423310355,605827589,302913795,75728449] [141901854,553337,344068,344065,552967,552981,552996,552967,553075,552971,552983,344071,344065,344065,552973,553009,552972,553113,552976,552989,344075,552977,553029,552973,552977,552979,344067,344066,141901899,141901836,344182,344066,344065,141901863,141901842,141901852,553028,344067,344065,344065,552984,552971,413697,344065,692225] = 4627604996882432 := by decide +kernel
theorem c213 : K 4627604996882432 [1211655200,38772966432] [413726,2965891060924420,11585458339849,11585458339841,344069,2965886497521721,344103,344065,2965886497521702,2965886497521698,2965886497521673,11585458339841,11585458339841,413697,344069,413733,413722,413697,413733,2965890792488978,413698,413698,413731,413697,2965886497521665,344067,344066,409604,11585458339842,409607,11585458339856,413698,413698,11585458339861,11585458339841,344066,344066,344065,409603,413713,2965886497521666,2965886497521685,413698,413698,759268125054140430,2965886497521666,11585458339842,344066,344065,344066,409602,409602,11585458339846,11585458339841,11585458339841,692225,11585458339842,11585458339843,692268,692251,692236,692263,344069,692234,692252,692245,692260,344068,344065,692244,692235,692300,344067,344065,344065,177553448,692232] = 4627605031485440 := by decide +kernel
theorem c214 : K 4627605031485440 [38772966433,19386483217,9693241609,4846620805,2423310403,605827601,302913801,151456901,75728451,18932113] [692273,692240,692238,692238,692255,692301,692250,344069,692258,692264,692249,692240,692235,692306,692303,692239,692242,692235,344074,344065,692535,344069,692236,692248,692264,692297,692247,692244,344070,344066,177553431,692373,344068,344065,177553475,177553418,692280,344067,344065,344065,692235,413702,344065,552961] = 4627608218107904 := by decide +kernel
theorem c215 : K 4627608218107904 [605827648] [11585458339841,692263,552961,11585458339841,692243,692245,552967,11585458339841,692225,344069,692258,692247,552961,11585458339841,692225,692244,692238,692257,141901825,692235,2965886497521701,2965886497521685,692225,692236,692248,692264,692297,692247,692244,552964,11585458339841,692225,344069,692251,552961,692244,344067,344066,11585458339864,11585458339865,692225,552961,11585458339841] = 4627608285216768 := by decide +kernel
theorem c216 : K 4627608285216768 [605827649,302913825,151456913,75728457,37864229,18932115,4733029,2366515,591629,295815,36977,18489,9245] [692269,552961,552975,2965891060924417,2965891060924417,692225,692249,552961,692235,764074228086538278,2965891060924438,692225,552961,692239,2965891060924423,692225,552961,2965891060924417,692243,692238,692257,692240,692235,692306,692236,692248,692264,692297,692247,692244,552964,553041,552971,552983,552979,552989,552981,552977,552979,553073,552984,552971,692225,2965891060924417,692245,552961,692238,692296,552961,692242,692243,552961,692234,552990,692225,692239,692250,552961,2965891060924534,2965891060924430,2965891060924456,2965891060924435,2965891060924435,2965891060924434,2965891060924438,2965891060924417,2965891060924418,2965891060924434,2965891060924439,2965891060924417,2965891060924418,2965891060924417,2965891060924417,2965891060924479,2965891060924458,2965891060924419,2965891060924422,2965891060924437,2965891060924418,692225,552961,2965891060924417,344065,413697,344065,483329,548865,413697,479233,344065,409601] = 4635541022703616 := by decide +kernel
theorem c217 : K 4635541022703616 [4623,289,145,73,37,19,10,1408,2818,5638] [135176,552990,413700,413697,413697,483339,548865,344067,344065,344065,123092997,483332,483329,552966,483331,344069,344065,344065,344065,123092995,123092993,483330,483329,552961,483331,413703,479233,544769,344067,344065,344065,409603,409601,475139,552995,413699,413697,177344525,483329,548865,344067,344065,344065,123092996,483332,483329,552966,483331,123092998,483331,123092993,45453807622,552961,483331,177344519,413697,479233,544769,344067,344065,344065,409603,409601,475139,124076074,413700,413714,413697,413709,413697,413697,483337,344068,344065,483339,483329,483339,483345,483329,483339,483340,123093001,123092993,483331,483337,483329,483346,483337,344073,344065,344065,123092996,483332,483334,483340,123092995,483331,483330,483346,483342,344066,344065,344065,344065,123092995,123092993,483330,483353,483335,413697,479233,344068,344065,409604,483340,409603,413698,483339,409609,413697,479235,344067,344065,344066,409602,409602,483336,409610,413697,479235,344070,344065,344065,409603,409601,475139,552961,483329,413697,344065,692225,135171,135173,413733,692247,413699,413697,692225,483329,344068,344065,483342,692232,692240,483331,123093005,483338,483330,483346,483342,692225,344067,344065,344065,123092996,483338,123093000,177553421,692225,413697,479233,344068,344065,409604,483340,483342,409603,413698,177553409,483331,409606,413697,479235,692225,344067,344065,344065,409603,409601,692289,141692929,413699,413697,692239,344069,692238,692238,692257,36327002113,692235,692306,141692929,344067,344065,344065,141692939,141692951,177553426,177553426,141692929,692231,413697,344069,692240,141692929,692238,413700,36344827927,692263,141692929,413699,413697,692234,344070,344066,409604,409640,413697,177553409,177553428,413709,36327002113,413708,11649918570497,413717,413697,692231,141692929,344067,344065,344065,409603,409601,483333,413697,344065,552961,483329,413697,344065,622593,688129,552961,618497,483329,548865,413697,479233,344065,409601,204800,65536,65536] = 13572371533266944 := by decide +kernel
theorem c218 : K 13572371533266944 [360896] [483351,548865,614401,344066,344065,344065,344065,123092995,622593,483330,483329,552966,618497,413697,479233,544769,610305,552977,413700,413697,413697,483339,548865,344067,344065,344065,123092997,483332,483329,552966,483331,344069,344065,344065,344065,123092995,123092993,483330,483329,552961,483331,413703,479233,544769,344067,344065,344065,409603,409601,475139,622594,552961,483329,413697,344065,204807,552987,413699,413697,45417103373,483329,548865,344067,344065,344065,123092996,483332,483329,552966,483331,123092998,483331,123092993,11636191657990,552961,483331,45417103367,413697,479233,544769,344067,344065,344065,409603,409601,475139,159588384,124076034,413700,159588368,413698,413697,413697,483337,344068,344065,483339,483329,483339,40890474510,483330,483329,483339,40890474506,123092998,123092993,483331,10476872474625,483335,483329,483346,483337,159588359,344066,344065,344065,344065,123092995,123092993,483330,159588369,483331,159588357,413697,479233,344068,344065,409604,159588362,409602,413698,483339,40908300289,159588353,344066,344065,344066,409602,409602,483336,409610,413697,40890474497,159588353,552961,483329,413697,344065,622593,552961,483329,413697,344065,622633,124076034,622593,552966,618497,413698,413697,413697,40405254149,552965,622593,483329,548865,614401,344066,344065,344065,344065,123092995,622593,483330,483329,552964,618497,413697,479233,544769,610305] = 13572508972220416 := by decide +kernel
theorem c219 : K 13572508972220416 [360897,180449,90225,45113,22557,11279,705,353,177,89,45,23,3] [51511311,552987,413699,413697,45418086413,483329,548865,344067,344065,344065,123092996,483332,483329,552966,483331,123092998,483331,123092993,11636192641030,552961,483331,45418086407,413697,479233,544769,344067,344065,344065,409603,409601,475139,40853700640,124076034,413700,40853700624,413698,413697,413697,483337,344068,344065,483339,483329,483339,10467960553486,483330,483329,483339,10467960553482,123092998,123092993,483331,2682079352586241,483335,483329,483346,483337,40853700615,344066,344065,344065,344065,123092995,123092993,483330,40853700625,483331,40853700613,413697,479233,344068,344065,409604,40853700618,409602,413698,483339,10472523956225,40853700609,344066,344065,344066,409602,409602,483336,409610,413697,10467960553473,40853700609,552961,483329,413697,344065,177274881,204807,11654445268994,177274938,141762561,11585457356801,177274881,344069,177274894,177274894,177274913,36327071745,177274891,2965886496538661,2965886496538645,177274881,141762561,11585457356801,177274881,413697,344069,177274896,141762561,177274894,413700,36344897559,177274919,141762561,413699,413697,2965886496538625,344067,344066,409604,11585457356807,11585457356818,409603,413697,45453737985,45453738004,2965891059941378,11585457356802,413698,2982379171938305,11585457356801,11585457356801,177274881,141762561,11585457356801,483329,413697,344065,552961,483329,413697,344065,124076090,177274888,552961,413699,413697,552967,45471563792,177274887,483329,548865,344067,344065,344065,123092996,483331,483333,483329,552966,483331,123092996,483331,123092993,45453737990,552961,483331,177274884,413697,479233,544769,344067,344065,344065,409603,409601,475139,622594,552961,483329,413697,344065,692225,622593,552961,483329,413697,344065,135169,200705,65544,65537,131080,692262,622593,763791671150788622,692239,622593,688129,552961,618497,684033,483329,548865,614401,679937,413697,479233,544769,610305] = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (cv w c12 (cv w c13 (cv w c14 (cv w c15 (cv w c16 (cv w c17 (cv w c18 (cv w c19 (cv w c20 (cv w c21 (cv w c22 (cv w c23 (cv w c24 (cv w c25 (cv w c26 (cv w c27 (cv w c28 (cv w c29 (cv w c30 (cv w c31 (cv w c32 (cv w c33 (cv w c34 (cv w c35 (cv w c36 (cv w c37 (cv w c38 (cv w c39 (cv w c40 (cv w c41 (cv w c42 (cv w c43 (cv w c44 (cv w c45 (cv w c46 (cv w c47 (cv w c48 (cv w c49 (cv w c50 (cv w c51 (cv w c52 (cv w c53 (cv w c54 (cv w c55 (cv w c56 (cv w c57 (cv w c58 (cv w c59 (cv w c60 (cv w c61 (cv w c62 (cv w c63 (cv w c64 (cv w c65 (cv w c66 (cv w c67 (cv w c68 (cv w c69 (cv w c70 (cv w c71 (cv w c72 (cv w c73 (cv w c74 (cv w c75 (cv w c76 (cv w c77 (cv w c78 (cv w c79 (cv w c80 (cv w c81 (cv w c82 (cv w c83 (cv w c84 (cv w c85 (cv w c86 (cv w c87 (cv w c88 (cv w c89 (cv w c90 (cv w c91 (cv w c92 (cv w c93 (cv w c94 (cv w c95 (cv w c96 (cv w c97 (cv w c98 (cv w c99 (cv w c100 (cv w c101 (cv w c102 (cv w c103 (cv w c104 (cv w c105 (cv w c106 (cv w c107 (cv w c108 (cv w c109 (cv w c110 (cv w c111 (cv w c112 (cv w c113 (cv w c114 (cv w c115 (cv w c116 (cv w c117 (cv w c118 (cv w c119 (cv w c120 (cv w c121 (cv w c122 (cv w c123 (cv w c124 (cv w c125 (cv w c126 (cv w c127 (cv w c128 (cv w c129 (cv w c130 (cv w c131 (cv w c132 (cv w c133 (cv w c134 (cv w c135 (cv w c136 (cv w c137 (cv w c138 (cv w c139 (cv w c140 (cv w c141 (cv w c142 (cv w c143 (cv w c144 (cv w c145 (cv w c146 (cv w c147 (cv w c148 (cv w c149 (cv w c150 (cv w c151 (cv w c152 (cv w c153 (cv w c154 (cv w c155 (cv w c156 (cv w c157 (cv w c158 (cv w c159 (cv w c160 (cv w c161 (cv w c162 (cv w c163 (cv w c164 (cv w c165 (cv w c166 (cv w c167 (cv w c168 (cv w c169 (cv w c170 (cv w c171 (cv w c172 (cv w c173 (cv w c174 (cv w c175 (cv w c176 (cv w c177 (cv w c178 (cv w c179 (cv w c180 (cv w c181 (cv w c182 (cv w c183 (cv w c184 (cv w c185 (cv w c186 (cv w c187 (cv w c188 (cv w c189 (cv w c190 (cv w c191 (cv w c192 (cv w c193 (cv w c194 (cv w c195 (cv w c196 (cv w c197 (cv w c198 (cv w c199 (cv w c200 (cv w c201 (cv w c202 (cv w c203 (cv w c204 (cv w c205 (cv w c206 (cv w c207 (cv w c208 (cv w c209 (cv w c210 (cv w c211 (cv w c212 (cv w c213 (cv w c214 (cv w c215 (cv w c216 (cv w c217 (cv w c218 (ce w c219))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def e1 : tauLe cls 40365 248020042372256 = true := by decide +kernel
def q1 : List (Nat × Nat × List Nat) := [(40365,13,[31050,0,15525,15525,15525,15525,12420,12420,18630,18630,15525]),(40365,1495,[30753,15228,0,16146,15561,12870,14886,12195,17991,15300,18603]),(40365,1495,[30753,15228,16146,0,12870,15561,12195,14886,15300,17991,18603]),(40365,13455,[25878,10353,10686,7995,0,11661,10440,8646,13545,11751,11973]),(40365,13455,[25878,10353,7995,10686,11661,0,8646,10440,11751,13545,11973]),(40365,13455,[27363,8733,11496,8805,11925,10131,0,11661,14490,12696,14538]),(40365,13455,[27363,8733,8805,11496,10131,11925,11661,0,12696,14490,14538]),(40365,13455,[21153,8733,8391,5700,8820,7026,8280,6486,0,11661,11433]),(40365,13455,[21153,8733,5700,8391,7026,8820,6486,8280,11661,0,11433]),(40365,299,[20925,5400,8775,8775,7020,7020,8100,8100,11205,11205,0]),(40365,1495,[15228,30753,0,16146,15561,12870,17991,15300,14886,12195,18603]),(40365,1495,[15228,30753,16146,0,12870,15561,15300,17991,12195,14886,18603]),(40365,13455,[10353,25878,10686,7995,0,11661,13545,11751,10440,8646,11973]),(40365,13455,[10353,25878,7995,10686,11661,0,11751,13545,8646,10440,11973]),(40365,13455,[8733,21153,8391,5700,8820,7026,0,11661,8280,6486,11433]),(40365,13455,[8733,21153,5700,8391,7026,8820,11661,0,6486,8280,11433]),(40365,13455,[8733,27363,11496,8805,11925,10131,14490,12696,0,11661,14538]),(40365,13455,[8733,27363,8805,11496,10131,11925,12696,14490,11661,0,14538]),(40365,299,[5400,20925,8775,8775,7020,7020,11205,11205,8100,8100,0]),(40365,5,[16146,16146,32292,0,13455,18837,13455,18837,13455,18837,16146]),(40365,1035,[10686,10686,26247,7410,0,14352,11115,12012,11115,12012,8931]),(40365,207,[7995,7995,20865,7410,8970,0,6630,11115,6630,11115,6240]),(40365,13455,[11496,8391,26382,7545,11250,12147,0,14352,11385,12282,10821]),(40365,2691,[8805,5700,21000,7545,6765,11250,8970,0,6900,11385,8130]),(40365,13455,[8391,11496,26382,7545,11250,12147,11385,12282,0,14352,10821]),(40365,2691,[5700,8805,21000,7545,6765,11250,6900,11385,8970,0,8130]),(40365,115,[8775,8775,27378,11232,10062,12753,11817,14508,11817,14508,0]),(40365,207,[7995,7995,7410,20865,0,8970,11115,6630,11115,6630,6240]),(40365,1035,[10686,10686,7410,26247,14352,0,12012,11115,12012,11115,8931]),(40365,2691,[8805,5700,7545,21000,11250,6765,0,8970,11385,6900,8130]),(40365,13455,[11496,8391,7545,26382,12147,11250,14352,0,12282,11385,10821]),(40365,2691,[5700,8805,7545,21000,11250,6765,11385,6900,0,8970,8130]),(40365,13455,[8391,11496,7545,26382,12147,11250,12282,11385,14352,0,10821]),(40365,115,[8775,8775,11232,27378,12753,10062,14508,11817,14508,11817,0]),(40365,45,[11661,11661,8970,14352,23322,0,9867,13455,9867,13455,11661]),(40365,897,[11925,8820,11250,11250,22365,8910,0,13455,11385,11385,13005]),(40365,13455,[10131,7026,6765,12147,18777,8910,9867,0,7797,11385,11211]),(40365,897,[8820,11925,11250,11250,22365,8910,11385,11385,0,13455,13005]),(40365,13455,[7026,10131,6765,12147,18777,8910,7797,11385,9867,0,11211]),(40365,1035,[7020,7020,10062,12753,18993,7332,9633,11427,9633,11427,0]),(40365,13455,[10131,7026,12147,6765,8910,18777,0,9867,11385,7797,11211]),(40365,897,[11925,8820,11250,11250,8910,22365,13455,0,11385,11385,13005]),(40365,13455,[7026,10131,12147,6765,8910,18777,11385,7797,0,9867,11211]),(40365,897,[8820,11925,11250,11250,8910,22365,11385,11385,13455,0,13005]),(40365,1035,[7020,7020,12753,10062,7332,18993,11427,9633,11427,9633,0]),(40365,45,[11661,11661,8970,14352,9867,13455,23322,0,9867,13455,11661]),(40365,39,[8280,14490,11385,11385,11385,11385,22770,9315,0,13455,11385]),(40365,585,[6486,12696,6900,12282,7797,11385,19182,9315,9867,0,9591]),(40365,13455,[8100,11205,11817,14508,9633,11427,22638,10977,11253,13047,0]),(40365,585,[6486,12696,12282,6900,11385,7797,9315,19182,0,9867,9591]),(40365,39,[8280,14490,11385,11385,11385,11385,9315,22770,13455,0,11385]),(40365,13455,[8100,11205,14508,11817,11427,9633,10977,22638,13047,11253,0]),(40365,45,[11661,11661,8970,14352,9867,13455,9867,13455,23322,0,11661]),(40365,13455,[11205,8100,11817,14508,9633,11427,11253,13047,22638,10977,0]),(40365,13455,[11205,8100,14508,11817,11427,9633,13047,11253,10977,22638,0])]
def p1 : excOK cls 39918 248020042372256 q1 = true := by decide +kernel
def e0 : tauLe cls 40365 247059849714336 = true := by decide +kernel
def q0 : List (Nat × Nat × List Nat) := [(39918,6653,[28686,0,14352,15072,13914,15042,13776,11304,17526,14376,14238]),(39918,6653,[30432,16098,0,14946,14526,12660,11994,15234,18318,17796,15264]),(39918,6653,[31200,17586,15714,0,12300,15624,12318,14376,15300,19182,19200]),(39918,19959,[27058,12286,11152,8158,0,9946,10886,9190,13588,15044,12624]),(39918,13306,[25647,12003,7875,10071,8535,0,10110,10554,11568,11940,13515]),(39918,39918,[27397,12487,8959,8515,11225,11860,0,9508,14320,12936,15017]),(39918,13306,[26943,9561,11745,10119,9075,11850,9054,0,12228,14352,14331]),(39918,13306,[21153,9993,9039,5253,7683,7074,8076,6438,0,11574,11967]),(39918,39918,[20599,6289,7963,8581,8585,6892,6138,8008,11020,0,10859]),(39918,19959,[20992,6544,5824,8992,6558,8860,8612,8380,11806,11252,0]),(39918,6653,[16098,30450,0,14226,14964,11970,12570,18282,15144,17772,15378]),(39918,6653,[17586,32658,16434,0,13458,15654,13614,18144,12846,19878,20034]),(39918,19959,[12286,26200,10714,7000,0,8818,11024,11800,9976,14582,12300]),(39918,13306,[12003,27045,8565,10041,9663,0,11376,14292,9084,12606,14319]),(39918,39918,[12487,26263,8383,7219,11087,10594,0,11980,10570,12336,14555]),(39918,13306,[9561,20865,8697,6351,6465,8112,6582,0,6006,11280,11397]),(39918,13306,[9993,27519,12213,7707,11295,9558,11826,12660,0,14724,15255]),(39918,39918,[6289,20665,7987,7885,9047,6226,6738,11080,7870,0,10997]),(39918,19959,[6544,20782,5710,8158,6882,8056,9074,11314,8518,11114,0]),(39918,6653,[15714,16434,30660,0,12720,17910,15270,14088,11928,16332,18882]),(39918,19959,[11152,10714,25678,7738,0,11812,13418,8482,9796,11774,11886]),(39918,13306,[7875,8565,20535,7785,6669,0,10776,7980,5910,6804,10911]),(39918,39918,[8959,8383,20953,5563,8693,11194,0,6268,7996,7134,11747]),(39918,13306,[11745,8697,26979,10407,9783,14424,12294,0,9144,11790,14301]),(39918,13306,[9039,12213,27357,8625,11475,12732,14400,9522,0,12096,15021]),(39918,39918,[7963,7987,25759,11431,11855,12028,11940,10570,10498,0,13391]),(39918,19959,[5824,5710,21088,9310,7296,11464,11882,8410,8752,8720,0]),(39918,19959,[8158,7000,7738,20458,0,6622,10868,7114,10588,8162,5724]),(39918,13306,[10071,10041,7785,25695,11859,0,13416,11802,11892,8382,9939]),(39918,39918,[8515,7219,5563,20833,11243,8554,0,7450,11338,6072,8135]),(39918,13306,[10119,6351,10407,24495,11151,10602,11112,0,11304,9546,9507]),(39918,13306,[5253,7707,8625,20553,10683,6750,11058,7362,0,7692,8067]),(39918,39918,[8581,7885,11431,27763,15467,10450,13002,12814,14902,0,10841]),(39918,19959,[8992,8158,9310,28192,13458,12436,15494,13204,15706,11270,0]),(39918,39918,[8535,9663,6669,11859,18481,0,9170,11310,7926,6842,10837]),(39918,39918,[11225,11087,8693,11243,22111,12800,0,11204,11618,8778,13279]),(39918,39918,[9075,6465,9783,11151,18265,11094,7358,0,7830,8498,10897]),(39918,39918,[7683,11295,11475,10683,21271,10716,10778,10836,0,10118,12931]),(39918,39918,[8585,9047,11855,15467,23629,11990,10296,13862,12476,0,13279]),(39918,6653,[6558,6882,7296,13458,19182,11538,10350,11814,10842,8832,0]),(39918,19959,[11860,10594,11194,8554,12800,21970,0,9064,12862,11106,11612]),(39918,6653,[11850,8112,14424,10602,11094,22404,9498,0,11214,12966,11370]),(39918,6653,[7074,9558,12732,6750,10716,18642,9534,7452,0,11202,10020]),(39918,19959,[6892,6226,12028,10450,11990,18832,7968,9394,11392,0,9284]),(39918,39918,[8860,8056,11464,12436,11538,22375,12017,11341,13753,12827,0]),(39918,19959,[9054,6582,12294,11112,7358,9498,18562,0,7416,10924,8822]),(39918,19959,[8076,11826,14400,11058,10778,9534,22396,11250,0,12958,11270]),(39918,6653,[6138,6738,11940,13002,10296,7968,19074,11436,9636,0,8778]),(39918,39918,[8612,9074,11882,15494,10350,12017,23629,13889,12503,13333,0]),(39918,6653,[6438,12660,9522,7362,10836,7452,11250,18666,0,9450,9864]),(39918,19959,[8008,11080,10570,12814,13862,9394,11436,22360,13144,0,10880]),(39918,39918,[8380,11314,8410,13204,11814,11341,13889,22711,13909,11231,0]),(39918,19959,[11020,7870,10498,14902,12476,11392,9636,13144,22594,0,10466]),(39918,39918,[11806,8518,8752,15706,10842,13753,12503,13909,23773,11645,0]),(39918,39918,[11252,11114,8720,11270,8832,12827,13333,11231,11645,22111,0])]
def p0 : excOK cls 39918 247059849714336 q0 = true := by decide +kernel
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 40365 39918 c :=
  excs_cons ⟨e0, q0, p0⟩ (excs_cons ⟨e1, q1, p1⟩ (excs_nil))
theorem den {V : Type*} [Fintype V] [DecidableEq V] {w' : V → V → ℕ} {A : Finset V} {s t : V}
    {r : ℚ} (hw : Symm w') (hs : Simple w' A) (hd : degs w' A = (cls.degs : Multiset ℕ))
    (hsA : s ∈ A) (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w' A) (hr : IsRes w' A s t r) :
    r.den ≤ 39918 :=
  class_den (wf_left w) closed exc_ok (by decide) hw hs hd hsA htA hst hc hr
end D3x4_4x7

theorem grp : DENH [(4444444433, 22233), (4444444444, 39918), (44444443333, 39918)] :=
  denh_cons (d := [3,3,4,4,4,4,4,4,4,4]) (T := 22233) (n := 4444444433)
    (fun V _ _ w A s t r hw hs hd hsA htA hst hc hr =>
      @D3x2_4x8.den V _ _ w A s t r hw hs hd hsA htA hst hc hr) (by norm_num) (
  denh_cons (d := [4,4,4,4,4,4,4,4,4,4]) (T := 39918) (n := 4444444444)
    (fun V _ _ w A s t r hw hs hd hsA htA hst hc hr =>
      @D4x10.den V _ _ w A s t r hw hs hd hsA htA hst hc hr) (by norm_num) (
  denh_cons (d := [3,3,3,3,4,4,4,4,4,4,4]) (T := 39918) (n := 44444443333)
    (fun V _ _ w A s t r hw hs hd hsA htA hst hc hr =>
      @D3x4_4x7.den V _ _ w A s t r hw hs hd hsA htA hst hc hr) (by norm_num) (
  denh_nil)))
end Enum
end A340708F

theorem OMA.solution : OMA.R_oeis_a340708_R2.H3 := A340708F.Enum.grp
