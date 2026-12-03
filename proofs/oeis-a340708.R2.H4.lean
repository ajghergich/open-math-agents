import OMAReductions.R_oeis_a340708_R2

/-!
OEIS A340708 (largest reduced denominator of a network of 19 or 20 unit
resistors), step H4 of oeis-a340708.R2:
the search results imply the upper bound(s).  Networks are turned into multigraphs, the
reduced denominator divides the tree count, and deletion and contraction bound the tree
count of every graph by a table indexed by degree lists (11264 entries, each re-derived
by the kernel from smaller entries).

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

namespace A340708F.DP

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: l => bif Nat.ble x a then x :: a :: l else a :: ins x l

def insAll : List Nat → List Nat → List Nat
  | [], o => o
  | a :: m, o => ins a (insAll m o)

def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && beqL l m
  | _, _ => false

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumN l)

def maxL : List Nat → Nat
  | [] => 0
  | a :: l => bif Nat.ble a (maxL l) then maxL l else a

def erase1 : List Nat → Nat → List Nat
  | [], _ => []
  | a :: l, x => bif Nat.beq a x then l else a :: erase1 l x

def diffL : List Nat → List Nat → List Nat
  | l, [] => l
  | l, a :: as => diffL (erase1 l a) as

def dd : List Nat → List Nat
  | [] => []
  | a :: l => bif l.any (fun b => Nat.beq b a) then dd l else a :: dd l

inductive Tab where
  | leaf
  | node (a y : Nat) (c s : Tab)

def sOf (y : Nat) : Nat := Nat.mod (Nat.div (Nat.sub y 1) 2) 65536

def pOf (y : Nat) : Nat := Nat.div (Nat.sub y 1) 131072

def oOf (y : Nat) : Bool := Nat.beq (Nat.mod (Nat.sub y 1) 2) 1

def Tab.find : Tab → List Nat → Option (Nat × Nat)
  | Tab.leaf, _ => none
  | Tab.node _ _ _ _, [] => none
  | Tab.node a y _ s, [x] =>
    bif Nat.beq a x then (bif Nat.beq y 0 then none else some (sOf y, pOf y)) else s.find [x]
  | Tab.node a _ c s, x :: x' :: xs =>
    bif Nat.beq a x then c.find (x' :: xs) else s.find (x :: x' :: xs)

def Tab.ents : Tab → List Nat → List (List Nat × Nat) → List (List Nat × Nat)
  | Tab.leaf, _, acc => acc
  | Tab.node a y c s, pre, acc =>
    bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
    else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)

def Tab.all (f : List Nat → Nat → Nat → Bool → Bool) (T : Tab) : Bool :=
  (T.ents [] []).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.allFrom (f : List Nat → Nat → Nat → Bool → Bool) (t : Tab) (pre : List Nat) (lo : Nat) :
    Bool :=
  ((t.ents pre []).drop lo).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.allR (f : List Nat → Nat → Nat → Bool → Bool) (t : Tab) (pre : List Nat) (lo n : Nat) :
    Bool :=
  (((t.ents pre []).drop lo).take n).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.n (z : Nat) (c s : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) c s

def Tab.l (z : Nat) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) Tab.leaf Tab.leaf

def Tab.c (z : Nat) (c : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) c Tab.leaf

def Tab.s (z : Nat) (s : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) Tab.leaf s

def pickS : Option (Nat × Nat) → Option Nat
  | some sp => some sp.1
  | none => none

def pickM : Option (Nat × Nat) → Option Nat
  | some sp =>
    bif Nat.beq sp.2 0 then none
    else some (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1)
  | none => none

def getS (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else bif Nat.ble (Nat.add l.length 2) (maxL (a :: b :: l)) then some 0
    else pickS (T.find (a :: b :: l))

def getM (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else pickM (T.find (a :: b :: l))

def mods : List Nat → List (List Nat)
  | [] => []
  | a :: as => ((a + as.length + 1 - 2) :: as) :: (mods as).map (fun m => (a - 1) :: m)

def isSkip : Option Nat → Nat → Bool
  | some x, a => Nat.beq x a
  | none, _ => false

def subsD : Option Nat → List Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | _, [], _ + 1 => []
  | skip, a :: l, k + 1 =>
    bif isSkip skip a then subsD skip l (k + 1)
    else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1)

def addO : Option Nat → Option Nat → Option Nat
  | some b, some r => some (Nat.add b r)
  | _, _ => none

def leO : Option Nat → Nat → Bool
  | some t, s => Nat.ble t s
  | none, _ => false

def ltO : Option Nat → Nat → Bool
  | some t, s => Nat.blt t s
  | none, _ => false

def sumPieces (T : Tab) (o : List Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | [m] => getS T (insAll m o)
  | m :: m' :: ms => addO (getM T (insAll m o)) (sumPieces T o (m' :: ms))

def checkS (T : Tab) : List Nat → Nat → Bool
  | [], _ => true
  | δ :: rest, s =>
    bif Nat.beq δ 0 then true
    else bif Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) then true
    else (subsD none rest δ).all (fun as =>
      leO (sumPieces T (diffL rest as) (mods as.reverse)) s)

def checkP (T : Tab) (d : List Nat) (p : Nat) : Bool :=
  bif Nat.blt (sumN d) (Nat.mul 2 (maxL d)) then true
  else (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
    bif Nat.blt e1 e2 then true else
    (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
      leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
        (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2)))) p)))

def chkE (T : Tab) (O : List (List Nat × Nat)) (d : List Nat) (s p : Nat) (o : Bool) : Bool :=
  (bif o then O.any (fun e => beqL e.1 d && Nat.beq e.2 s) else checkS T d s) &&
    (bif Nat.beq p 0 then true else checkP T d (Nat.pred p))

def parts : Nat → Nat → Nat → List (List Nat)
  | 0, _, left => bif Nat.beq left 0 then [[]] else []
  | fuel + 1, lo, left =>
    bif Nat.beq left 0 then [[]]
    else (List.range' lo (left + 1 - lo)).flatMap (fun x =>
      (parts fuel x (left - x)).map (fun t => x :: t))

def coarseOK (T : Tab) (m u : Nat) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => leO (getS T d) u)

def topOK (T : Tab) (m t : Nat) (tops : List (List Nat)) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => tops.any (fun e => beqL e d) || ltO (getS T d) t)

def uOK (U : List Nat) : Bool :=
  Nat.ble 1 (U.getD 0 0) &&
  (List.range (U.length - 1)).all (fun m => Nat.ble (U.getD m 0) (U.getD (m + 1) 0)) &&
  (List.range (U.length - 2)).all (fun m =>
    Nat.ble (Nat.add (U.getD m 0) (U.getD (m + 1) 0)) (U.getD (m + 2) 0))

end A340708F.DP

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra h'
  have h2 : Nat.ble a b = true := Nat.ble_eq_true_of_le (by omega)
  rw [h2] at h
  cases h

theorem blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have := ble_false (a := a + 1) (b := b) h
  omega

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ins_perm (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | a :: l => by
    show (bif Nat.ble x a then x :: a :: l else a :: ins x l).Perm (x :: a :: l)
    cases Nat.ble x a with
    | true => exact List.Perm.refl _
    | false => exact ((ins_perm x l).cons a).trans (List.Perm.swap x a l)

theorem ins_coe (x : ℕ) (l : List ℕ) : (↑(ins x l) : Multiset ℕ) = x ::ₘ ↑l := by
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.mpr (ins_perm x l)

theorem insAll_coe : ∀ (m o : List ℕ), (↑(insAll m o) : Multiset ℕ) = ↑m + ↑o
  | [], o => by
    show (↑o : Multiset ℕ) = ↑([] : List ℕ) + ↑o
    rw [Multiset.coe_nil, zero_add]
  | a :: m, o => by
    show (↑(ins a (insAll m o)) : Multiset ℕ) = ↑(a :: m) + ↑o
    rw [ins_coe, insAll_coe m o, ← Multiset.cons_coe, Multiset.cons_add]

theorem ins_pairwise (x : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (ins x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: l, h => by
    have h' := List.pairwise_cons.mp h
    show (bif Nat.ble x a then x :: a :: l else a :: ins x l).Pairwise (· ≤ ·)
    cases hc : Nat.ble x a with
    | true =>
      have hxa : x ≤ a := Nat.le_of_ble_eq_true hc
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro b hb
      rcases List.mem_cons.mp hb with h1 | h1
      · rw [h1]; exact hxa
      · exact le_trans hxa (h'.1 b h1)
    | false =>
      have hax := ble_false hc
      refine List.pairwise_cons.mpr ⟨?_, ins_pairwise x l h'.2⟩
      intro b hb
      rcases List.mem_cons.mp ((ins_perm x l).subset hb) with h1 | h1
      · rw [h1]; omega
      · exact h'.1 b h1

theorem insAll_pairwise : ∀ m : List ℕ, (insAll m []).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | a :: m => ins_pairwise a _ (insAll_pairwise m)

theorem beqL_eq : ∀ (a b : List ℕ), beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by
    have h' : false = true := h
    cases h'
  | _ :: _, [], h => by
    have h' : false = true := h
    cases h'
  | a :: l, b :: m, h => by
    have h' : (Nat.beq a b && beqL l m) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Nat.eq_of_beq_eq_true h'.1, beqL_eq l m h'.2]

theorem sumN_eq : ∀ l : List ℕ, sumN l = l.sum
  | [] => rfl
  | a :: l => by
    show a + sumN l = (a :: l).sum
    rw [sumN_eq l, List.sum_cons]

theorem le_maxL : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ maxL l
  | a :: l, x, h => by
    show x ≤ (bif Nat.ble a (maxL l) then maxL l else a)
    cases hc : Nat.ble a (maxL l) with
    | true =>
      have hle : a ≤ maxL l := Nat.le_of_ble_eq_true hc
      show x ≤ maxL l
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]; exact hle
      · exact le_maxL l x h1
    | false =>
      have hlt := ble_false hc
      show x ≤ a
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]
      · have := le_maxL l x h1
        omega

theorem maxL_mem : ∀ (l : List ℕ), l ≠ [] → maxL l ∈ l
  | [], h => absurd rfl h
  | a :: l, _ => by
    show (bif Nat.ble a (maxL l) then maxL l else a) ∈ a :: l
    cases hc : Nat.ble a (maxL l) with
    | false => exact List.mem_cons_self
    | true =>
      show maxL l ∈ a :: l
      by_cases hl : l = []
      · subst hl
        have h0 : a ≤ 0 := Nat.le_of_ble_eq_true hc
        have h1 : a = 0 := by omega
        subst h1
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (maxL_mem l hl)

theorem erase1_eq : ∀ (l : List ℕ) (x : ℕ), erase1 l x = l.erase x
  | [], _ => rfl
  | a :: l, x => by
    show (bif Nat.beq a x then l else a :: erase1 l x) = (a :: l).erase x
    rw [List.erase_cons]
    cases hc : Nat.beq a x with
    | true =>
      have := Nat.eq_of_beq_eq_true hc
      subst this
      simp
    | false =>
      have := Nat.ne_of_beq_eq_false hc
      simp [this, erase1_eq l x]

theorem erase1_coe (l : List ℕ) (x : ℕ) :
    (↑(erase1 l x) : Multiset ℕ) = (↑l : Multiset ℕ).erase x := by
  rw [erase1_eq, Multiset.coe_erase]

theorem diffL_eq : ∀ (as l : List ℕ), diffL l as = l.diff as
  | [], l => by
    show l = l.diff []
    rw [List.diff_nil]
  | a :: as, l => by
    show diffL (erase1 l a) as = l.diff (a :: as)
    rw [diffL_eq as, erase1_eq, List.diff_cons]

theorem diffL_coe (l as : List ℕ) : (↑(diffL l as) : Multiset ℕ) = ↑l - ↑as := by
  rw [diffL_eq, Multiset.coe_sub]

theorem mem_dd : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ∈ dd l
  | a :: l, x, h => by
    show x ∈ (bif l.any (fun b => Nat.beq b a) then dd l else a :: dd l)
    cases hc : l.any (fun b => Nat.beq b a) with
    | true =>
      show x ∈ dd l
      rcases List.mem_cons.mp h with h1 | h1
      · obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hc
        have := Nat.eq_of_beq_eq_true hba
        rw [h1, ← this]
        exact mem_dd l b hb
      · exact mem_dd l x h1
    | false =>
      show x ∈ a :: dd l
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dd l x h1)

theorem ents_acc : ∀ (T : Tab) (pre : List ℕ) (acc : List (List ℕ × ℕ)) (e : List ℕ × ℕ),
    e ∈ acc → e ∈ T.ents pre acc
  | Tab.leaf, _, _, _, h => h
  | Tab.node a y c s, pre, acc, e, h => by
    have h1 := ents_acc c (a :: pre) _ e (ents_acc s pre acc e h)
    show e ∈ (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc))
    cases Nat.beq y 0 with
    | true => exact h1
    | false => exact List.mem_cons_of_mem _ h1

theorem find_ents : ∀ (T : Tab) (q : List ℕ) (sp : ℕ × ℕ) (pre : List ℕ)
    (acc : List (List ℕ × ℕ)), T.find q = some sp →
    ∃ y, (pre.reverse ++ q, y) ∈ T.ents pre acc ∧ sp = (sOf y, pOf y)
  | Tab.leaf, _, _, _, _, h => by
    have h' : (none : Option (ℕ × ℕ)) = some _ := h
    cases h'
  | Tab.node a y c s, [], _, _, _, h => by
    have h' : (none : Option (ℕ × ℕ)) = some _ := h
    cases h'
  | Tab.node a y c s, [x], sp, pre, acc, h => by
    have hE : (Tab.node a y c s).ents pre acc = (bif Nat.beq y 0 then
        c.ents (a :: pre) (s.ents pre acc)
        else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) := rfl
    have h' : (bif Nat.beq a x then (bif Nat.beq y 0 then none else some (sOf y, pOf y))
        else s.find [x]) = some sp := h
    cases hax : Nat.beq a x with
    | false =>
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents s [x] sp pre acc h'
      refine ⟨y', ?_, he⟩
      have h1 := ents_acc c (a :: pre) _ _ hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact h1
      | false => exact List.mem_cons_of_mem _ h1
    | true =>
      have hax' := Nat.eq_of_beq_eq_true hax
      subst hax'
      rw [hax] at h'
      cases hy : Nat.beq y 0 with
      | true =>
        rw [hy] at h'
        have h'' : (none : Option (ℕ × ℕ)) = some sp := h'
        cases h''
      | false =>
        rw [hy] at h'
        have hsp : (sOf y, pOf y) = sp := Option.some.inj h'
        refine ⟨y, ?_, hsp.symm⟩
        rw [hE, hy]
        have hr : pre.reverse ++ [a] = (a :: pre).reverse := by simp
        rw [hr]
        exact List.mem_cons_self
  | Tab.node a y c s, x :: x' :: xs', sp, pre, acc, h => by
    have hE : (Tab.node a y c s).ents pre acc = (bif Nat.beq y 0 then
        c.ents (a :: pre) (s.ents pre acc)
        else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) := rfl
    have h' : (bif Nat.beq a x then c.find (x' :: xs') else s.find (x :: x' :: xs')) =
        some sp := h
    cases hax : Nat.beq a x with
    | false =>
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents s (x :: x' :: xs') sp pre acc h'
      refine ⟨y', ?_, he⟩
      have h1 := ents_acc c (a :: pre) _ _ hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact h1
      | false => exact List.mem_cons_of_mem _ h1
    | true =>
      have hax' := Nat.eq_of_beq_eq_true hax
      subst hax'
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents c (x' :: xs') sp (a :: pre) (s.ents pre acc) h'
      refine ⟨y', ?_, he⟩
      have hr : (a :: pre).reverse ++ x' :: xs' = pre.reverse ++ a :: x' :: xs' := by simp
      rw [hr] at hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact hm
      | false => exact List.mem_cons_of_mem _ hm

theorem find_spec (f : List ℕ → ℕ → ℕ → Bool → Bool) (T : Tab) (q : List ℕ) (sp : ℕ × ℕ)
    (h : T.find q = some sp) (ha : T.all f = true) : ∃ o, f q sp.1 sp.2 o = true := by
  obtain ⟨y, hm, he⟩ := find_ents T q sp [] [] h
  have h1 := List.all_eq_true.mp ha _ hm
  rw [he]
  exact ⟨oOf y, by simpa using h1⟩

theorem ents_append : ∀ (T : Tab) (pre : List ℕ) (acc : List (List ℕ × ℕ)),
    T.ents pre acc = T.ents pre [] ++ acc
  | Tab.leaf, _, _ => rfl
  | Tab.node a y c s, pre, acc => by
    show (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) =
      (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre [])
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre [])) ++ acc
    rw [ents_append c (a :: pre) (s.ents pre acc), ents_append c (a :: pre) (s.ents pre []),
      ents_append s pre acc]
    cases Nat.beq y 0 with
    | true => exact (List.append_assoc _ _ _).symm
    | false =>
      show ((a :: pre).reverse, y) :: (c.ents (a :: pre) [] ++ (s.ents pre [] ++ acc)) =
        ((a :: pre).reverse, y) :: (c.ents (a :: pre) [] ++ s.ents pre []) ++ acc
      rw [List.cons_append, List.append_assoc]

theorem all_step {f : List ℕ → ℕ → ℕ → Bool → Bool} {t : Tab} {pre : List ℕ} {lo n : ℕ}
    (h : t.allR f pre lo n = true) (h2 : t.allFrom f pre (lo + n) = true) :
    t.allFrom f pre lo = true := by
  unfold Tab.allFrom Tab.allR at *
  have hsplit : (t.ents pre []).drop lo =
      ((t.ents pre []).drop lo).take n ++ (t.ents pre []).drop (lo + n) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hsplit, List.all_append, Bool.and_eq_true]
  exact ⟨h, h2⟩

theorem all_leaf {f : List ℕ → ℕ → ℕ → Bool → Bool} {pre : List ℕ} :
    Tab.leaf.allFrom f pre 0 = true := rfl

theorem all_n {f : List ℕ → ℕ → ℕ → Bool → Bool} {z : ℕ} {c s : Tab} {pre : List ℕ}
    (h0 : (bif Nat.beq (Nat.div z 32) 0 then true
      else f ((Nat.mod z 32 :: pre).reverse) (sOf (Nat.div z 32)) (pOf (Nat.div z 32))
        (oOf (Nat.div z 32))) = true)
    (hc : c.allFrom f (Nat.mod z 32 :: pre) 0 = true) (hs : s.allFrom f pre 0 = true) :
    (Tab.n z c s).allFrom f pre 0 = true := by
  unfold Tab.allFrom at *
  rw [List.drop_zero] at hc hs ⊢
  have hE : (Tab.n z c s).ents pre [] = (bif Nat.beq (Nat.div z 32) 0 then
      c.ents (Nat.mod z 32 :: pre) (s.ents pre [])
      else ((Nat.mod z 32 :: pre).reverse, Nat.div z 32) ::
        c.ents (Nat.mod z 32 :: pre) (s.ents pre [])) := rfl
  rw [hE, ents_append c (Nat.mod z 32 :: pre) (s.ents pre [])]
  cases hy : Nat.beq (Nat.div z 32) 0 with
  | true =>
    show (c.ents (Nat.mod z 32 :: pre) [] ++ s.ents pre []).all _ = true
    rw [List.all_append, hc, hs]
    rfl
  | false =>
    rw [hy] at h0
    show (((Nat.mod z 32 :: pre).reverse, Nat.div z 32) ::
      (c.ents (Nat.mod z 32 :: pre) [] ++ s.ents pre [])).all _ = true
    rw [List.all_cons, List.all_append, hc, hs]
    have h0' : f ((Nat.mod z 32 :: pre).reverse) (sOf (Nat.div z 32)) (pOf (Nat.div z 32))
        (oOf (Nat.div z 32)) = true := h0
    rw [h0']
    rfl

theorem all_top {f : List ℕ → ℕ → ℕ → Bool → Bool} {T : Tab} (h : T.allFrom f [] 0 = true) :
    Tab.all f T = true := h

theorem mods_cons (a : ℕ) (as : List ℕ) :
    mods (a :: as) = ((a + as.length + 1 - 2) :: as) :: (mods as).map (fun m => (a - 1) :: m) :=
  rfl

theorem mods_ne : ∀ {as : List ℕ}, as ≠ [] → mods as ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => by
    rw [mods_cons]
    exact List.cons_ne_nil _ _

theorem subsD_complete : ∀ (l : List ℕ) (skip : Option ℕ) (k : ℕ) (as : List ℕ),
    as.Sublist l → as.length = k → (∀ x, skip = some x → ∀ t, as ≠ x :: t) →
    as ∈ subsD skip l k
  | [], skip, 0, as, _, hk, _ => by
    have : as = [] := List.length_eq_zero_iff.mp hk
    subst this
    exact List.mem_singleton.mpr rfl
  | [], skip, k + 1, as, hs, hk, _ => by
    have : as = [] := List.sublist_nil.mp hs
    subst this
    simp at hk
  | a :: l, skip, 0, as, _, hk, _ => by
    have : as = [] := List.length_eq_zero_iff.mp hk
    subst this
    exact List.mem_singleton.mpr rfl
  | a :: l, skip, k + 1, as, hs, hk, hskip => by
    have hsub : (∃ t, as = a :: t ∧ t.Sublist l) ∨ ((∀ t, as ≠ a :: t) ∧ as.Sublist l) := by
      rcases List.sublist_cons_iff.mp hs with h | ⟨r, hr, hrl⟩
      · by_cases hh : ∃ t, as = a :: t
        · obtain ⟨t, ht⟩ := hh
          left
          refine ⟨t, ht, ?_⟩
          subst ht
          exact (List.sublist_cons_self a t).trans h
        · right
          exact ⟨fun t ht => hh ⟨t, ht⟩, h⟩
      · left
        exact ⟨r, hr, hrl⟩
    have hnone : as ∈ (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1) := by
      rcases hsub with ⟨t, ht, htl⟩ | ⟨hne, hl⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨t, subsD_complete l none k t htl ?_ ?_,
          ht.symm⟩)
        · subst ht
          simpa using hk
        · intro x hx
          cases hx
      · refine List.mem_append_right _ (subsD_complete l (some a) (k + 1) as hl hk ?_)
        intro x hx t
        cases hx
        exact hne t
    show as ∈ (bif isSkip skip a then subsD skip l (k + 1)
      else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1))
    cases skip with
    | none => exact hnone
    | some x =>
      show as ∈ (bif Nat.beq x a then subsD (some x) l (k + 1)
        else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1))
      cases hc : Nat.beq x a with
      | false => exact hnone
      | true =>
        have hxa := Nat.eq_of_beq_eq_true hc
        show as ∈ subsD (some x) l (k + 1)
        rcases hsub with ⟨t, ht, _⟩ | ⟨_, hl⟩
        · exact absurd ht (by rw [← hxa]; exact hskip x rfl t)
        · exact subsD_complete l (some x) (k + 1) as hl hk hskip

theorem parts_complete : ∀ (fuel lo left : ℕ) (d : List ℕ), 1 ≤ lo → d.length ≤ fuel →
    d.Pairwise (· ≤ ·) → (∀ x ∈ d, lo ≤ x) → d.sum = left → d ∈ parts fuel lo left
  | 0, lo, left, d, _, hlen, _, _, hsum => by
    have : d = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    have : left = 0 := by simpa using hsum.symm
    subst this
    exact List.mem_singleton.mpr rfl
  | fuel + 1, lo, left, d, hlo, hlen, hp, hge, hsum => by
    show d ∈ (bif Nat.beq left 0 then [[]] else (List.range' lo (left + 1 - lo)).flatMap
      (fun x => (parts fuel x (left - x)).map (fun t => x :: t)))
    cases d with
    | nil =>
      have : left = 0 := by simpa using hsum.symm
      subst this
      exact List.mem_singleton.mpr rfl
    | cons x d' =>
      have hx : lo ≤ x := hge x List.mem_cons_self
      have hs : x + d'.sum = left := by simpa using hsum
      rw [beq_false_of_ne (by omega : left ≠ 0)]
      show x :: d' ∈ (List.range' lo (left + 1 - lo)).flatMap
        (fun x => (parts fuel x (left - x)).map (fun t => x :: t))
      rw [List.mem_flatMap]
      have hp' := List.pairwise_cons.mp hp
      refine ⟨x, List.mem_range'_1.mpr ⟨hx, by omega⟩, List.mem_map.mpr ⟨d', ?_, rfl⟩⟩
      exact parts_complete fuel x (left - x) d' (by omega) (by simpa using hlen) hp'.2
        (fun y hy => hp'.1 y hy) (by omega)

theorem three_len_le_sum : ∀ d : List ℕ, (∀ x ∈ d, 3 ≤ x) → 3 * d.length ≤ d.sum
  | [], _ => by simp
  | a :: d, h => by
    have h1 := h a List.mem_cons_self
    have h2 := three_len_le_sum d (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, List.sum_cons]
    omega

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

theorem leO_true {x : Option ℕ} {s : ℕ} (h : leO x s = true) : ∃ t, x = some t ∧ t ≤ s := by
  cases x with
  | none =>
    have h' : false = true := h
    cases h'
  | some t => exact ⟨t, rfl, Nat.le_of_ble_eq_true h⟩

theorem ltO_true {x : Option ℕ} {s : ℕ} (h : ltO x s = true) : ∃ t, x = some t ∧ t < s := by
  cases x with
  | none =>
    have h' : false = true := h
    cases h'
  | some t => exact ⟨t, rfl, blt_true h⟩

theorem addO_some {x y : Option ℕ} {t : ℕ} (h : addO x y = some t) :
    ∃ b r, x = some b ∧ y = some r ∧ b + r = t := by
  cases x with
  | none =>
    cases y with
    | none =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
    | some r =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
  | some b =>
    cases y with
    | none =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
    | some r => exact ⟨b, r, rfl, rfl, Option.some.inj h⟩

theorem mem_degs {w : V → V → ℕ} {A : Finset V} {x : ℕ} :
    x ∈ degs w A ↔ ∃ a ∈ A, deg w A a = x := by
  unfold degs
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, Finset.mem_val.mp ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, Finset.mem_val.mpr ha, h⟩

theorem degs_cons {w : V → V → ℕ} {A : Finset V} {y : V} (hy : y ∈ A) :
    degs w A = deg w A y ::ₘ (A.erase y).val.map (deg w A) := by
  unfold degs
  rw [val_split hy, Multiset.map_cons]

theorem card_of_degs {w : V → V → ℕ} {A : Finset V} {d : List ℕ} (hd : degs w A = ↑d) :
    A.card = d.length := by
  rw [← degs_card w A, hd, Multiset.coe_card]

theorem w_zero_of_deg_zero {w : V → V → ℕ} {A : Finset V} {y : V} (hd : deg w A y = 0) :
    ∀ b ∈ A, b ≠ y → w y b = 0 := by
  intro b hb hby
  unfold deg at hd
  exact Finset.sum_eq_zero_iff.mp hd b (Finset.mem_erase.mpr ⟨hby, hb⟩)

theorem tau_deg_zero {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V} (hy : y ∈ A)
    (hd : deg w A y = 0) (hg : g ∈ A) (hc : 2 ≤ A.card) : tau w A g = 0 := by
  have hiso := w_zero_of_deg_zero hd
  by_cases hyg : y = g
  · obtain ⟨g', hg', hne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) y
    rw [tau_ground hw hg hg']
    exact tau_eq_zero_of_isolated hy (Ne.symm hne) hiso
  · exact tau_eq_zero_of_isolated hy hyg hiso

theorem tau_card_one (w : V → V → ℕ) {A : Finset V} {g : V} (hg : g ∈ A) (hc : A.card = 1) :
    tau w A g = 1 := by
  apply tau_eq_one_of_erase_empty
  apply Finset.card_eq_zero.mp
  rw [Finset.card_erase_of_mem hg, hc]

theorem tau_le_one_of_deg_zero {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V}
    (hy : y ∈ A) (hd : deg w A y = 0) (hg : g ∈ A) : tau w A g ≤ 1 := by
  by_cases hc : 2 ≤ A.card
  · rw [tau_deg_zero hw hy hd hg hc]
    exact zero_le_one
  · have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rw [tau_card_one w hg (by omega)]

theorem simple_deg_lt {w : V → V → ℕ} {A : Finset V} (hs : Simple w A) {a : V} (ha : a ∈ A) :
    deg w A a + 1 ≤ A.card := by
  have h1 : deg w A a ≤ ∑ c ∈ A.erase a, 1 := by
    unfold deg
    refine Finset.sum_le_sum ?_
    intro c hc
    exact hs a ha c (Finset.mem_of_mem_erase hc) (Ne.symm (Finset.ne_of_mem_erase hc))
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ha] at h1
  have : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

theorem two_deg_le_dsum {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {a : V} (ha : a ∈ A) :
    2 * deg w A a ≤ dsum w A := by
  unfold dsum
  rw [← Finset.add_sum_erase _ _ ha]
  have : deg w A a ≤ ∑ c ∈ A.erase a, deg w A c := by
    show ∑ c ∈ A.erase a, w a c ≤ ∑ c ∈ A.erase a, deg w A c
    refine Finset.sum_le_sum ?_
    intro c hc
    rw [hw a c]
    exact le_deg ha (Finset.ne_of_mem_erase hc)
  omega

theorem map_split (S : Finset V) (us : List V) (hn : us.Nodup) (hs : ∀ u ∈ us, u ∈ S)
    (f : V → ℕ) :
    S.val.map f = ↑(us.map f) + (S.filter (fun b => b ∉ us)).val.map f := by
  have h1 := Multiset.filter_add_not (fun b => b ∈ us) S.val
  have h2 : Multiset.filter (fun b => b ∈ us) S.val = ↑us := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.filter _ S.nodup) (Multiset.coe_nodup.mpr hn)).mpr ?_
    intro a
    rw [Multiset.mem_filter, Multiset.mem_coe]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_val.mpr (hs a h), h⟩⟩
  rw [h2] at h1
  conv_lhs => rw [← h1]
  rw [Multiset.map_add, Multiset.map_coe, Finset.filter_val]

theorem deg_eq_length {w : V → V → ℕ} {A : Finset V} {y : V} {us : List V} (hnd : us.Nodup)
    (hN : ∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1)
    (hO : ∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0) : deg w A y = us.length := by
  unfold deg
  have h1 : ∀ c ∈ A.erase y, w y c = if c ∈ us then 1 else 0 := by
    intro c hc
    by_cases h : c ∈ us
    · rw [if_pos h]
      exact (hN c h).2.2
    · rw [if_neg h]
      exact hO c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) h
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.cast_id]
  have h2 : (A.erase y).filter (fun c => c ∈ us) = us.toFinset := by
    ext c
    rw [Finset.mem_filter, List.mem_toFinset, Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨⟨(hN c h).2.1, (hN c h).1⟩, h⟩⟩
  rw [h2, List.toFinset_card_of_nodup hnd]

theorem dec_le (w : V → V → ℕ) (y u a b : V) : dec w y u a b ≤ w a b := by
  unfold dec
  split_ifs <;> omega

theorem dec_row {w : V → V → ℕ} {y u b : V} (hyu : y ≠ u) (hbu : b ≠ u) :
    dec w y u y b = w y b := by
  simp [dec, hbu, hyu]

theorem dec_self (w : V → V → ℕ) (y u : V) : dec w y u y u = w y u - 1 := by
  simp [dec]

def MB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A → A.card + dsum w A ≤ n →
    degs w A = ds → tau w A g ≤ (b : ℤ)

def SB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → Simple w A → g ∈ A →
    A.card + dsum w A ≤ n → degs w A = ds → tau w A g ≤ (b : ℤ)

def Good (V : Type*) [Fintype V] [DecidableEq V] (T : Tab) (n : ℕ) : Prop :=
  ∀ (d : List ℕ) (b : ℕ), (getM T d = some b → MB V n ↑d b) ∧ (getS T d = some b → SB V n ↑d b)

def PiecesLe (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (O : Multiset ℕ) :
    List (List ℕ) → ℕ → Prop
  | [], _ => True
  | [m], t => SB V n (↑m + O) t
  | m :: m' :: ms, t => ∃ b r, MB V n (↑m + O) b ∧ PiecesLe V n O (m' :: ms) r ∧ b + r ≤ t

theorem PiecesLe_cons {n : ℕ} {O : Multiset ℕ} (m : List ℕ) {ms : List (List ℕ)} (h : ms ≠ [])
    (t : ℕ) : PiecesLe V n O (m :: ms) t ↔
      ∃ b r, MB V n (↑m + O) b ∧ PiecesLe V n O ms r ∧ b + r ≤ t := by
  cases ms with
  | nil => exact absurd rfl h
  | cons m' ms' => exact Iff.rfl

theorem PiecesLe_map_cons (n : ℕ) (O : Multiset ℕ) (c : ℕ) : ∀ (ms : List (List ℕ)) (t : ℕ),
    PiecesLe V n O (ms.map (fun m => c :: m)) t ↔ PiecesLe V n (c ::ₘ O) ms t
  | [], _ => Iff.rfl
  | [m], t => by
    show SB V n (↑(c :: m) + O) t ↔ SB V n (↑m + c ::ₘ O) t
    rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
  | m :: m' :: ms, t => by
    show (∃ b r, MB V n (↑(c :: m) + O) b ∧
        PiecesLe V n O ((m' :: ms).map (fun m => c :: m)) r ∧ b + r ≤ t) ↔
      (∃ b r, MB V n (↑m + c ::ₘ O) b ∧ PiecesLe V n (c ::ₘ O) (m' :: ms) r ∧ b + r ≤ t)
    rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    constructor
    · rintro ⟨b, r, h1, h2, h3⟩
      exact ⟨b, r, h1, (PiecesLe_map_cons n O c (m' :: ms) r).mp h2, h3⟩
    · rintro ⟨b, r, h1, h2, h3⟩
      exact ⟨b, r, h1, (PiecesLe_map_cons n O c (m' :: ms) r).mpr h2, h3⟩

theorem pieces_of_sum {T : Tab} {n : ℕ} (hG : Good V T n) (o : List ℕ) :
    ∀ (ms : List (List ℕ)) (t : ℕ), sumPieces T o ms = some t → PiecesLe V n (↑o) ms t
  | [], _, _ => trivial
  | [m], t, h => by
    show SB V n (↑m + ↑o) t
    rw [← insAll_coe]
    exact (hG _ _).2 h
  | m :: m' :: ms, t, h => by
    have h' : addO (getM T (insAll m o)) (sumPieces T o (m' :: ms)) = some t := h
    obtain ⟨b, r, hb, hr, hbr⟩ := addO_some h'
    refine ⟨b, r, ?_, pieces_of_sum hG o (m' :: ms) r hr, le_of_eq hbr⟩
    rw [← insAll_coe]
    exact (hG _ _).1 hb

theorem star (n : ℕ) : ∀ (us : List V) (w : V → V → ℕ) (A : Finset V) (y g : V) (t : ℕ),
    Symm w → Simple w A → y ∈ A → g ∈ A → us.Nodup → us ≠ [] →
    (∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1) →
    (∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0) →
    A.card + dsum w A ≤ n + 1 →
    PiecesLe V n (((A.erase y).filter (fun b => b ∉ us)).val.map (deg w A))
      (mods (us.map (deg w A))) t →
    tau w A g ≤ (t : ℤ) := by
  intro us
  induction us with
  | nil =>
    intro w A y g t _ _ _ _ _ hne
    exact absurd rfl hne
  | cons u us ih =>
    intro w A y g t hw hs hy hg hnd _ hN hO hm hP
    obtain ⟨hu, huy, hwu⟩ := hN u List.mem_cons_self
    have hyu : y ≠ u := Ne.symm huy
    have h1 : 1 ≤ w y u := by omega
    have hwu' : w u y = 1 := by rw [hw u y]; exact hwu
    have h2 : 1 ≤ w u y := by omega
    obtain ⟨hunot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdy : deg w A y = us.length + 1 := by
      rw [deg_eq_length hnd hN hO, List.length_cons]
    rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
    have d1 := dsum_dec (w := w) hy hu hyu h1 h2
    have d2 := dsum_move (w := w) hy hu hyu
    have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
    have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨huy, hu⟩
    have hfil : ((A.erase y).erase u).filter (fun b => b ∉ us) =
        (A.erase y).filter (fun b => b ∉ u :: us) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
      tauto
    have hin : ∀ x ∈ us, x ∈ (A.erase y).erase u := by
      intro x hx
      have hx' := hN x (List.mem_cons_of_mem _ hx)
      exact Finset.mem_erase.mpr ⟨fun h => hunot (by rw [← h]; exact hx),
        Finset.mem_erase.mpr ⟨hx'.2.1, hx'.1⟩⟩
    have hsplit : restDegs w A y u = ↑(us.map (deg w A)) +
        ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
      unfold restDegs
      rw [map_split ((A.erase y).erase u) us hnd' hin (deg w A), hfil]
    have hmv : degs (move w y u) (A.erase y) =
        ↑((deg w A u + (us.map (deg w A)).length + 1 - 2) :: us.map (deg w A)) +
          ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
      rw [degs_move hy hu hyu, hsplit, hdy, hwu, hwu', ← Multiset.cons_coe, Multiset.cons_add,
        List.length_map]
      congr 1
    have hmoveMeas : (A.erase y).card + dsum (move w y u) (A.erase y) ≤ n := by omega
    have hdecrow : ∀ b ∈ A, b ≠ y → b ∉ us → dec w y u y b = 0 := by
      intro b hb hby hbn
      by_cases hbu : b = u
      · rw [hbu, dec_self, hwu]
      · rw [dec_row hyu hbu]
        refine hO b hb hby ?_
        simp only [List.mem_cons, not_or]
        exact ⟨hbu, hbn⟩
    rw [List.map_cons, mods_cons] at hP
    by_cases hus : us = []
    · subst hus
      have hP' : SB V n (↑((deg w A u + (([] : List V).map (deg w A)).length + 1 - 2) ::
          ([] : List V).map (deg w A)) +
          ((A.erase y).filter (fun b => b ∉ [u])).val.map (deg w A)) t := hP
      have hdec0 : tau (dec w y u) A u = 0 :=
        tau_eq_zero_of_isolated hy hyu (fun b hb hby => hdecrow b hb hby (by simp))
      rw [hdec0, zero_add]
      refine hP' (move w y u) (A.erase y) u (move_symm hw y u) ?_ huE hmoveMeas hmv
      intro a ha b hb hab
      have haA := Finset.mem_of_mem_erase ha
      have hbA := Finset.mem_of_mem_erase hb
      have hay := Finset.ne_of_mem_erase ha
      have hby := Finset.ne_of_mem_erase hb
      unfold move
      by_cases hau : a = u
      · have hbu : b ≠ u := fun h => hab (by rw [hau, h])
        rw [if_pos hau, hO b hbA hby (by simp [hbu]), add_zero]
        exact hs u hu b hbA (Ne.symm hbu)
      · by_cases hbu : b = u
        · rw [if_neg hau, if_pos hbu, hw a y, hO a haA hay (by simp [hau]), add_zero]
          exact hs a haA u hu hau
        · rw [if_neg hau, if_neg hbu]
          exact hs a haA b hbA hab
    · have hmne : (mods (us.map (deg w A))).map (fun m => (deg w A u - 1) :: m) ≠ [] := by
        intro h
        have h' := List.map_eq_nil_iff.mp h
        exact mods_ne (by simpa using hus) h'
      rw [PiecesLe_cons _ hmne] at hP
      obtain ⟨b, r, hb, hr, hbr⟩ := hP
      have t2 : tau (move w y u) (A.erase y) u ≤ (b : ℤ) :=
        hb (move w y u) (A.erase y) u (move_symm hw y u) huE hmoveMeas hmv
      rw [PiecesLe_map_cons] at hr
      have hdegeq : us.map (deg (dec w y u) A) = us.map (deg w A) := by
        refine List.map_congr_left ?_
        intro x hx
        have hx' := hN x (List.mem_cons_of_mem _ hx)
        exact deg_dec_of_ne hx'.2.1 (fun h => hunot (by rw [← h]; exact hx))
      have hO' : ((A.erase y).filter (fun b => b ∉ us)).val.map (deg (dec w y u) A) =
          (deg w A u - 1) ::ₘ ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
        have hmem : u ∈ (A.erase y).filter (fun b => b ∉ us) :=
          Finset.mem_filter.mpr ⟨huE, hunot⟩
        have hfe : ((A.erase y).filter (fun b => b ∉ us)).erase u =
            (A.erase y).filter (fun b => b ∉ u :: us) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
          tauto
        rw [val_split hmem, Multiset.map_cons, hfe]
        have e1 : deg (dec w y u) A u = deg w A u - 1 := by
          have := deg_dec_self (w := w) (A := A) hy (Ne.symm hyu) h2
          rw [dec_comm]
          omega
        rw [e1]
        congr 1
        refine Multiset.map_congr rfl ?_
        intro a ha
        have ha' := Finset.mem_filter.mp (Finset.mem_val.mp ha)
        have hau : a ≠ u := fun h => ha'.2 (by rw [h]; exact List.mem_cons_self)
        exact deg_dec_of_ne (Finset.ne_of_mem_erase ha'.1) hau
      have t1 : tau (dec w y u) A u ≤ (r : ℤ) := by
        refine ih (dec w y u) A y u r (dec_symm hw y u)
          (fun a ha b hb hab => le_trans (dec_le w y u a b) (hs a ha b hb hab)) hy hu hnd' hus
          ?_ hdecrow (by omega) ?_
        · intro x hx
          have hx' := hN x (List.mem_cons_of_mem _ hx)
          have hxu : x ≠ u := fun h => hunot (by rw [← h]; exact hx)
          exact ⟨hx'.1, hx'.2.1, by rw [dec_row hyu hxu]; exact hx'.2.2⟩
        · rw [hO', hdegeq]
          exact hr
      have hbr' : ((b : ℤ) + (r : ℤ)) ≤ (t : ℤ) := by exact_mod_cast hbr
      linarith

theorem sPart {T : Tab} {n : ℕ} (hG : Good V T n) {δ : ℕ} {rest : List ℕ} {s : ℕ} (hδ : δ ≠ 0)
    (h : checkS T (δ :: rest) s = true) : SB V (n + 1) (↑(δ :: rest)) s := by
  intro w A g hw hs hg hm hd
  have h' : (bif Nat.beq δ 0 then true
      else bif Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) then true
      else (subsD none rest δ).all (fun as =>
        leO (sumPieces T (diffL rest as) (mods as.reverse)) s)) = true := h
  rw [beq_false_of_ne hδ] at h'
  have hcard : A.card = rest.length + 1 := card_of_degs hd
  cases hc : Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) with
  | true =>
    exfalso
    have hle : rest.length + 1 ≤ maxL (δ :: rest) := Nat.le_of_ble_eq_true hc
    have hmem : maxL (δ :: rest) ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr (maxL_mem _ (List.cons_ne_nil _ _))
    obtain ⟨a, ha, hda⟩ := mem_degs.mp hmem
    have := simple_deg_lt hs ha
    omega
  | false =>
    rw [hc] at h'
    have hall : ∀ as ∈ subsD none rest δ,
        leO (sumPieces T (diffL rest as) (mods as.reverse)) s = true :=
      fun as has => List.all_eq_true.mp h' as has
    have hmem : δ ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
    have hrest : (A.erase y).val.map (deg w A) = ↑rest := by
      have h0 := degs_cons (w := w) hy
      rw [hd, hdy, ← Multiset.cons_coe] at h0
      exact ((Multiset.cons_inj_right δ).mp h0).symm
    obtain ⟨N, hNdef⟩ : ∃ N : Finset V, N = (A.erase y).filter (fun u => w y u ≠ 0) := ⟨_, rfl⟩
    have hsub : (↑(N.toList.map (deg w A)) : Multiset ℕ) ≤ ↑rest := by
      rw [← hrest, ← Multiset.map_coe, Finset.coe_toList, hNdef, Finset.filter_val]
      exact Multiset.map_le_map (Multiset.filter_le _ _)
    obtain ⟨l, hl, hlsub⟩ := Multiset.coe_le.mp hsub
    obtain ⟨us, hus, husmap⟩ := exists_perm_map (deg w A) l N.toList hl.symm
    have hnd : us.Nodup := hus.nodup_iff.mpr N.nodup_toList
    have hmemN : ∀ u, u ∈ us ↔ (u ∈ A.erase y ∧ w y u ≠ 0) := by
      intro u
      rw [hus.mem_iff, Finset.mem_toList, hNdef, Finset.mem_filter]
    have hN : ∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1 := by
      intro u hu
      obtain ⟨huE, hne⟩ := (hmemN u).mp hu
      have huA := Finset.mem_of_mem_erase huE
      have huy := Finset.ne_of_mem_erase huE
      have := hs y hy u huA (Ne.symm huy)
      exact ⟨huA, huy, by omega⟩
    have hO : ∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0 := by
      intro b hb hby hbn
      by_contra hne
      exact hbn ((hmemN b).mpr ⟨Finset.mem_erase.mpr ⟨hby, hb⟩, hne⟩)
    have hlen : us.length = δ := by rw [← hdy, deg_eq_length hnd hN hO]
    have has : l ∈ subsD none rest δ :=
      subsD_complete rest none δ l hlsub (by rw [← husmap, List.length_map, hlen])
        (fun x hx => by cases hx)
    obtain ⟨t, hsp, hts⟩ := leO_true (hall l has)
    have hne : us ≠ [] := by
      intro h0
      rw [h0] at hlen
      exact hδ hlen.symm
    have hP := pieces_of_sum hG (diffL rest l) (mods l.reverse) t hsp
    have hin : ∀ u ∈ us, u ∈ A.erase y := fun u hu => ((hmemN u).mp hu).1
    have e1 : l.reverse = us.reverse.map (deg w A) := by rw [← husmap, List.map_reverse]
    have e2 : (↑(diffL rest l) : Multiset ℕ) =
        ((A.erase y).filter (fun b => b ∉ us.reverse)).val.map (deg w A) := by
      have hfr : (A.erase y).filter (fun b => b ∉ us.reverse) =
          (A.erase y).filter (fun b => b ∉ us) := by
        ext b
        simp only [Finset.mem_filter, List.mem_reverse]
      rw [diffL_coe, ← hrest, map_split (A.erase y) us hnd hin (deg w A), husmap,
        add_tsub_cancel_left, hfr]
    rw [e1, e2] at hP
    have hfin := star n us.reverse w A y g t hw hs hy hg (List.nodup_reverse.mpr hnd)
      (by simpa using hne) (fun u hu => hN u (List.mem_reverse.mp hu))
      (fun b hb hby hbn => hO b hb hby (fun h => hbn (List.mem_reverse.mpr h))) hm hP
    have hts' : (t : ℤ) ≤ (s : ℤ) := by exact_mod_cast hts
    linarith

theorem pPart {T : Tab} {n : ℕ} (hG : Good V T n) {d : List ℕ} {p : ℕ}
    (h : checkP T d p = true) : ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w →
    ¬ Simple w A → g ∈ A → A.card + dsum w A ≤ n + 1 → degs w A = ↑d → tau w A g ≤ (p : ℤ) := by
  intro w A g hw hns hg hm hd
  have h' : (bif Nat.blt (sumN d) (Nat.mul 2 (maxL d)) then true
      else (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
        bif Nat.blt e1 e2 then true else
        (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
          leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
            (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2))))
            p)))) = true := h
  have hdne : d ≠ [] := by
    intro h0
    have h1 := card_of_degs hd
    rw [h0] at h1
    have h2 : A.card = 0 := h1
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  cases hc : Nat.blt (sumN d) (Nat.mul 2 (maxL d)) with
  | true =>
    exfalso
    have hlt : sumN d < 2 * maxL d := blt_true hc
    have hmem : maxL d ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr (maxL_mem d hdne)
    obtain ⟨a, ha, hda⟩ := mem_degs.mp hmem
    have h2 := two_deg_le_dsum hw ha
    have hsum : dsum w A = sumN d := by
      rw [← degs_sum, hd, sumN_eq, Multiset.sum_coe]
    omega
  | false =>
    rw [hc] at h'
    have hall : (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
        bif Nat.blt e1 e2 then true else
        (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
          leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
            (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2))))
            p))) = true := h'
    have hns' : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b := by
      by_contra hcon
      apply hns
      intro a ha b hb hab
      by_contra hgt
      exact hcon ⟨a, ha, b, hb, hab, by omega⟩
    obtain ⟨a0, ha0, b0, hb0, hab0, hgt0⟩ := hns'
    obtain ⟨a, ha, b, hb, hab, hgt, hdeg⟩ : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b ∧
        deg w A b ≤ deg w A a := by
      rcases le_total (deg w A b0) (deg w A a0) with hh | hh
      · exact ⟨a0, ha0, b0, hb0, hab0, hgt0, hh⟩
      · exact ⟨b0, hb0, a0, ha0, Ne.symm hab0, by rw [hw b0 a0]; exact hgt0, hh⟩
    have hsplit := degs_split (w := w) ha hb hab
    have hwba : w b a = w a b := hw b a
    have he1 : deg w A a ∈ dd d := by
      refine mem_dd d _ ?_
      have : deg w A a ∈ degs w A := mem_degs.mpr ⟨a, ha, rfl⟩
      rw [hd] at this
      exact Multiset.mem_coe.mp this
    have hE1 : (↑(erase1 d (deg w A a)) : Multiset ℕ) = deg w A b ::ₘ restDegs w A a b := by
      rw [erase1_coe, ← hd, hsplit, Multiset.erase_cons_head]
    have he2 : deg w A b ∈ dd (erase1 d (deg w A a)) := by
      refine mem_dd _ _ (Multiset.mem_coe.mp ?_)
      rw [hE1]
      exact Multiset.mem_cons_self _ _
    have hR : (↑(erase1 (erase1 d (deg w A a)) (deg w A b)) : Multiset ℕ) = restDegs w A a b := by
      rw [erase1_coe, hE1, Multiset.erase_cons_head]
    have hmu1 : w a b ≤ deg w A b := by
      rw [← hwba]
      exact le_deg ha (Ne.symm hab)
    have hmu2 : w a b ≤ deg w A a := le_deg hb hab
    have h1 := List.all_eq_true.mp hall _ he1
    have h2 := List.all_eq_true.mp h1 _ he2
    have hblt : Nat.blt (deg w A a) (deg w A b) = false := by
      cases hb' : Nat.blt (deg w A a) (deg w A b) with
      | false => rfl
      | true =>
        have := blt_true hb'
        omega
    rw [hblt] at h2
    have h2' : (List.range' 2 (deg w A b - 1)).all (fun mu =>
        leO (addO (getM T (ins (Nat.sub (deg w A a) 1) (ins (Nat.sub (deg w A b) 1)
            (erase1 (erase1 d (deg w A a)) (deg w A b)))))
          (getM T (ins (Nat.sub (Nat.add (deg w A a) (deg w A b)) (Nat.mul 2 mu))
            (erase1 (erase1 d (deg w A a)) (deg w A b))))) p) = true := h2
    have hmem : w a b ∈ List.range' 2 (deg w A b - 1) :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have h3 := List.all_eq_true.mp h2' _ hmem
    obtain ⟨t, hadd, htp⟩ := leO_true h3
    obtain ⟨x, z, hx, hz, hxz⟩ := addO_some hadd
    have w1 : 1 ≤ w a b := by omega
    have w2 : 1 ≤ w b a := by omega
    rw [tau_ground hw hg hb, tau_dc ha hb hab w1]
    have d1 := dsum_dec (w := w) ha hb hab w1 w2
    have d2 := dsum_move (w := w) ha hb hab
    have c1 : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one ha
    have t1 : tau (dec w a b) A b ≤ (x : ℤ) := by
      refine (hG _ _).1 hx (dec w a b) A b (dec_symm hw a b) hb (by omega) ?_
      rw [degs_dec ha hb hab w1 w2, ins_coe, ins_coe, hR]
      rfl
    have t2 : tau (move w a b) (A.erase a) b ≤ (z : ℤ) := by
      refine (hG _ _).1 hz (move w a b) (A.erase a) b (move_symm hw a b)
        (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩) (by omega) ?_
      rw [degs_move ha hb hab, ins_coe, hR]
      congr 1
      show deg w A b + deg w A a - w b a - w a b = deg w A a + deg w A b - 2 * w a b
      omega
    have hxz' : ((x : ℤ) + (z : ℤ)) ≤ (p : ℤ) := by
      have : x + z ≤ p := by omega
      exact_mod_cast this
    linarith

theorem entry_sound {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) {n : ℕ} (hG : Good V T n) {a b' : ℕ} {l : List ℕ}
    {sp : ℕ × ℕ} (hf : T.find (a :: b' :: l) = some sp) (ha : a ≠ 0) :
    SB V (n + 1) ↑(a :: b' :: l) sp.1 ∧
    (sp.2 ≠ 0 → ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → ¬ Simple w A → g ∈ A →
      A.card + dsum w A ≤ n + 1 → degs w A = ↑(a :: b' :: l) →
      tau w A g ≤ ((Nat.pred sp.2 : ℕ) : ℤ)) := by
  obtain ⟨o, hchk⟩ := find_spec (chkE T O) T _ sp hf hT
  have hchk' : ((bif o then O.any (fun e => beqL e.1 (a :: b' :: l) && Nat.beq e.2 sp.1)
      else checkS T (a :: b' :: l) sp.1) &&
      (bif Nat.beq sp.2 0 then true else checkP T (a :: b' :: l) (Nat.pred sp.2))) = true := hchk
  rw [Bool.and_eq_true] at hchk'
  obtain ⟨hA, hB⟩ := hchk'
  constructor
  · cases o with
    | true =>
      have hA' : O.any (fun e => beqL e.1 (a :: b' :: l) && Nat.beq e.2 sp.1) = true := hA
      obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hA'
      rw [Bool.and_eq_true] at hbe
      have e1 := beqL_eq _ _ hbe.1
      have e2 := Nat.eq_of_beq_eq_true hbe.2
      rw [← e1, ← e2]
      exact hO e he (n + 1)
    | false =>
      have hA' : checkS T (a :: b' :: l) sp.1 = true := hA
      exact sPart hG ha hA'
  · intro hp
    rw [beq_false_of_ne hp] at hB
    have hB' : checkP T (a :: b' :: l) (Nat.pred sp.2) = true := hB
    exact pPart hG hB'

theorem good_step {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) {n : ℕ} (hG : Good V T n) : Good V T (n + 1) := by
  intro d b
  constructor
  · intro h w A g hw hg hm hd
    have hcard := card_of_degs hd
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rcases d with _ | ⟨a, _ | ⟨b', l⟩⟩
    · have hc0 : A.card = 0 := hcard
      omega
    · have hb : 1 = b := Option.some.inj h
      rw [tau_card_one w hg (by simpa using hcard), ← hb]
      simp
    · have h' : (bif Nat.beq a 0 then some 0
          else pickM (T.find (a :: b' :: l))) = some b := h
      have hc2 : 2 ≤ A.card := by
        rw [hcard]
        simp
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h'
        have hb : 0 = b := Option.some.inj h'
        have ha0 := Nat.eq_of_beq_eq_true ha
        have hmem : a ∈ degs w A := by
          rw [hd]
          exact Multiset.mem_coe.mpr List.mem_cons_self
        obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
        rw [tau_deg_zero hw hy (by rw [hdy, ha0]) hg hc2, ← hb]
        simp
      | false =>
        rw [ha] at h'
        have ha0 := Nat.ne_of_beq_eq_false ha
        cases hf : T.find (a :: b' :: l) with
        | none =>
          rw [hf] at h'
          have h'' : (none : Option ℕ) = some b := h'
          cases h''
        | some sp =>
          rw [hf] at h'
          have h'' : (bif Nat.beq sp.2 0 then none
              else some (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1)) =
              some b := h'
          obtain ⟨hS, hP⟩ := entry_sound hT hO hG hf ha0
          cases hp : Nat.beq sp.2 0 with
          | true =>
            rw [hp] at h''
            have h3 : (none : Option ℕ) = some b := h''
            cases h3
          | false =>
            rw [hp] at h''
            have hp0 := Nat.ne_of_beq_eq_false hp
            have hb : (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1) = b :=
              Option.some.inj h''
            have hmax : sp.1 ≤ b ∧ Nat.pred sp.2 ≤ b := by
              cases hc : Nat.ble sp.1 (Nat.pred sp.2) with
              | true =>
                rw [hc] at hb
                have h4 : sp.1 ≤ Nat.pred sp.2 := Nat.le_of_ble_eq_true hc
                have h5 : Nat.pred sp.2 = b := hb
                omega
              | false =>
                rw [hc] at hb
                have h4 := ble_false hc
                have h5 : sp.1 = b := hb
                omega
            by_cases hs : Simple w A
            · have h6 := hS w A g hw hs hg hm hd
              have h7 : (sp.1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hmax.1
              linarith
            · have h6 := hP hp0 w A g hw hs hg hm hd
              have h7 : ((Nat.pred sp.2 : ℕ) : ℤ) ≤ (b : ℤ) := by exact_mod_cast hmax.2
              linarith
  · intro h w A g hw hs hg hm hd
    have hcard := card_of_degs hd
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rcases d with _ | ⟨a, _ | ⟨b', l⟩⟩
    · have hc0 : A.card = 0 := hcard
      omega
    · have hb : 1 = b := Option.some.inj h
      rw [tau_card_one w hg (by simpa using hcard), ← hb]
      simp
    · have h' : (bif Nat.beq a 0 then some 0
          else bif Nat.ble (Nat.add l.length 2) (maxL (a :: b' :: l)) then some 0
          else pickS (T.find (a :: b' :: l))) = some b := h
      have hc2 : 2 ≤ A.card := by
        rw [hcard]
        simp
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h'
        have hb : 0 = b := Option.some.inj h'
        have ha0 := Nat.eq_of_beq_eq_true ha
        have hmem : a ∈ degs w A := by
          rw [hd]
          exact Multiset.mem_coe.mpr List.mem_cons_self
        obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
        rw [tau_deg_zero hw hy (by rw [hdy, ha0]) hg hc2, ← hb]
        simp
      | false =>
        rw [ha] at h'
        have ha0 := Nat.ne_of_beq_eq_false ha
        cases hc : Nat.ble (Nat.add l.length 2) (maxL (a :: b' :: l)) with
        | true =>
          exfalso
          have hle : l.length + 2 ≤ maxL (a :: b' :: l) := Nat.le_of_ble_eq_true hc
          have hmem : maxL (a :: b' :: l) ∈ degs w A := by
            rw [hd]
            exact Multiset.mem_coe.mpr (maxL_mem _ (List.cons_ne_nil _ _))
          obtain ⟨x, hx, hdx⟩ := mem_degs.mp hmem
          have := simple_deg_lt hs hx
          simp at hcard
          omega
        | false =>
          rw [hc] at h'
          cases hf : T.find (a :: b' :: l) with
          | none =>
            rw [hf] at h'
            have h'' : (none : Option ℕ) = some b := h'
            cases h''
          | some sp =>
            rw [hf] at h'
            have hb : sp.1 = b := Option.some.inj h'
            obtain ⟨hS, _⟩ := entry_sound hT hO hG hf ha0
            rw [← hb]
            exact hS w A g hw hs hg hm hd

theorem good {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) : ∀ n, Good V T n
  | 0 => by
    intro d b
    constructor
    · intro _ w A g _ hg hm _
      have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
      omega
    · intro _ w A g _ _ hg hm _
      have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
      omega
  | n + 1 => good_step hT hO (good hT hO n)

end DP

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

def UB (V : Type*) [Fintype V] [DecidableEq V] (U : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A → ∀ k, k ≤ m → dsum w A = 2 * k →
    tau w A g ≤ (U m : ℤ)

theorem not_simple {w : V → V → ℕ} {A : Finset V} (hns : ¬ Simple w A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b := by
  by_contra hcon
  apply hns
  intro a ha b hb hab
  by_contra hgt
  exact hcon ⟨a, ha, b, hb, hab, by omega⟩

theorem tau_deg_one {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V} (hy : y ∈ A)
    (hd : deg w A y = 1) (hg : g ∈ A) :
    ∃ u ∈ A, u ≠ y ∧ tau w A g = tau (move w y u) (A.erase y) u ∧
      dsum (move w y u) (A.erase y) + 2 = dsum w A ∧ Symm (move w y u) ∧ u ∈ A.erase y := by
  have hne : ∑ c ∈ A.erase y, w y c ≠ 0 := by
    have : deg w A y = ∑ c ∈ A.erase y, w y c := rfl
    omega
  obtain ⟨u, huE, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu := Finset.mem_of_mem_erase huE
  have huy := Finset.ne_of_mem_erase huE
  have hyu : y ≠ u := Ne.symm huy
  have hle := le_deg (w := w) hu hyu
  have hwu1 : w y u = 1 := by omega
  have hwu2 : w u y = 1 := by rw [hw u y]; exact hwu1
  have h1 : 1 ≤ w y u := by omega
  have hdd := deg_dec_self (w := w) (A := A) hu hyu h1
  have hiso := w_zero_of_deg_zero (w := dec w y u) (A := A) (y := y) (by omega)
  refine ⟨u, hu, huy, ?_, ?_, move_symm hw y u, huE⟩
  · rw [tau_ground hw hg hu, tau_dc hy hu hyu h1, tau_eq_zero_of_isolated hy hyu hiso, zero_add]
  · have := dsum_move (w := w) hy hu hyu
    omega

theorem tau_dc_le {U : ℕ → ℕ} {m : ℕ} (h1 : UB V U (m + 1)) (h0 : UB V U m)
    {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y u g : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (hpos : 1 ≤ w y u) (hcase : deg w A y = 2 ∨ 2 ≤ w y u) (hg : g ∈ A)
    (hd : dsum w A = 2 * (m + 2)) : tau w A g ≤ ((U (m + 1) + U m : ℕ) : ℤ) := by
  have hsym : w u y = w y u := hw u y
  have hpos' : 1 ≤ w u y := by omega
  rw [tau_ground hw hg hu, tau_dc hy hu hyu hpos]
  have d1 := dsum_dec (w := w) hy hu hyu hpos hpos'
  have d2 := dsum_move (w := w) hy hu hyu
  have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  push_cast
  by_cases hmu : 2 ≤ w y u
  · have t1 := h1 (dec w y u) A u (dec_symm hw y u) hu (m + 1) le_rfl (by omega)
    have t2 := h0 (move w y u) (A.erase y) u (move_symm hw y u) huE (m + 2 - w y u) (by omega)
      (by omega)
    linarith
  · have hmu1 : w y u = 1 := by omega
    have hdy : deg w A y = 2 := by
      rcases hcase with h | h
      · exact h
      · omega
    have hdd := deg_dec_self (w := w) (A := A) hu hyu hpos
    obtain ⟨u', hu', hu'y, htau, hds, hsym', hu'E⟩ :=
      tau_deg_one (dec_symm hw y u) hy (by omega : deg (dec w y u) A y = 1) hu
    have t1 := h0 (move (dec w y u) y u') (A.erase y) u' hsym' hu'E m le_rfl (by omega)
    have t2 := h1 (move w y u) (A.erase y) u (move_symm hw y u) huE (m + 1) le_rfl (by omega)
    rw [htau]
    linarith

theorem reduce {U : ℕ → ℕ} {m : ℕ} (h1 : UB V U (m + 1)) (h0 : UB V U m) (hpos : 1 ≤ U m)
    {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g : V} (hg : g ∈ A)
    (hd : dsum w A = 2 * (m + 2)) :
    tau w A g ≤ ((U (m + 1) + U m : ℕ) : ℤ) ∨ (Simple w A ∧ ∀ a ∈ A, 3 ≤ deg w A a) := by
  by_cases hlow : ∃ y ∈ A, deg w A y ≤ 2
  · left
    obtain ⟨y, hy, hdy⟩ := hlow
    have hcases : deg w A y = 0 ∨ deg w A y = 1 ∨ deg w A y = 2 := by omega
    rcases hcases with h | h | h
    · have t := tau_le_one_of_deg_zero hw hy h hg
      have h' : ((1 : ℕ) : ℤ) ≤ ((U (m + 1) + U m : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 1 ≤ U (m + 1) + U m)
      push_cast at h'
      push_cast
      linarith
    · obtain ⟨u, hu, huy, htau, hds, hsym, huE⟩ := tau_deg_one hw hy h hg
      have t := h1 (move w y u) (A.erase y) u hsym huE (m + 1) le_rfl (by omega)
      rw [htau]
      push_cast
      have : (0 : ℤ) ≤ (U m : ℤ) := Int.natCast_nonneg _
      linarith
    · have hne : ∑ c ∈ A.erase y, w y c ≠ 0 := by
        have : deg w A y = ∑ c ∈ A.erase y, w y c := rfl
        omega
      obtain ⟨u, huE, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact tau_dc_le h1 h0 hw hy (Finset.mem_of_mem_erase huE)
        (Ne.symm (Finset.ne_of_mem_erase huE)) (by omega) (Or.inl h) hg hd
  · by_cases hs : Simple w A
    · right
      refine ⟨hs, fun a ha => ?_⟩
      by_contra hlt
      exact hlow ⟨a, ha, by omega⟩
    · left
      obtain ⟨a, ha, b, hb, hab, hgt⟩ := not_simple hs
      exact tau_dc_le h1 h0 hw ha hb hab (by omega) (Or.inr (by omega)) hg hd

theorem exists_sorted (s : Multiset ℕ) :
    ∃ d : List ℕ, (↑d : Multiset ℕ) = s ∧ d.Pairwise (· ≤ ·) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  refine ⟨insAll l [], ?_, insAll_pairwise l⟩
  rw [insAll_coe, Multiset.coe_nil, add_zero]
  rfl

theorem class_mem_parts {w : V → V → ℕ} {A : Finset V} (h3 : ∀ a ∈ A, 3 ≤ deg w A a) {M : ℕ}
    (hd : dsum w A = M) (hM : M ≤ 42) : ∃ d ∈ parts 14 3 M, degs w A = ↑d := by
  obtain ⟨d, hdc, hdp⟩ := exists_sorted (degs w A)
  have hge : ∀ x ∈ d, 3 ≤ x := by
    intro x hx
    have : x ∈ degs w A := by
      rw [← hdc]
      exact Multiset.mem_coe.mpr hx
    obtain ⟨a, ha, hda⟩ := mem_degs.mp this
    rw [← hda]
    exact h3 a ha
  have hsum : d.sum = M := by
    rw [← hd, ← degs_sum, ← hdc, Multiset.sum_coe]
  have hlen := three_len_le_sum d hge
  exact ⟨d, parts_complete 14 3 M d (by omega) (by omega) hdp hge hsum, hdc.symm⟩

theorem uOK_facts {U : List ℕ} (h : uOK U = true) :
    1 ≤ U.getD 0 0 ∧ (∀ m, m + 1 < U.length → U.getD m 0 ≤ U.getD (m + 1) 0) ∧
      (∀ m, m + 2 < U.length → U.getD m 0 + U.getD (m + 1) 0 ≤ U.getD (m + 2) 0) := by
  have h' : (Nat.ble 1 (U.getD 0 0) &&
      (List.range (U.length - 1)).all (fun m => Nat.ble (U.getD m 0) (U.getD (m + 1) 0)) &&
      (List.range (U.length - 2)).all (fun m =>
        Nat.ble (Nat.add (U.getD m 0) (U.getD (m + 1) 0)) (U.getD (m + 2) 0))) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨Nat.le_of_ble_eq_true h1, ?_, ?_⟩
  · intro m hm
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h2 m (List.mem_range.mpr (by omega)))
  · intro m hm
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h3 m (List.mem_range.mpr (by omega)))

theorem u_mono {U : List ℕ} (hmono : ∀ m, m + 1 < U.length → U.getD m 0 ≤ U.getD (m + 1) 0) :
    ∀ k j, j ≤ k → k < U.length → U.getD j 0 ≤ U.getD k 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj _
    have : j = 0 := by omega
    rw [this]
  | succ k ih =>
    intro j hj hk
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact le_trans (ih j (by omega) (by omega)) (hmono k hk)
    · have : j = k + 1 := by omega
      rw [this]

theorem ub_all {T : Tab} {U : List ℕ} (hG : ∀ n, Good V T n) (hU : uOK U = true)
    (hco : ∀ m, m < U.length → coarseOK T m (U.getD m 0) = true) (hlen : U.length ≤ 21) :
    ∀ m, m < U.length → UB V (fun k => U.getD k 0) m := by
  obtain ⟨hpos0, hmono, hadd⟩ := uOK_facts hU
  have hm' := u_mono hmono
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm w A g hw hg k hk hd
    show tau w A g ≤ ((U.getD m 0 : ℕ) : ℤ)
    rcases Nat.lt_or_ge k m with hlt | hge
    · have t : tau w A g ≤ ((U.getD k 0 : ℕ) : ℤ) := ih k hlt (by omega) w A g hw hg k le_rfl hd
      have : ((U.getD k 0 : ℕ) : ℤ) ≤ ((U.getD m 0 : ℕ) : ℤ) := by
        exact_mod_cast hm' m k hk hm
      exact le_trans t this
    · have hkm : k = m := by omega
      rw [hkm] at hd
      have hposm : 1 ≤ U.getD m 0 := le_trans hpos0 (hm' m 0 (Nat.zero_le _) hm)
      have hsimple : Simple w A → (∀ a ∈ A, 3 ≤ deg w A a) →
          tau w A g ≤ ((U.getD m 0 : ℕ) : ℤ) := by
        intro hs h3
        obtain ⟨d, hdmem, hdd⟩ := class_mem_parts h3 hd (by omega)
        have hc0 : (parts 14 3 (2 * m)).all (fun d => leO (getS T d) (U.getD m 0)) = true :=
          hco m hm
        have hc : leO (getS T d) (U.getD m 0) = true := List.all_eq_true.mp hc0 d hdmem
        obtain ⟨s, hs', hsu⟩ := leO_true hc
        have t := (hG (A.card + dsum w A) d s).2 hs' w A g hw hs hg le_rfl hdd
        have : (s : ℤ) ≤ ((U.getD m 0 : ℕ) : ℤ) := by exact_mod_cast hsu
        exact le_trans t this
      rcases m with _ | _ | m
      · have h2 := two_deg_le_dsum hw hg
        have t := tau_le_one_of_deg_zero hw hg (by omega : deg w A g = 0) hg
        have : ((1 : ℕ) : ℤ) ≤ ((U.getD 0 0 : ℕ) : ℤ) := by exact_mod_cast hposm
        push_cast at this
        linarith
      · have h2 := two_deg_le_dsum hw hg
        have hcases : deg w A g = 0 ∨ deg w A g = 1 := by omega
        have h10 : ((U.getD 0 0 : ℕ) : ℤ) ≤ ((U.getD 1 0 : ℕ) : ℤ) := by
          exact_mod_cast hm' 1 0 (by omega) hm
        rcases hcases with h | h
        · have t := tau_le_one_of_deg_zero hw hg h hg
          have : ((1 : ℕ) : ℤ) ≤ ((U.getD 1 0 : ℕ) : ℤ) := by exact_mod_cast hposm
          push_cast at this
          linarith
        · obtain ⟨u, hu, huy, htau, hds, hsym, huE⟩ := tau_deg_one hw hg h hg
          have t : tau (move w g u) (A.erase g) u ≤ ((U.getD 0 0 : ℕ) : ℤ) :=
            ih 0 (by omega) (by omega) (move w g u) (A.erase g) u hsym huE 0 le_rfl (by omega)
          rw [htau]
          linarith
      · have hA : UB V (fun k => U.getD k 0) (m + 1) := ih (m + 1) (by omega) (by omega)
        have hB : UB V (fun k => U.getD k 0) m := ih m (by omega) (by omega)
        have hposB : 1 ≤ U.getD m 0 := le_trans hpos0 (hm' m 0 (Nat.zero_le _) (by omega))
        have r : tau w A g ≤ ((U.getD (m + 1) 0 + U.getD m 0 : ℕ) : ℤ) ∨
            (Simple w A ∧ ∀ a ∈ A, 3 ≤ deg w A a) := reduce hA hB hposB hw hg hd
        rcases r with r | ⟨hs, h3⟩
        · have hadd' := hadd m hm
          have : ((U.getD (m + 1) 0 + U.getD m 0 : ℕ) : ℤ) ≤ ((U.getD (m + 2) 0 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : U.getD (m + 1) 0 + U.getD m 0 ≤ U.getD (m + 2) 0)
          exact le_trans r this
        · exact hsimple hs h3

theorem top {T : Tab} {U : ℕ → ℕ} {m t : ℕ} {tops : List (List ℕ)} (hG : ∀ n, Good V T n)
    (h1 : UB V U (m + 1)) (h0 : UB V U m) (hpos : 1 ≤ U m) (hlt : U (m + 1) + U m < t)
    (htop : topOK T (m + 2) t tops = true) (hm : m + 2 ≤ 21) {w : V → V → ℕ} (hw : Symm w)
    {A : Finset V} {g : V} (hg : g ∈ A) (hd : dsum w A = 2 * (m + 2)) :
    tau w A g < (t : ℤ) ∨ (Simple w A ∧ ∃ d ∈ tops, degs w A = ↑d) := by
  rcases reduce h1 h0 hpos hw hg hd with h | ⟨hs, h3⟩
  · left
    have : ((U (m + 1) + U m : ℕ) : ℤ) < (t : ℤ) := by exact_mod_cast hlt
    linarith
  · obtain ⟨d, hdmem, hdd⟩ := class_mem_parts h3 hd (by omega)
    have htop' : (parts 14 3 (2 * (m + 2))).all
        (fun d => tops.any (fun e => beqL e d) || ltO (getS T d) t) = true := htop
    have hc : (tops.any (fun e => beqL e d) || ltO (getS T d) t) = true :=
      List.all_eq_true.mp htop' d hdmem
    rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · right
      obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hc
      have := beqL_eq _ _ hbe
      exact ⟨hs, e, he, by rw [this]; exact hdd⟩
    · left
      obtain ⟨s, hs', hst⟩ := ltO_true hc
      have t' := (hG (A.card + dsum w A) d s).2 hs' w A g hw hs hg le_rfl hdd
      have : (s : ℤ) < (t : ℤ) := by exact_mod_cast hst
      linarith

end DP

end A340708F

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

namespace A340708F.DP.Gen
open Tab
def t0 : Tab := (n 4194337 (n 1 (n 4194337 (n 1 (s 4194337 (s 4194339 (l 4194341))) (n 4194338 (s 4194338 (l 4194340)) (n 3 (s 4194339 (l 4194341)) (n 4194340 (l 4194340) (s 4194342 (l 4194344)))))) (n 2 (n 2 (s 4194339 (l 4194341)) (n 4194339 (l 4194340) (s 4194341 (l 4194343)))) (n 4194339 (n 3 (s 4194339 (l 4194341)) (n 4194340 (l 4194340) (s 4194342 (l 4194408)))) (n 4 (s 4194341 (l 4194407)) (n 4194341 (l 4194406) (s 4194343 (s 4194409 (l 4194347)))))))) (n 4194338 (n 4194338 (n 4194338 (s 4194338 (l 4194340)) (n 3 (s 4194339 (l 4194341)) (n 4194340 (l 4194340) (s 4194342 (l 4194408))))) (n 3 (n 4194339 (l 4194340) (s 4194341 (l 4194407))) (n 4194340 (s 4194340 (l 4194406)) (n 5 (l 4194405) (s 4194342 (s 4194408 (l 12582954))))))) (n 3 (n 4194339 (n 3 (s 4194339 (l 4194405)) (n 4194340 (l 4194404) (s 4194406 (l 12583144)))) (n 4 (s 4194405 (l 12583143)) (n 4194341 (l 12583142) (s 4194407 (s 12582953 (l 16777259)))))) (n 4194340 (n 4194340 (s 4194404 (l 12583142)) (n 5 (l 12583141) (s 4194406 (s 12582952 (l 16777258))))) (n 5 (s 4194405 (s 12582951 (l 16777257))) (n 4194342 (s 12582950 (l 16777256)) (n 7 (l 16777255) (s 4194408 (l 4194346))))))))) (n 2 (n 2 (n 2 (n 2 (s 4194339 (l 4194341)) (n 4194339 (l 4194340) (s 4194341 (l 4194407)))) (n 4194339 (n 3 (s 4194339 (l 4194405)) (n 4194340 (l 4194404) (s 4194406 (l 12583208)))) (n 4 (s 4194405 (l 12583207)) (n 4194341 (l 12583206) (s 4194407 (s 12583145 (l 20971563))))))) (n 4194339 (n 3 (n 4194339 (l 4194404) (s 4194405 (l 12583207))) (n 4194340 (s 4194404 (l 12583206)) (n 5 (l 12583205) (s 4194406 (s 12583144 (l 25165866)))))) (n 4 (n 4 (l 12583205) (s 4194405 (s 12583143 (l 25165865)))) (n 4194341 (s 12583142 (l 25165864)) (n 6 (l 25165863) (s 4194407 (s 12582953 (l 4194347)))))))) (n 4194339 (n 3 (n 4194339 (n 3 (s 4194403 (l 12583269)) (n 4194404 (l 12583268) (s 12583206 (l 33554984)))) (n 4 (s 12583205 (l 33554983)) (n 4194405 (l 33554982) (s 12583143 (s 25165865 (l 37748779)))))) (n 4194340 (n 4194404 (s 12583204 (l 33554982)) (n 5 (l 33554981) (s 12583142 (s 25165864 (l 37748778))))) (n 5 (s 12583141 (s 25165863 (l 37748777))) (n 4194406 (s 25165862 (l 37748776)) (n 7 (l 37748775) (s 12582952 (l 16777258))))))) (n 4 (n 4 (n 4 (l 33554981) (s 12583141 (s 25165863 (l 37748777)))) (n 4194405 (s 25165862 (l 37748776)) (n 6 (l 37748775) (s 12582951 (l 16777257))))) (n 4194341 (n 5 (s 25165861 (l 37748775)) (n 12582950 (l 37748774) (s 16777256 (l 20971562)))) (n 6 (s 16777255 (l 20971561)) (n 4194407 (s 20971560 (l 25165866)) (n 8 (l 25165865) (s 4194345 (s 4194347 (l 4194349)))))))))))
def t1 : Tab := (n 4194338 (n 4194338 (n 4194338 (n 4194338 (n 4194338 (s 4194338 (l 4194340)) (n 3 (s 4194339 (l 4194405)) (n 4194340 (l 4194404) (s 4194406 (l 12583272))))) (n 3 (n 4194339 (l 4194404) (s 4194405 (l 12583271))) (n 4194340 (s 4194404 (l 12583270)) (n 5 (l 12583269) (s 4194406 (s 12583208 (l 29360170))))))) (n 3 (n 4194339 (n 3 (s 4194403 (l 12583333)) (n 4194404 (l 12583332) (s 12583270 (l 41943848)))) (n 4 (s 12583269 (l 41943847)) (n 4194405 (l 41943846) (s 12583207 (s 33554985 (l 46137387)))))) (n 4194340 (n 4194404 (s 12583268 (l 41943846)) (n 5 (l 41943845) (s 12583206 (s 33554984 (l 54525994))))) (n 5 (s 12583205 (s 33554983 (l 54525993))) (n 4194406 (s 33554982 (l 54525992)) (n 7 (l 54525991) (s 12583144 (l 20971562)))))))) (n 3 (n 4194339 (n 3 (n 4194403 (l 12583332) (s 12583269 (l 41943847))) (n 4194404 (s 12583268 (l 41943846)) (n 5 (l 41943845) (s 12583206 (s 33554984 (l 58720298)))))) (n 4 (n 4 (l 41943845) (s 12583205 (s 33554983 (l 58720297)))) (n 4194405 (s 33554982 (l 58720296)) (n 6 (l 58720295) (s 12583143 (s 25165865 (l 29360171))))))) (n 4194340 (n 4194404 (n 12583204 (l 41943844) (s 33554982 (l 58720296))) (n 5 (s 33554981 (l 58720295)) (n 12583142 (l 58720294) (s 25165864 (l 33554474))))) (n 5 (n 12583141 (l 58720294) (s 25165863 (l 33554473))) (n 4194406 (s 25165862 (s 33554472 (l 41943082))) (n 7 (s 33554471 (l 41943081)) (n 12582952 (l 41943080) (s 4194346 (l 4194348))))))))) (n 3 (n 4194339 (n 3 (n 4194403 (n 3 (s 12583331 (l 50332773)) (n 12583268 (l 50332772) (s 41943846 (l 88081960)))) (n 4 (s 41943845 (l 88081959)) (n 12583205 (l 88081958) (s 33554983 (s 58721321 (l 92274731)))))) (n 4194404 (n 12583204 (s 41943844 (l 88081958)) (n 5 (l 88081957) (s 33554982 (s 58721320 (l 104857642))))) (n 5 (s 33554981 (s 58721319 (l 104857641))) (n 12583142 (s 58721318 (l 104857640)) (n 7 (l 104857639) (s 25165864 (l 37748778))))))) (n 4 (n 4 (n 4 (l 88081957) (s 33554981 (s 58721319 (l 104857641)))) (n 12583141 (s 58721318 (l 104857640)) (n 6 (l 104857639) (s 25165863 (l 37748777))))) (n 4194405 (n 5 (s 58721317 (l 104857639)) (n 25165862 (l 104857638) (s 37748776 (l 50331690)))) (n 6 (s 37748775 (l 50331689)) (n 12582951 (s 50331688 (l 62914602)) (n 8 (l 62914601) (s 16777257 (s 4194347 (l 4194349))))))))) (n 4194340 (n 4194404 (n 12583140 (n 33554980 (l 88081956) (s 58721318 (l 104857640))) (n 5 (s 58721317 (l 104857639)) (n 25165862 (l 104857638) (s 37748776 (l 54525994))))) (n 5 (n 25165861 (l 104857638) (s 37748775 (l 54525993))) (n 12582950 (s 37748774 (s 54525992 (l 71303210))) (n 7 (s 54525991 (l 71303209)) (n 16777256 (l 71303208) (s 20971562 (l 4194348))))))) (n 5 (n 12582949 (n 5 (l 104857637) (s 37748774 (s 54525992 (l 75497514)))) (n 6 (s 54525991 (l 75497513)) (n 16777255 (l 75497512) (s 20971561 (l 25165867))))) (n 4194406 (n 16777254 (s 54525990 (l 75497512)) (n 7 (l 75497511) (s 20971560 (l 25165866)))) (n 7 (s 20971559 (l 25165865)) (n 4194344 (l 25165864) (s 4194346 (l 4194348)))))))))
def t2 : Tab := (n 2 (n 2 (n 2 (n 2 (n 2 (s 4194339 (l 4194405)) (n 4194339 (l 4194404) (s 4194405 (l 12583335)))) (n 4194339 (n 3 (s 4194403 (l 12583397)) (n 4194404 (l 12583396) (s 12583334 (l 50332776)))) (n 4 (s 12583333 (l 50332775)) (n 4194405 (l 50332774) (s 12583271 (s 37749353 (l 54525995))))))) (n 4194339 (n 3 (n 4194403 (l 12583396) (s 12583333 (l 50332775))) (n 4194404 (s 12583332 (l 50332774)) (n 5 (l 50332773) (s 12583270 (s 41943848 (l 71303210)))))) (n 4 (n 4 (l 50332773) (s 12583269 (s 41943847 (l 79693097)))) (n 4194405 (s 41943846 (l 79693096)) (n 6 (l 79693095) (s 12583207 (s 29360169 (l 37748779)))))))) (n 4194339 (n 3 (n 4194403 (n 3 (s 12583395 (l 58721765)) (n 12583332 (l 58721764) (s 50332774 (l 125831464)))) (n 4 (s 50332773 (l 125831463)) (n 12583269 (l 125831462) (s 41943847 (s 88081769 (l 113246251)))))) (n 4194404 (n 12583268 (s 50332772 (l 125831462)) (n 5 (l 125831461) (s 41943846 (s 88081768 (l 138412074))))) (n 5 (s 41943845 (s 88081767 (l 138412073))) (n 12583206 (s 88081766 (l 138412072)) (n 7 (l 138412071) (s 33554984 (l 46137386))))))) (n 4 (n 4 (n 4 (l 125831461) (s 41943845 (s 88081767 (l 142607657)))) (n 12583205 (s 88081766 (l 142607656)) (n 6 (l 142607655) (s 33554983 (l 54525993))))) (n 4194405 (n 5 (s 88081765 (l 142607655)) (n 33554982 (l 142607654) (s 54525992 (l 71303210)))) (n 6 (s 54525991 (l 71303209)) (n 12583143 (s 71303208 (l 88080426)) (n 8 (l 88080425) (s 20971561 (s 4194347 (l 4194349)))))))))) (n 4194339 (n 3 (n 4194403 (n 3 (n 12583331 (l 58721764) (s 50332773 (l 125831463))) (n 12583268 (s 50332772 (l 125831462)) (n 5 (l 125831461) (s 41943846 (s 88081960 (l 146800682)))))) (n 4 (n 4 (l 125831461) (s 41943845 (s 88081959 (l 159386153)))) (n 12583205 (s 88081958 (l 159386152)) (n 6 (l 159386151) (s 33554983 (s 58720297 (l 71303211))))))) (n 4194404 (n 12583204 (n 41943844 (l 125831460) (s 88081958 (l 159386152))) (n 5 (s 88081957 (l 159386151)) (n 33554982 (l 159386150) (s 58720296 (l 83886122))))) (n 5 (n 33554981 (l 159386150) (s 58720295 (l 83886121))) (n 12583142 (s 58720294 (s 83886120 (l 109051946))) (n 7 (s 83886119 (l 109051945)) (n 25165864 (l 109051944) (s 29360170 (l 4194348)))))))) (n 4 (n 4 (n 4 (s 88081957 (l 159386151)) (n 33554981 (l 159386150) (s 58720295 (l 88080425)))) (n 12583141 (n 5 (l 159386149) (s 58720294 (s 88080424 (l 121634858)))) (n 6 (s 88080423 (l 121634857)) (n 25165863 (l 121634856) (s 33554473 (l 37748779)))))) (n 4194405 (n 5 (s 58720293 (s 88080423 (l 125829161))) (n 25165862 (s 88080422 (l 125829160)) (n 7 (l 125829159) (s 33554472 (l 41943082))))) (n 6 (n 6 (l 125829159) (s 33554471 (l 41943081))) (n 12582951 (s 41943080 (l 50331690)) (n 8 (l 50331689) (s 4194345 (s 4194347 (l 4194349))))))))))
def t3 : Tab := (n 4194339 (n 3 (n 4194403 (n 3 (n 12583267 (n 3 (s 58721763 (l 171969893)) (n 50332772 (l 171969892) (s 125831462 (l 255857768)))) (n 4 (s 125831461 (l 255857767)) (n 41943845 (l 255857766) (s 88081959 (s 171969385 (l 234881067)))))) (n 12583204 (n 41943844 (s 125831460 (l 255857766)) (n 5 (l 255857765) (s 88081958 (s 171969384 (l 281018410))))) (n 5 (s 88081957 (s 171969383 (l 281018409))) (n 33554982 (s 171969382 (l 281018408)) (n 7 (l 281018407) (s 58721320 (l 92274730))))))) (n 4 (n 4 (n 4 (l 255857765) (s 88081957 (s 171969383 (l 293606121)))) (n 33554981 (s 171969382 (l 293606120)) (n 6 (l 293606119) (s 58721319 (l 104857641))))) (n 12583141 (n 5 (s 171969381 (l 293606119)) (n 58721318 (l 293606118) (s 104857640 (l 142606378)))) (n 6 (s 104857639 (l 142606377)) (n 25165863 (s 142606376 (l 180355114)) (n 8 (l 180355113) (s 37748777 (s 41943083 (l 4194349))))))))) (n 4194404 (n 12583140 (n 33554980 (n 88081956 (l 255857764) (s 171969382 (l 293606120))) (n 5 (s 171969381 (l 293606119)) (n 58721318 (l 293606118) (s 104857640 (l 150994986))))) (n 5 (n 58721317 (l 293606118) (s 104857639 (l 150994985))) (n 25165862 (s 104857638 (s 150994984 (l 201326634))) (n 7 (s 150994983 (l 201326633)) (n 37748776 (l 201326632) (s 50331690 (l 54525996))))))) (n 5 (n 25165861 (n 5 (l 293606117) (s 104857638 (s 150994984 (l 209715242)))) (n 6 (s 150994983 (l 209715241)) (n 37748775 (l 209715240) (s 50331689 (l 62914603))))) (n 12582950 (n 37748774 (s 150994982 (l 209715240)) (n 7 (l 209715239) (s 50331688 (l 62914602)))) (n 7 (s 50331687 (l 62914601)) (n 16777256 (l 62914600) (s 4194346 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (s 171969381 (l 293606119)) (n 58721317 (l 293606118) (s 104857639 (l 155189289)))) (n 25165861 (n 5 (l 293606117) (s 104857638 (s 155189288 (l 218103850)))) (n 6 (s 155189287 (l 218103849)) (n 37748775 (l 218103848) (s 54525993 (l 67108907)))))) (n 12582949 (n 5 (s 104857637 (s 155189287 (l 222298153))) (n 37748774 (s 155189286 (l 222298152)) (n 7 (l 222298151) (s 54525992 (l 71303210))))) (n 6 (n 6 (l 222298151) (s 54525991 (l 71303209))) (n 16777255 (l 71303208) (n 8 (l 88080425) (s 20971561 (s 4194347 (l 4194349)))))))) (n 4194405 (n 5 (n 37748773 (s 155189286 (l 226492456)) (n 6 (l 226492455) (s 54525991 (l 75497513)))) (n 16777254 (n 54525990 (l 226492454) (l 75497512)) (n 7 (s 75497511 (l 96469033)) (n 20971560 (l 96469032) (s 25165866 (l 4194348)))))) (n 6 (n 6 (s 75497511 (l 100663337)) (n 20971559 (l 100663336) (n 8 (l 125829161) (s 25165865 (s 29360171 (l 4194349)))))) (n 4194343 (n 7 (s 100663335 (l 130023465)) (n 25165864 (l 130023464) (s 29360170 (l 33554476)))) (n 8 (s 29360169 (l 33554475)) (n 4194345 (l 33554474) (s 4194347 (s 4194349 (l 4194351))))))))))
def t4 : Tab := (n 4194338 (n 4194338 (n 4194338 (n 4194338 (n 4194338 (s 4194338 (l 4194404)) (n 3 (s 4194403 (l 12583461)) (n 4194404 (l 12583460) (s 12583398 (l 54527144))))) (n 3 (n 4194403 (l 12583460) (s 12583397 (l 58721767))) (n 4194404 (s 12583396 (l 58721766)) (n 5 (l 58721765) (s 12583334 (s 46138216 (l 79691818))))))) (n 3 (n 4194403 (n 3 (s 12583459 (l 67110821)) (n 12583396 (l 67110820) (s 58721766 (l 171969704)))) (n 4 (s 58721765 (l 171969703)) (n 12583333 (l 171969702) (s 50332775 (s 104859241 (l 138412075)))))) (n 4194404 (n 12583332 (s 58721764 (l 171969702)) (n 5 (l 171969701) (s 50332774 (s 113248296 (l 171966506))))) (n 5 (s 50332773 (s 113248295 (l 188746793))) (n 12583270 (s 113248294 (l 188746792)) (n 7 (l 188746791) (s 37749352 (l 54525994)))))))) (n 3 (n 4194403 (n 3 (n 12583395 (l 67110820) (s 58721765 (l 171969895))) (n 12583332 (s 58721764 (l 171969894)) (n 5 (l 171969893) (s 50332774 (s 125831272 (l 180355114)))))) (n 4 (n 4 (l 171969893) (s 50332773 (s 125831271 (l 222301545)))) (n 12583269 (s 125831270 (l 222301544)) (n 6 (l 222301543) (s 41943847 (s 71303209 (l 88080427))))))) (n 4194404 (n 12583268 (n 50332772 (l 171969892) (s 125831270 (l 226495912))) (n 5 (s 125831269 (l 226495911)) (n 41943846 (l 226495910) (s 79693096 (l 104857642))))) (n 5 (n 41943845 (l 226495910) (s 79693095 (l 121634857))) (n 12583206 (s 79693094 (s 121634856 (l 155189290))) (n 7 (s 121634855 (l 155189289)) (n 29360168 (l 155189288) (s 37748778 (l 4194348))))))))) (n 3 (n 4194403 (n 3 (n 12583331 (n 3 (s 67110819 (l 226497317)) (n 58721764 (l 226497316) (s 171969894 (l 377494120)))) (n 4 (s 171969893 (l 377494119)) (n 50332773 (l 377494118) (s 125831463 (s 230690281 (l 289407019)))))) (n 12583268 (n 50332772 (s 171969892 (l 377494118)) (n 5 (l 377494117) (s 125831462 (s 243273768 (l 360710186))))) (n 5 (s 125831461 (s 243273767 (l 381687849))) (n 41943846 (s 243273766 (l 381687848)) (n 7 (l 381687847) (s 88081768 (l 113246250))))))) (n 4 (n 4 (n 4 (l 377494117) (s 125831461 (s 243273767 (l 406853865)))) (n 41943845 (s 243273766 (l 406853864)) (n 6 (l 406853863) (s 88081767 (l 138412073))))) (n 12583205 (n 5 (s 243273765 (l 406853863)) (n 88081766 (l 406853862) (s 138412072 (l 188743722)))) (n 6 (s 138412071 (l 188743721)) (n 33554983 (s 188743720 (l 239075370)) (n 8 (l 239075369) (s 46137385 (s 54525995 (l 4194349))))))))) (n 4194404 (n 12583204 (n 41943844 (n 125831460 (l 377494116) (s 243273766 (l 411048232))) (n 5 (s 243273765 (l 411048231)) (n 88081766 (l 411048230) (s 142607656 (l 197132330))))) (n 5 (n 88081765 (l 411048230) (s 142607655 (l 205520937))) (n 33554982 (s 142607654 (s 205520936 (l 272629802))) (n 7 (s 205520935 (l 272629801)) (n 54525992 (l 272629800) (s 62914602 (l 71303212))))))) (n 5 (n 33554981 (n 5 (l 411048229) (s 142607654 (s 209715240 (l 281018410)))) (n 6 (s 209715239 (l 289407017)) (n 54525991 (l 289407016) (s 71303209 (l 79691819))))) (n 12583142 (n 54525990 (s 209715238 (l 293601320)) (n 7 (l 293601319) (s 71303208 (l 88080426)))) (n 7 (s 71303207 (l 88080425)) (n 20971560 (l 88080424) (s 4194346 (l 4194348)))))))))
def t5 : Tab := (n 3 (n 4194403 (n 3 (n 12583267 (n 3 (n 58721763 (l 226497316) (s 171969893 (l 377494887))) (n 50332772 (s 171969892 (l 377494886)) (n 5 (l 377494885) (s 125831462 (s 255857000 (l 381681706)))))) (n 4 (n 4 (l 377494885) (s 125831461 (s 255856999 (l 440409065)))) (n 41943845 (s 255856998 (l 440409064)) (n 6 (l 440409063) (s 88081959 (s 146800681 (l 180355115))))))) (n 12583204 (n 41943844 (n 125831460 (l 377494884) (s 255856998 (l 461381160))) (n 5 (s 255856997 (l 461381159)) (n 88081958 (l 461381158) (s 159386152 (l 218103850))))) (n 5 (n 88081957 (l 461381158) (s 159386151 (l 239075369))) (n 33554982 (s 159386150 (s 239075368 (l 314572842))) (n 7 (s 239075367 (l 314572841)) (n 58720296 (l 314572840) (s 71303210 (l 79691820)))))))) (n 4 (n 4 (n 4 (s 255856997 (l 461381159)) (n 88081957 (l 461381158) (s 159386151 (l 251658281)))) (n 33554981 (n 5 (l 461381157) (s 159386150 (s 251658280 (l 343932970)))) (n 6 (s 251658279 (l 343932969)) (n 58720295 (l 343932968) (s 83886121 (l 96469035)))))) (n 12583141 (n 5 (s 159386149 (s 251658279 (l 356515881))) (n 58720294 (s 251658278 (l 356515880)) (n 7 (l 356515879) (s 83886120 (l 109051946))))) (n 6 (n 6 (l 356515879) (s 83886119 (l 109051945))) (n 25165863 (s 109051944 (l 134217770)) (n 8 (l 134217769) (s 29360169 (s 4194347 (l 4194349))))))))) (n 4194404 (n 12583140 (n 33554980 (n 88081956 (s 255856996 (l 461381158)) (n 5 (l 461381157) (s 159386150 (s 255854888 (l 364904490))))) (n 5 (s 159386149 (s 255854887 (l 369098793))) (n 58720294 (s 255854886 (l 369098792)) (n 7 (l 369098791) (s 88080424 (l 117440554)))))) (n 5 (n 58720293 (s 255854886 (l 373293096)) (n 6 (l 373293095) (s 88080423 (l 121634857)))) (n 25165862 (n 88080422 (l 373293094) (s 121634856 (l 155189290))) (n 7 (s 121634855 (l 155189289)) (n 33554472 (l 155189288) (s 37748778 (l 4194348))))))) (n 5 (n 25165861 (n 5 (s 255854885 (l 377487399)) (n 88080422 (l 377487398) (s 125829160 (l 163577898)))) (n 6 (s 125829159 (l 167772201)) (n 33554471 (l 167772200) (n 8 (l 209715241) (s 41943081 (s 46137387 (l 4194349))))))) (n 12582950 (n 33554470 (s 125829158 (l 171966504)) (n 7 (s 171966503 (l 222298153)) (n 41943080 (l 222298152) (s 50331690 (l 54525996))))) (n 7 (n 41943079 (l 226492456) (s 50331689 (l 58720299))) (n 4194344 (s 50331688 (l 58720298)) (n 9 (l 58720297) (s 4194346 (s 4194348 (l 4194350))))))))))
def t6 : Tab := (n 4194403 (n 3 (n 12583203 (n 3 (n 50332771 (n 3 (s 226497315 (l 545270437)) (n 171969892 (l 545270436) (s 377494886 (l 834681320)))) (n 4 (s 377494885 (l 834681319)) (n 125831461 (l 834681318) (s 255857767 (s 482352745 (l 612368427)))))) (n 41943844 (n 125831460 (s 377494884 (l 834681318)) (n 5 (l 834681317) (s 255857766 (s 532685288 (l 746586154))))) (n 5 (s 255857765 (s 532685287 (l 801124713))) (n 88081958 (s 532685286 (l 801124712)) (n 7 (l 801124711) (s 171969384 (l 234881066))))))) (n 4 (n 4 (n 4 (l 834681317) (s 255857765 (s 532685287 (l 847263273)))) (n 88081957 (s 532685286 (l 847263272)) (n 6 (l 847263271) (s 171969383 (l 281018409))))) (n 33554981 (n 5 (s 532685285 (l 847263271)) (n 171969382 (l 847263270) (s 281018408 (l 385876010)))) (n 6 (s 281018407 (l 385876009)) (n 58721319 (s 385876008 (l 499122218)) (n 8 (l 499122217) (s 92274729 (s 109051947 (l 117440557))))))))) (n 12583140 (n 33554980 (n 88081956 (n 255857764 (l 834681316) (s 532685286 (l 885012584))) (n 5 (s 532685285 (l 885012583)) (n 171969382 (l 885012582) (s 293606120 (l 406847530))))) (n 5 (n 171969381 (l 885012582) (s 293606119 (l 444596265))) (n 58721318 (s 293606118 (s 444596264 (l 587202602))) (n 7 (s 444596263 (l 587202601)) (n 104857640 (l 587202600) (s 130023466 (l 146800684))))))) (n 5 (n 58721317 (n 5 (l 885012581) (s 293606118 (s 457179176 (l 608174122)))) (n 6 (s 457179175 (l 620757033)) (n 104857639 (l 620757032) (s 142606377 (l 167772203))))) (n 25165862 (n 104857638 (s 457179174 (l 633339944)) (n 7 (l 633339943) (s 142606376 (l 180355114)))) (n 7 (s 142606375 (l 180355113)) (n 37748776 (l 180355112) (s 41943082 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (s 532685285 (l 885012583)) (n 171969381 (l 885012582) (s 293606119 (l 465567785)))) (n 58721317 (n 5 (l 885012581) (s 293606118 (s 465567784 (l 641728554)))) (n 6 (s 465567783 (l 641728553)) (n 104857639 (l 641728552) (s 150994985 (l 180355115)))))) (n 25165861 (n 5 (s 293606117 (s 465567783 (l 662700073))) (n 104857638 (s 465567782 (l 662700072)) (n 7 (l 662700071) (s 150994984 (l 201326634))))) (n 6 (n 6 (l 662700071) (s 150994983 (l 201326633))) (n 37748775 (l 201326632) (n 8 (l 251658281) (s 50331689 (s 54525995 (l 4194349)))))))) (n 12582949 (n 5 (n 104857637 (s 465567782 (l 671088680)) (n 6 (l 671088679) (s 150994983 (l 209715241)))) (n 37748774 (n 150994982 (l 671088678) (l 209715240)) (n 7 (s 209715239 (l 272629801)) (n 50331688 (l 272629800) (s 62914602 (l 67108908)))))) (n 6 (n 6 (s 209715239 (l 281018409)) (n 50331687 (l 281018408) (n 8 (l 356515881) (s 62914601 (s 75497515 (l 79691821)))))) (n 16777255 (n 7 (s 281018407 (l 364904489)) (n 62914600 (l 364904488) (s 75497514 (l 88080428)))) (n 8 (s 75497513 (l 88080427)) (n 4194345 (l 88080426) (s 4194347 (s 4194349 (l 4194351))))))))))
def t7 : Tab := (n 4194404 (n 12582948 (n 25165860 (n 58721316 (n 171969380 (s 532685284 (l 885012582)) (n 5 (l 885012581) (s 293606118 (s 469770088 (l 675282986))))) (n 5 (s 293606117 (s 469770087 (l 738197545))) (n 104857638 (s 469770086 (l 738197544)) (n 7 (l 738197543) (s 155189288 (l 213909546)))))) (n 5 (n 104857637 (s 469770086 (l 742391848)) (n 6 (l 742391847) (s 155189287 (l 218103849)))) (n 37748774 (n 155189286 (l 742391846) (l 218103848)) (n 7 (s 218103847 (l 285212713)) (n 54525992 (l 285212712) (s 67108906 (l 71303212))))))) (n 5 (n 37748773 (n 5 (s 469770085 (l 746586151)) (n 155189286 (l 746586150) (l 222298152))) (n 6 (s 222298151 (l 301989929)) (n 54525991 (l 301989928) (n 8 (l 385876009) (s 71303209 (s 83886123 (l 88080429))))))) (n 16777254 (n 54525990 (s 222298150 (l 306184232)) (n 7 (s 306184231 (l 402653225)) (n 71303208 (l 402653224) (s 88080426 (l 100663340))))) (n 7 (n 71303207 (l 406847528) (s 88080425 (l 104857643))) (n 20971560 (s 88080424 (l 104857642)) (n 9 (l 104857641) (s 4194346 (s 4194348 (l 4194350))))))))) (n 5 (n 16777253 (n 5 (n 155189285 (l 750780454) (s 226492455 (l 310378537))) (n 54525990 (s 226492454 (l 314572840)) (n 7 (s 314572839 (l 415236137)) (n 75497512 (l 415236136) (s 92274730 (l 104857644)))))) (n 6 (n 6 (s 318767143 (l 423624745)) (n 75497511 (l 427819048) (s 96469033 (l 113246251)))) (n 20971559 (n 7 (l 432013351) (s 96469032 (l 117440554))) (n 8 (l 117440553) (s 25165865 (s 4194347 (l 4194349))))))) (n 4194342 (n 20971558 (n 75497510 (s 322961446 (l 436207656)) (n 7 (l 440401959) (s 100663336 (l 121634858)))) (n 7 (s 100663335 (l 125829161)) (n 25165864 (l 125829160) (s 29360170 (l 4194348))))) (n 7 (n 25165863 (l 130023464) (s 29360169 (l 33554475))) (n 4194344 (s 29360168 (l 33554474)) (n 9 (l 33554473) (s 4194346 (s 4194348 (l 4194350)))))))))
def t8 : Tab := (n 2 (n 2 (n 2 (n 2 (n 2 (s 4194403 (l 12583525)) (n 4194403 (l 12583524) (s 12583461 (l 62916135)))) (n 4194403 (n 3 (s 12583523 (l 75499941)) (n 12583460 (l 75499940) (s 67110822 (l 197135912)))) (n 4 (s 67110821 (l 205525543)) (n 12583397 (l 205525542) (s 54527143 (s 113247977 (l 155189291))))))) (n 4194403 (n 3 (n 12583459 (l 75499940) (s 67110821 (l 226497127))) (n 12583396 (s 67110820 (l 226497126)) (n 5 (l 226497125) (s 58721766 (s 146803112 (l 213909546)))))) (n 4 (n 4 (l 226497125) (s 58721765 (s 155192423 (l 272633961)))) (n 12583333 (s 155192422 (l 285217832)) (n 6 (l 285217831) (s 46138215 (s 79691817 (l 104857643)))))))) (n 4194403 (n 3 (n 12583395 (n 3 (s 75499939 (l 289413797)) (n 67110820 (l 289413796) (s 226497318 (l 520102568)))) (n 4 (s 226497317 (l 532686439)) (n 58721765 (l 532686438) (s 171969703 (s 281022697 (l 356515883)))))) (n 12583332 (n 58721764 (s 226497316 (l 532686438)) (n 5 (l 532686437) (s 171969702 (s 343938472 (l 448790570))))) (n 5 (s 171969701 (s 343938471 (l 541073513))) (n 50332774 (s 343938470 (l 541073512)) (n 7 (l 541073511) (s 104859240 (l 138412074))))))) (n 4 (n 4 (n 4 (l 532686437) (s 171969701 (s 348132839 (l 532684969)))) (n 50332773 (s 348132838 (l 566239720)) (n 6 (l 566239719) (s 113248295 (l 171966505))))) (n 12583269 (n 5 (s 348132837 (l 570434023)) (n 113248294 (l 570434022) (s 188746792 (l 239075370)))) (n 6 (s 188746791 (l 272629801)) (n 37749351 (s 272629800 (l 339738666)) (n 8 (l 339738665) (s 54525993 (s 71303211 (l 4194349)))))))))) (n 4194403 (n 3 (n 12583331 (n 3 (n 67110819 (l 289413796) (s 226497317 (l 545269671))) (n 58721764 (s 226497316 (l 545269670)) (n 5 (l 545269669) (s 171969894 (s 352327208 (l 465567786)))))) (n 4 (n 4 (l 545269669) (s 171969893 (s 364910887 (l 587211561)))) (n 50332773 (s 364910886 (l 599795752)) (n 6 (l 599795751) (s 125831271 (s 180355113 (l 222298155))))))) (n 12583268 (n 50332772 (n 171969892 (l 545269668) (s 364910886 (l 645933288))) (n 5 (s 364910885 (l 645933287)) (n 125831270 (l 645933286) (s 222301544 (l 272629802))))) (n 5 (n 125831269 (l 645933286) (s 222301543 (l 322961449))) (n 41943846 (s 222301542 (s 322961448 (l 423624746))) (n 7 (s 322961447 (l 423624745)) (n 71303208 (l 423624744) (s 88080426 (l 104857644)))))))) (n 4 (n 4 (n 4 (s 364910885 (l 650127655)) (n 125831269 (l 650127654) (s 226495911 (l 327155753)))) (n 41943845 (n 5 (l 650127653) (s 226495910 (s 343937320 (l 457179178)))) (n 6 (s 343937319 (l 473956393)) (n 79693095 (l 473956392) (s 104857641 (l 121634859)))))) (n 12583205 (n 5 (s 226495909 (s 348131623 (l 478150697))) (n 79693094 (s 348131622 (l 494927912)) (n 7 (l 494927911) (s 121634856 (l 138412074))))) (n 6 (n 6 (l 499122215) (s 121634855 (l 155189289))) (n 29360167 (s 155189288 (l 188743722)) (n 8 (l 188743721) (s 37748777 (s 4194347 (l 4194349))))))))))
def t9 : Tab := (n 4194403 (n 3 (n 12583267 (n 3 (n 58721763 (n 3 (s 289413795 (l 767573413)) (n 226497316 (l 767573412) (s 545270438 (l 1107315176)))) (n 4 (s 545270437 (l 1157649255)) (n 171969893 (l 1157649254) (s 377494119 (s 603989097 (l 759169067)))))) (n 50332772 (n 171969892 (s 545270436 (l 1157649254)) (n 5 (l 1157649253) (s 377494118 (s 692071720 (l 947912746))))) (n 5 (s 377494117 (s 692071719 (l 1077953065))) (n 125831462 (s 692071718 (l 1077953064)) (n 7 (l 1077953063) (s 230690280 (l 289407018))))))) (n 4 (n 4 (n 4 (l 1157649253) (s 377494117 (s 713043815 (l 1115702377)))) (n 125831461 (s 713043814 (l 1161841448)) (n 6 (l 1161841447) (s 243273767 (l 360710185))))) (n 41943845 (n 5 (s 713043813 (l 1199590183)) (n 243273766 (l 1199590182) (s 381687848 (l 507510826)))) (n 6 (s 381687847 (l 541065257)) (n 88081767 (s 541065256 (l 692060202)) (n 8 (l 692060201) (s 113246249 (s 138412075 (l 155189293))))))))) (n 12583204 (n 41943844 (n 125831460 (n 377494116 (l 1157649252) (s 713043814 (l 1212173416))) (n 5 (s 713043813 (l 1212173415)) (n 243273766 (l 1212173414) (s 406853864 (l 520093738))))) (n 5 (n 243273765 (l 1212173414) (s 406853863 (l 591396905))) (n 88081766 (s 406853862 (s 591396904 (l 775946282))) (n 7 (s 591396903 (l 775946281)) (n 138412072 (l 775946280) (s 163577898 (l 188743724))))))) (n 5 (n 88081765 (n 5 (l 1212173413) (s 406853862 (s 603985192 (l 801112106)))) (n 6 (s 603985191 (l 826277929)) (n 138412071 (l 826277928) (s 188743721 (l 213909547))))) (n 33554982 (n 138412070 (s 603985190 (l 838860840)) (n 7 (l 838860839) (s 188743720 (l 239075370)))) (n 7 (s 188743719 (l 239075369)) (n 46137384 (l 239075368) (s 54525994 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (s 713043813 (l 1216368679)) (n 243273765 (l 1216368678) (s 411048231 (l 612368425)))) (n 88081765 (n 5 (l 1216368677) (s 411048230 (s 620764904 (l 851443754)))) (n 6 (s 620764903 (l 859832361)) (n 142607655 (l 859832360) (s 197132329 (l 230686763)))))) (n 33554981 (n 5 (s 411048229 (s 624959207 (l 880803881))) (n 142607654 (s 624959206 (l 889192488)) (n 7 (l 889192487) (s 205520936 (l 264241194))))) (n 6 (n 6 (l 893386791) (s 205520935 (l 272629801))) (n 54525991 (l 272629800) (n 8 (l 339738665) (s 62914601 (s 71303211 (l 4194349)))))))) (n 12583141 (n 5 (n 142607653 (s 629153510 (l 905977704)) (n 6 (l 910172007) (s 209715239 (l 281018409)))) (n 54525990 (n 209715238 (l 914366310) (l 289407016)) (n 7 (s 289407015 (l 373293097)) (n 71303208 (l 373293096) (s 79691818 (l 88080428)))))) (n 6 (n 6 (s 293601319 (l 381681705)) (n 71303207 (l 390070312) (n 8 (l 490733609) (s 88080425 (s 96469035 (l 104857645)))))) (n 20971559 (n 7 (s 394264615 (l 499122217)) (n 88080424 (l 507510824) (s 104857642 (l 113246252)))) (n 8 (s 104857641 (l 121634859)) (n 4194345 (l 121634858) (s 4194347 (s 4194349 (l 4194351))))))))))
def t10 : Tab := (n 3 (n 12583203 (n 3 (n 50332771 (n 3 (n 226497315 (l 767573412) (s 545270437 (l 1207981863))) (n 171969892 (s 545270436 (l 1207981862)) (n 5 (l 1207981861) (s 377494886 (s 734015400 (l 1019215914)))))) (n 4 (n 4 (l 1207981861) (s 377494885 (s 784348711 (l 1224755881)))) (n 125831461 (s 784348710 (l 1287672616)) (n 6 (l 1287672615) (s 255856999 (s 381681705 (l 465567787))))))) (n 41943844 (n 125831460 (n 377494884 (l 1207981860) (s 784348710 (l 1375754216))) (n 5 (s 784348709 (l 1375754215)) (n 255856998 (l 1375754214) (s 440409064 (l 574619690))))) (n 5 (n 255856997 (l 1375754214) (s 440409063 (l 645922857))) (n 88081958 (s 440409062 (s 645922856 (l 855638058))) (n 7 (s 645922855 (l 855638057)) (n 146800680 (l 855638056) (s 180355114 (l 213909548)))))))) (n 4 (n 4 (n 4 (s 784348709 (l 1413503527)) (n 255856997 (l 1413503526) (s 461381159 (l 683671593)))) (n 88081957 (n 5 (l 1413503525) (s 461381158 (s 721431848 (l 935329834)))) (n 6 (s 721431847 (l 1010827305)) (n 159386151 (l 1010827304) (s 218103849 (l 255852587)))))) (n 33554981 (n 5 (s 461381157 (s 742403367 (l 1048576041))) (n 159386150 (s 742403366 (l 1069547560)) (n 7 (l 1069547559) (s 239075368 (l 293601322))))) (n 6 (n 6 (l 1069547559) (s 239075367 (l 314572841))) (n 58720295 (s 314572840 (l 390070314)) (n 8 (l 390070313) (s 71303209 (s 79691819 (l 4194349))))))))) (n 12583140 (n 33554980 (n 88081956 (n 255856996 (s 784348708 (l 1413503526)) (n 5 (l 1413503525) (s 461381158 (s 754986600 (l 989855786))))) (n 5 (s 461381157 (s 754986599 (l 1098907689))) (n 159386150 (s 754986598 (l 1098907688)) (n 7 (l 1098907687) (s 251658280 (l 310378538)))))) (n 5 (n 159386149 (s 754986598 (l 1119889256)) (n 6 (l 1119889255) (s 251658279 (l 343932969)))) (n 58720294 (n 251658278 (l 1119889254) (s 343932968 (l 444596266))) (n 7 (s 343932967 (l 444596265)) (n 83886120 (l 444596264) (s 96469034 (l 104857644))))))) (n 5 (n 58720293 (n 5 (s 754986597 (l 1132472167)) (n 251658278 (l 1132472166) (s 356515880 (l 461373482)))) (n 6 (s 356515879 (l 473956393)) (n 83886119 (l 473956392) (n 8 (l 599785513) (s 109051945 (s 121634859 (l 130023469))))))) (n 25165862 (n 83886118 (s 356515878 (l 486539304)) (n 7 (s 486539303 (l 629145641)) (n 109051944 (l 629145640) (s 134217770 (l 146800684))))) (n 7 (n 109051943 (l 641728552) (s 134217769 (l 159383595))) (n 29360168 (s 134217768 (l 159383594)) (n 9 (l 159383593) (s 4194346 (s 4194348 (l 4194350))))))))))
def t11 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (l 1413503525) (s 461381157 (s 759181863 (l 1140850729)))) (n 159386149 (s 759181862 (l 1203784488)) (n 6 (l 1203784487) (s 255854887 (l 364904489))))) (n 58720293 (n 5 (s 759181861 (l 1207978791)) (n 255854886 (l 1207978790) (s 369098792 (l 490733610)))) (n 6 (s 369098791 (l 494927913)) (n 88080423 (l 494927912) (n 8 (l 629145641) (s 117440553 (s 130023467 (l 138412077)))))))) (n 25165861 (n 5 (n 255854885 (l 1212173094) (s 373293095 (l 515899433))) (n 88080422 (s 373293094 (l 520093736)) (n 7 (s 520093735 (l 679477289)) (n 121634856 (l 679477288) (s 150994986 (l 163577900)))))) (n 6 (n 6 (s 524288039 (l 700448809)) (n 121634855 (l 704643112) (s 155189289 (l 184549419)))) (n 33554471 (n 7 (l 708837415) (s 155189288 (l 188743722))) (n 8 (l 188743721) (s 37748777 (s 4194347 (l 4194349)))))))) (n 12582949 (n 5 (n 88080421 (n 5 (l 1216367397) (s 377487398 (l 532676648))) (n 6 (s 536870951 (l 721420329)) (n 125829159 (l 725614632) (s 163577897 (l 192938027))))) (n 33554470 (n 125829158 (s 541065254 (l 738197544)) (n 7 (l 742391847) (s 167772200 (l 205520938)))) (n 7 (s 167772199 (l 209715241)) (n 41943080 (l 209715240) (s 46137386 (l 4194348)))))) (n 6 (n 6 (n 6 (l 754974759) (s 171966503 (l 218103849))) (n 41943079 (l 222298152) (n 8 (l 272629801) (s 50331689 (s 54525995 (l 4194349)))))) (n 4194343 (n 7 (s 226492455 (l 281018409)) (n 50331688 (l 285212712) (s 58720298 (l 62914604)))) (n 8 (s 58720297 (l 67108907)) (n 4194345 (l 67108906) (s 4194347 (s 4194349 (l 4194351)))))))))
def t12 : Tab := (n 12583139 (n 3 (n 41943843 (n 3 (n 171969891 (n 3 (s 767573411 (l 1749061349)) (n 545270436 (l 1749061348) (s 1207985254 (l 2432737320)))) (n 4 (s 1207985253 (l 2655040551)) (n 377494885 (l 2655040550) (s 834681319 (s 1308643433 (l 1627389995)))))) (n 125831460 (n 377494884 (s 1207985252 (l 2655040550)) (n 5 (l 2655040549) (s 834681318 (s 1480613736 (l 1996488746))))) (n 5 (s 834681317 (s 1480613735 (l 2223016489))) (n 255857766 (s 1480613734 (l 2223016488)) (n 7 (l 2223016487) (s 482352744 (l 612368426))))))) (n 4 (n 4 (n 4 (l 2655040549) (s 834681317 (s 1539337255 (l 2382402153)))) (n 255857765 (s 1539337254 (l 2558566952)) (n 6 (l 2558566951) (s 532685287 (l 746586153))))) (n 88081957 (n 5 (s 1539337253 (l 2642453031)) (n 532685286 (l 2642453030) (s 801124712 (l 1027604522)))) (n 6 (s 801124711 (l 1111490601)) (n 171969383 (s 1111490600 (l 1434452010)) (n 8 (l 1434452009) (s 234881065 (s 285212715 (l 327155757))))))))) (n 33554980 (n 88081956 (n 255857764 (n 834681316 (l 2655040548) (s 1539337254 (l 2722145384))) (n 5 (s 1539337253 (l 2722145383)) (n 532685286 (l 2722145382) (s 847263272 (l 1086324778))))) (n 5 (n 532685285 (l 2722145382) (s 847263271 (l 1249902633))) (n 171969382 (s 847263270 (s 1249902632 (l 1644167210))) (n 7 (s 1249902631 (l 1644167209)) (n 281018408 (l 1644167208) (s 343932970 (l 398458924))))))) (n 5 (n 171969381 (n 5 (l 2722145381) (s 847263270 (s 1291866408 (l 1702887466)))) (n 6 (s 1291866407 (l 1816133673)) (n 281018407 (l 1816133672) (s 385876009 (l 457179179))))) (n 58721318 (n 281018406 (s 1291866406 (l 1858076712)) (n 7 (l 1858076711) (s 385876008 (l 499122218)))) (n 7 (s 385876007 (l 499122217)) (n 92274728 (l 499122216) (s 109051946 (l 117440556)))))))) (n 4 (n 4 (n 4 (n 4 (s 1539337253 (l 2759898151)) (n 532685285 (l 2759898150) (s 885012583 (l 1312817193)))) (n 171969381 (n 5 (l 2759898149) (s 885012582 (s 1350587496 (l 1795162154)))) (n 6 (s 1350587495 (l 1900019753)) (n 293606119 (l 1900019752) (s 406847529 (l 486539307)))))) (n 58721317 (n 5 (s 885012581 (s 1388336231 (l 1967128617))) (n 293606118 (s 1388336230 (l 2000683048)) (n 7 (l 2000683047) (s 444596264 (l 549453866))))) (n 6 (n 6 (l 2000683047) (s 444596263 (l 587202601))) (n 104857639 (l 587202600) (n 8 (l 738197545) (s 130023465 (s 146800683 (l 155189293)))))))) (n 25165861 (n 5 (n 293606117 (s 1400919142 (l 2034261544)) (n 6 (l 2046844455) (s 457179175 (l 608174121)))) (n 104857638 (n 457179174 (l 2046844454) (l 620757032)) (n 7 (s 620757031 (l 801112105)) (n 142606376 (l 801112104) (s 167772202 (l 184549420)))))) (n 6 (n 6 (s 633339943 (l 822083625)) (n 142606375 (l 834666536) (n 8 (l 1052770345) (s 180355113 (s 205520939 (l 222298157)))))) (n 37748775 (n 7 (s 847249447 (l 1073741865)) (n 180355112 (l 1086324776) (s 218103850 (l 243269676)))) (n 8 (s 218103849 (l 255852587)) (n 41943081 (l 255852586) (s 4194347 (s 4194349 (l 4194351))))))))))
def t13 : Tab := (n 12582948 (n 25165860 (n 58721316 (n 171969380 (n 532685284 (s 1539337252 (l 2759898150)) (n 5 (l 2759898149) (s 885012582 (s 1409309224 (l 1891631146))))) (n 5 (s 885012581 (s 1409309223 (l 2092957737))) (n 293606118 (s 1409309222 (l 2092957736)) (n 7 (l 2092957735) (s 465567784 (l 583008298)))))) (n 5 (n 293606117 (s 1409309222 (l 2151712616)) (n 6 (l 2151712615) (s 465567783 (l 641728553)))) (n 104857638 (n 465567782 (l 2151712614) (l 641728552)) (n 7 (s 641728551 (l 834666537)) (n 150994984 (l 834666536) (s 180355114 (l 197132332))))))) (n 5 (n 104857637 (n 5 (s 1409309221 (l 2172684135)) (n 465567782 (l 2172684134) (l 662700072))) (n 6 (s 662700071 (l 889192489)) (n 150994983 (l 889192488) (n 8 (l 1132462121) (s 201326633 (s 230686763 (l 247463981))))))) (n 37748774 (n 150994982 (s 662700070 (l 910164008)) (n 7 (s 910164007 (l 1186988073)) (n 201326632 (l 1186988072) (s 251658282 (l 281018412))))) (n 7 (n 201326631 (l 1207959592) (s 251658281 (l 301989931))) (n 50331688 (s 251658280 (l 301989930)) (n 9 (l 301989929) (s 54525994 (s 4194348 (l 4194350))))))))) (n 5 (n 37748773 (n 5 (n 465567781 (l 2181072742) (s 671088679 (l 922746921))) (n 150994982 (s 671088678 (l 931135528)) (n 7 (s 931135527 (l 1220542505)) (n 209715240 (l 1220542504) (s 264241194 (l 293601324)))))) (n 6 (n 6 (s 939524135 (l 1254096937)) (n 209715239 (l 1262485544) (s 272629801 (l 327155755)))) (n 50331687 (n 7 (l 1270874151) (s 272629800 (l 335544362))) (n 8 (l 335544361) (s 62914601 (s 67108907 (l 4194349))))))) (n 16777254 (n 50331686 (n 209715238 (s 947912742 (l 1283457064)) (n 7 (l 1291845671) (s 281018408 (l 348127274)))) (n 7 (s 281018407 (l 356515881)) (n 62914600 (l 356515880) (s 75497514 (l 79691820))))) (n 7 (n 62914599 (l 364904488) (s 75497513 (l 88080427))) (n 4194344 (s 75497512 (l 88080426)) (n 9 (l 88080425) (s 4194346 (s 4194348 (l 4194350)))))))))
def t14 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 2759898149) (s 885012581 (s 1472225703 (l 2185232425)))) (n 293606117 (s 1472225702 (l 2311098536)) (n 6 (l 2311098535) (s 469770087 (l 675282985))))) (n 104857637 (n 5 (s 1472225701 (l 2374013095)) (n 469770086 (l 2374013094) (l 738197544))) (n 6 (s 738197543 (l 981467177)) (n 155189287 (l 981467176) (n 8 (l 1241514025) (s 213909545 (s 247463979 (l 264241197)))))))) (n 37748773 (n 5 (n 469770085 (l 2378207398) (s 742391847 (l 1015021609))) (n 155189286 (s 742391846 (l 1019215912)) (n 7 (s 1019215911 (l 1329594409)) (n 218103848 (l 1329594408) (s 281018410 (l 314572844)))))) (n 6 (n 6 (s 1023410215 (l 1363148841)) (n 218103847 (l 1367343144) (s 285212713 (l 348127275)))) (n 54525991 (n 7 (l 1371537447) (s 285212712 (l 352321578))) (n 8 (l 352321577) (s 67108905 (s 71303211 (l 4194349)))))))) (n 16777253 (n 5 (n 155189285 (n 5 (l 2382401701) (s 746586150 (l 1035993128))) (n 6 (s 1040187431 (l 1396703273)) (n 222298151 (l 1400897576) (s 297795625 (l 364904491))))) (n 54525990 (n 222298150 (s 1044381734 (l 1417674792)) (n 7 (l 1421869095) (s 301989928 (l 381681706)))) (n 7 (s 301989927 (l 385876009)) (n 71303208 (l 385876008) (s 83886122 (l 88080428)))))) (n 6 (n 6 (n 6 (l 1438646311) (s 306184231 (l 398458921))) (n 71303207 (l 402653224) (s 88080425 (l 100663339)))) (n 20971559 (n 7 (l 406847527) (s 88080424 (l 104857642))) (n 8 (l 104857641) (s 4194345 (s 4194347 (l 4194349)))))))) (n 4194341 (n 5 (n 54525989 (n 5 (s 750780453 (s 1052770343 (l 1430257705))) (n 226492454 (s 1056964646 (l 1447034920)) (n 7 (l 1451229223) (s 310378536 (l 398458922))))) (n 6 (n 6 (l 1463812135) (s 314572839 (l 411041833))) (n 75497511 (l 415236136) (s 92274729 (l 104857643))))) (n 20971558 (n 75497510 (n 318767142 (l 1476395046) (l 423624744)) (n 7 (l 427819047) (s 96469032 (l 113246250)))) (n 7 (n 96469031 (l 557842472) (s 117440553 (l 134217771))) (n 25165864 (s 117440552 (l 138412074)) (s 4194346 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 436207655) (n 100663335 (l 570425384) (s 121634857 (l 138412075)))) (n 25165863 (n 7 (l 578813991) (s 125829160 (l 146800682))) (n 8 (l 150994985) (s 29360169 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (n 130023463 (l 750780456) (s 155189289 (l 176160811))) (n 29360168 (s 159383592 (l 184549418)) (s 33554474 (s 4194348 (l 4194350))))) (n 8 (s 33554473 (s 37748779 (l 4194349))) (n 4194345 (l 37748778) (n 10 (l 41943083) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t15 : Tab := (n 4194402 (n 4194402 (n 4194402 (n 4194402 (n 4194402 (s 4194402 (l 12583588)) (n 3 (s 12583587 (l 83889125)) (n 12583524 (l 83889124) (s 71305190 (l 205524648))))) (n 3 (n 12583523 (l 83889124) (s 75499941 (l 255857703))) (n 12583460 (s 75499940 (l 264247718)) (n 5 (l 264247717) (s 62916134 (s 155191848 (l 230686762))))))) (n 3 (n 12583459 (n 3 (s 83889123 (l 360719397)) (n 75499940 (l 360719396) (s 289413606 (l 616573032)))) (n 4 (s 289413605 (l 734016615)) (n 67110821 (l 734016614) (s 197135911 (s 322966377 (l 423624747)))))) (n 12583396 (n 67110820 (s 289413604 (l 738210982)) (n 5 (l 738210981) (s 205525542 (s 415242728 (l 549453866))))) (n 5 (s 205525541 (s 419438695 (l 675293289))) (n 54527142 (s 419438694 (l 696266792)) (n 7 (l 696266791) (s 113247976 (l 155189290)))))))) (n 3 (n 12583395 (n 3 (n 75499939 (l 360719396) (s 289413797 (l 742405351))) (n 67110820 (s 289413796 (l 754989414)) (n 5 (l 754989413) (s 226497126 (s 423631464 (l 566231082)))))) (n 4 (n 4 (l 754989413) (s 226497125 (s 511713831 (l 725625705)))) (n 58721765 (s 511713830 (l 880817640)) (n 6 (l 880817639) (s 146803111 (s 213909545 (l 272629803))))))) (n 12583332 (n 58721764 (n 226497124 (l 754989412) (s 515908198 (l 847263272))) (n 5 (s 515908197 (l 910178215)) (n 155192422 (l 910178214) (s 272633960 (l 339738666))))) (n 5 (n 155192421 (l 914372518) (s 285217831 (l 406847529))) (n 46138214 (s 285217830 (s 440409128 (l 541065258))) (n 7 (s 440409127 (l 608174121)) (n 79691816 (l 608174120) (s 104857642 (l 138412076))))))))) (n 3 (n 12583331 (n 3 (n 67110819 (n 3 (s 360719395 (l 1052792869)) (n 289413796 (l 1052792868) (s 767572646 (l 1468030184)))) (n 4 (s 767572645 (l 1606446823)) (n 226497317 (l 1606446822) (s 520102567 (s 742403177 (l 926941227)))))) (n 58721764 (n 226497316 (s 767572644 (l 1627418918)) (n 5 (l 1627418917) (s 532686438 (s 935344424 (l 1178599466))))) (n 5 (s 532686437 (s 935346471 (l 1447057001))) (n 171969702 (s 935346470 (l 1447059496)) (n 7 (l 1447059495) (s 281022696 (l 356515882))))))) (n 4 (n 4 (n 4 (l 1627418917) (s 532686437 (s 1006649831 (l 1455445737)))) (n 171969701 (s 1006649830 (l 1635804328)) (n 6 (l 1635804327) (s 343938471 (l 448790569))))) (n 50332773 (n 5 (s 1006649829 (l 1648387431)) (n 343938470 (l 1648387430) (s 541073512 (l 641728554)))) (n 6 (s 541073511 (l 742391849)) (n 104859239 (s 742391848 (l 943718442)) (n 8 (l 943718441) (s 138412073 (s 171966507 (l 205520941))))))))) (n 12583268 (n 50332772 (n 171969700 (n 532686436 (l 1627418916) (s 1010844198 (l 1652581864))) (n 5 (s 1010844197 (l 1673553639)) (n 348132838 (l 1673553638) (s 532684968 (l 650117162))))) (n 5 (n 348132837 (l 1677747942) (s 566239719 (l 780140585))) (n 113248294 (s 566239718 (s 813706536 (l 1044381738))) (n 7 (s 813706535 (l 1077936169)) (n 171966504 (l 1077936168) (s 205520938 (l 239075372))))))) (n 5 (n 113248293 (n 5 (l 1677747941) (s 570434022 (s 817900904 (l 1048576042)))) (n 6 (s 838872423 (l 1115684905)) (n 188746791 (l 1149239336) (s 239075369 (l 272629803))))) (n 37749350 (n 188746790 (s 838872422 (l 1153443432)) (n 7 (l 1174414951) (s 272629800 (l 306184234)))) (n 7 (s 272629799 (l 339738665)) (n 54525992 (l 339738664) (s 71303210 (l 4194348)))))))))
def t16 : Tab := (n 3 (n 12583267 (n 3 (n 58721763 (n 3 (n 289413795 (l 1052792868) (s 767573413 (l 1648390503))) (n 226497316 (s 767573412 (l 1698725350)) (n 5 (l 1698725349) (s 545269670 (s 952121960 (l 1220542506)))))) (n 4 (n 4 (l 1698725349) (s 545269669 (s 1065371495 (l 1547721897)))) (n 171969893 (s 1065371494 (l 1765830440)) (n 6 (l 1765830439) (s 352327207 (s 465567785 (l 574619691))))))) (n 50332772 (n 171969892 (n 545269668 (l 1698725348) (s 1086343590 (l 1790996840))) (n 5 (s 1086343589 (l 1870690919)) (n 364910886 (l 1870690918) (s 587211560 (l 717226026))))) (n 5 (n 364910885 (l 1908439654) (s 599795751 (l 864026665))) (n 125831270 (s 599795750 (s 893401128 (l 1161822250))) (n 7 (s 893401127 (l 1212153897)) (n 180355112 (l 1212153896) (s 222298154 (l 272629804)))))))) (n 4 (n 4 (n 4 (s 1086343589 (l 1921022887)) (n 364910885 (l 1921022886) (s 645933287 (l 872415273)))) (n 125831269 (n 5 (l 1921022885) (s 645933286 (s 994065384 (l 1233125418)))) (n 6 (s 994065383 (l 1363148841)) (n 222301543 (l 1363148840) (s 272629801 (l 322961451)))))) (n 41943845 (n 5 (s 645933285 (s 1006648487 (l 1375731753))) (n 222301542 (s 1006648486 (l 1426081320)) (n 7 (l 1426081319) (s 322961448 (l 373293098))))) (n 6 (n 6 (l 1438664231) (s 322961447 (l 423624745))) (n 71303207 (s 423624744 (l 524288042)) (n 8 (l 524288041) (s 88080425 (s 104857643 (l 4194349))))))))) (n 12583204 (n 41943844 (n 125831268 (n 364910884 (s 1086343588 (l 1925218150)) (n 5 (l 1925218149) (s 650127654 (s 1010842920 (l 1258291242))))) (n 5 (s 650127653 (s 1027620327 (l 1459617833))) (n 226495910 (s 1027620326 (l 1476415976)) (n 7 (l 1476415975) (s 327155752 (l 390070314)))))) (n 5 (n 226495909 (s 1031814630 (l 1497387816)) (n 6 (l 1509970727) (s 343937319 (l 457179177)))) (n 79693094 (n 343937318 (l 1514165030) (s 473956392 (l 591396906))) (n 7 (s 473956391 (l 608174121)) (n 104857640 (l 608174120) (s 121634858 (l 138412076))))))) (n 5 (n 79693093 (n 5 (s 1036008933 (l 1530942503)) (n 348131622 (l 1535136806) (s 478150696 (l 608174122)))) (n 6 (s 494927911 (l 641728553)) (n 121634855 (l 658505768) (n 8 (l 826277929) (s 138412073 (s 155189291 (l 171966509))))))) (n 29360166 (n 121634854 (s 499122214 (l 662700072)) (n 7 (s 679477287 (l 859832361)) (n 155189288 (l 876609576) (s 171966506 (l 188743724))))) (n 7 (n 155189287 (l 880803880) (s 188743721 (l 205520939))) (n 37748776 (s 188743720 (l 222298154)) (n 9 (l 222298153) (s 4194346 (s 4194348 (l 4194350))))))))))
def t17 : Tab := (n 12583203 (n 3 (n 50332771 (n 3 (n 226497315 (n 3 (s 1052792867 (l 2512440421)) (n 767573412 (l 2512440420) (s 1749057958 (l 3141585320)))) (n 4 (s 1749057957 (l 3510693927)) (n 545270437 (l 3510693926) (s 1107315175 (s 1598054633 (l 2034237483)))))) (n 171969892 (n 545270436 (s 1749057956 (l 3573611750)) (n 5 (l 3573611749) (s 1157649254 (s 1954576936 (l 2503999530))))) (n 5 (s 1157649253 (s 2009106727 (l 2973807337))) (n 377494118 (s 2009106726 (l 3057698408)) (n 7 (l 3057698407) (s 603989096 (l 759169066))))))) (n 4 (n 4 (n 4 (l 3573611749) (s 1157649253 (s 2155908583 (l 3049305961)))) (n 377494117 (s 2155908582 (l 3410024488)) (n 6 (l 3410024487) (s 692071719 (l 947912745))))) (n 125831461 (n 5 (s 2155908581 (l 3489717991)) (n 692071718 (l 3489717990) (s 1077953064 (l 1367343146)))) (n 6 (s 1077953063 (l 1480589353)) (n 230690279 (s 1480589352 (l 1900019754)) (n 8 (l 1900019753) (s 289407017 (s 356515883 (l 423624749))))))))) (n 41943844 (n 125831460 (n 377494116 (n 1157649252 (l 3573611748) (s 2193657894 (l 3527465960))) (n 5 (s 2193657893 (l 3640714919)) (n 713043814 (l 3640714918) (s 1115702376 (l 1388314666))))) (n 5 (n 713043813 (l 3678463654) (s 1161841447 (l 1614807081))) (n 243273766 (s 1161841446 (s 1690331432 (l 2134900778))) (n 7 (s 1690331431 (l 2269118505)) (n 360710184 (l 2269118504) (s 432013354 (l 507510828))))))) (n 5 (n 243273765 (n 5 (l 3678463653) (s 1199590182 (s 1765829480 (l 2193621034)))) (n 6 (s 1799383911 (l 2420113449)) (n 381687847 (l 2453667880) (s 507510825 (l 583008299))))) (n 88081766 (n 381687846 (s 1799383910 (l 2491438120)) (n 7 (l 2491438119) (s 541065256 (l 658505770)))) (n 7 (s 541065255 (l 692060201)) (n 113246248 (l 692060200) (s 138412074 (l 155189292)))))))) (n 4 (n 4 (n 4 (n 4 (s 2193657893 (l 3699436647)) (n 713043813 (l 3699436646) (s 1212173415 (l 1665138729)))) (n 243273765 (n 5 (l 3699436645) (s 1212173414 (s 1849716648 (l 2327838762)))) (n 6 (s 1849716647 (l 2537553961)) (n 406853863 (l 2537553960) (s 520093737 (l 616562731)))))) (n 88081765 (n 5 (s 1212173413 (s 1870688487 (l 2600468521))) (n 406853862 (s 1870688486 (l 2646639336)) (n 7 (l 2646639335) (s 591396904 (l 717226026))))) (n 6 (n 6 (l 2667610855) (s 591396903 (l 775946281))) (n 138412071 (l 775946280) (n 8 (l 977272873) (s 163577897 (s 188743723 (l 205520941)))))))) (n 33554981 (n 5 (n 406853861 (s 1883271398 (l 2696971560)) (n 6 (l 2717943079) (s 603985191 (l 801112105)))) (n 138412070 (n 603985190 (l 2730525990) (l 826277928)) (n 7 (s 826277927 (l 1061158953)) (n 188743720 (l 1061158952) (s 213909546 (l 239075372)))))) (n 6 (n 6 (s 838860839 (l 1086324777)) (n 188743719 (l 1111490600) (n 8 (l 1396703273) (s 239075369 (s 264241195 (l 289407021)))))) (n 46137383 (n 7 (s 1124073511 (l 1421869097)) (n 239075368 (l 1447034920) (s 289407018 (l 314572844)))) (n 8 (s 289407017 (l 339738667)) (n 54525993 (l 339738666) (s 4194347 (s 4194349 (l 4194351))))))))))
def t18 : Tab := (n 12583140 (n 33554980 (n 88081764 (n 243273764 (n 713043812 (s 2193657892 (l 3762353126)) (n 5 (l 3762353125) (s 1216368678 (s 1891660328 (l 2407530538))))) (n 5 (s 1216368677 (s 1954577703 (l 2722103337))) (n 411048230 (s 1954577702 (l 2843783144)) (n 7 (l 2843783143) (s 612368424 (l 746586154)))))) (n 5 (n 411048229 (s 1962966310 (l 2948641576)) (n 6 (l 2957030183) (s 620764903 (l 851443753)))) (n 142607654 (n 620764902 (l 2957030182) (l 859832360)) (n 7 (s 859832359 (l 1111490601)) (n 197132328 (l 1111490600) (s 230686762 (l 255852588))))))) (n 5 (n 142607653 (n 5 (s 1967160613 (l 2986390695)) (n 624959206 (l 2990584998) (l 880803880))) (n 6 (s 889192487 (l 1186988073)) (n 205520935 (l 1195376680) (n 8 (l 1514143785) (s 264241193 (s 297795627 (l 322961453))))))) (n 54525990 (n 205520934 (s 893386790 (l 1216348200)) (n 7 (s 1224736807 (l 1589641257)) (n 272629800 (l 1598029864) (s 331350058 (l 364904492))))) (n 7 (n 272629799 (l 1619001384) (s 339738665 (l 398458923))) (n 62914600 (s 339738664 (l 406847530)) (n 9 (l 406847529) (s 71303210 (s 4194348 (l 4194350))))))))) (n 5 (n 54525989 (n 5 (n 629153509 (l 3007362214) (s 905977703 (l 1224736809))) (n 209715238 (s 910172006 (l 1249902632)) (n 7 (s 1258291239 (l 1639972905)) (n 281018408 (l 1648361512) (s 348127274 (l 381681708)))))) (n 6 (n 6 (s 1275068455 (l 1677721641)) (n 289407015 (l 1702887464) (s 364904489 (l 432013355)))) (n 71303207 (n 7 (l 1719664679) (s 373293096 (l 448790570))) (n 8 (l 457179177) (s 79691817 (s 88080427 (l 4194349))))))) (n 20971558 (n 71303206 (n 293601318 (s 1287651366 (l 1736441896)) (n 7 (l 1753219111) (s 381681704 (l 465567786)))) (n 7 (s 390070311 (l 482345001)) (n 88080424 (l 490733608) (s 96469034 (l 104857644))))) (n 7 (n 88080423 (l 499122216) (s 104857641 (l 113246251))) (n 4194344 (s 104857640 (l 121634858)) (n 9 (l 121634857) (s 4194346 (s 4194348 (l 4194350)))))))))
def t19 : Tab := (n 3 (n 41943843 (n 3 (n 171969891 (n 3 (n 767573411 (l 2512440420) (s 1749061349 (l 3636524839))) (n 545270436 (s 1749061348 (l 3858831462)) (n 5 (l 3858831461) (s 1207981862 (s 2038464488 (l 2696937514)))))) (n 4 (n 4 (l 3858831461) (s 1207981861 (s 2306906407 (l 3300968233)))) (n 377494885 (s 2306906406 (l 3695241576)) (n 6 (l 3695241575) (s 734015399 (s 1019215913 (l 1220542507))))))) (n 125831460 (n 377494884 (n 1207981860 (l 3858831460) (s 2369824230 (l 3854627240))) (n 5 (s 2369824229 (l 4034989607)) (n 784348710 (l 4034989606) (s 1224755880 (l 1518338090))))) (n 5 (n 784348709 (l 4177595942) (s 1287672615 (l 1753219113))) (n 255856998 (s 1287672614 (s 1858106216 (l 2332033066))) (n 7 (s 1858106215 (l 2499805225)) (n 381681704 (l 2499805224) (s 465567786 (l 566231084)))))))) (n 4 (n 4 (n 4 (s 2369824229 (l 4257288295)) (n 784348709 (l 4257288294) (s 1375754215 (l 1828716585)))) (n 255856997 (n 5 (l 4257288293) (s 1375754214 (s 2046853224 (l 2545942570)))) (n 6 (s 2046853223 (l 2835349545)) (n 440409063 (l 2835349544) (s 574619689 (l 683671595)))))) (n 88081957 (n 5 (s 1375754213 (s 2118158119 (l 2948595753))) (n 440409062 (s 2118158118 (l 3061890344)) (n 7 (l 3061890343) (s 645922856 (l 796917802))))) (n 6 (n 6 (l 3120610599) (s 645922855 (l 855638057))) (n 146800679 (s 855638056 (l 1082130474)) (n 8 (l 1082130473) (s 180355113 (s 213909547 (l 230686765))))))))) (n 33554980 (n 88081956 (n 255856996 (n 784348708 (s 2369824228 (l 4295041062)) (n 5 (l 4295041061) (s 1413503526 (s 2155906088 (l 2650800170))))) (n 5 (s 1413503525 (s 2231405735 (l 3087007785))) (n 461381158 (s 2231405734 (l 3183527272)) (n 7 (l 3183527271) (s 683671592 (l 826277930)))))) (n 5 (n 461381157 (s 2269154470 (l 3313551720)) (n 6 (l 3368077671) (s 721431847 (l 935329833)))) (n 159386150 (n 721431846 (l 3368077670) (s 1010827304 (l 1220542506))) (n 7 (s 1010827303 (l 1296039977)) (n 218103848 (l 1296039976) (s 255852586 (l 289407020))))))) (n 5 (n 159386149 (n 5 (s 2269154469 (l 3426798759)) (n 742403366 (l 3426798758) (s 1048576040 (l 1262485546)))) (n 6 (s 1069547559 (l 1375731753)) (n 239075367 (l 1396703272) (n 8 (l 1757413417) (s 293601321 (s 331350059 (l 364904493))))))) (n 58720294 (n 239075366 (s 1069547558 (l 1434452008)) (n 7 (s 1455423527 (l 1837105193)) (n 314572840 (l 1858076712) (s 369098794 (l 406847532))))) (n 7 (n 314572839 (l 1895825448) (s 390070313 (l 444596267))) (n 71303208 (s 390070312 (l 465567786)) (n 9 (l 465567785) (s 79691818 (s 4194348 (l 4194350))))))))))
def t20 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (l 4295041061) (s 1413503525 (s 2290127463 (l 3204448297)))) (n 461381157 (s 2290127462 (l 3456161448)) (n 6 (l 3456161447) (s 754986599 (l 989855785))))) (n 159386149 (n 5 (s 2290127461 (l 3552633191)) (n 754986598 (l 3552633190) (s 1098907688 (l 1342177322)))) (n 6 (s 1098907687 (l 1451229225)) (n 251658279 (l 1451229224) (n 8 (l 1837105193) (s 310378537 (s 356515883 (l 390070317)))))))) (n 58720293 (n 5 (n 754986597 (l 3573604710) (s 1119889255 (l 1505755177))) (n 251658278 (s 1119889254 (l 1539309608)) (n 7 (s 1539309607 (l 1992294441)) (n 343932968 (l 1992294440) (s 411041834 (l 457179180)))))) (n 6 (n 6 (s 1560281127 (l 2046820393)) (n 343932967 (l 2080374824) (s 444596265 (l 511705131)))) (n 83886119 (n 7 (l 2101346343) (s 444596264 (l 545259562))) (n 8 (l 545259561) (s 96469033 (s 104857643 (l 4194349)))))))) (n 25165861 (n 5 (n 251658277 (n 5 (l 3586187621) (s 1132472166 (l 1577058344))) (n 6 (s 1589641255 (l 2122317865)) (n 356515879 (l 2134900776) (s 461373481 (l 536870955))))) (n 83886118 (n 356515878 (s 1602224166 (l 2172649512)) (n 7 (l 2185232423) (s 473956392 (l 587202602)))) (n 7 (s 473956391 (l 599785513)) (n 109051944 (l 599785512) (s 121634858 (l 130023468)))))) (n 6 (n 6 (n 6 (l 2214592551) (s 486539303 (l 616562729))) (n 109051943 (l 629145640) (n 8 (l 780140585) (s 134217769 (s 146800683 (l 155189293)))))) (n 29360167 (n 7 (s 641728551 (l 796917801)) (n 134217768 (l 809500712) (s 159383594 (l 171966508)))) (n 8 (s 159383593 (l 184549419)) (n 4194345 (l 184549418) (s 4194347 (s 4194349 (l 4194351)))))))))
def t21 : Tab := (n 12582948 (n 25165860 (n 58720292 (n 159386148 (n 461381156 (n 1413503524 (l 4295041060) (s 2353043942 (l 3594574888))) (n 5 (s 2353043941 (l 3720409639)) (n 759181862 (l 3720409638) (s 1140850728 (l 1421869098))))) (n 5 (n 759181861 (l 3842044454) (s 1203784487 (l 1585446953))) (n 255854886 (s 1203784486 (l 1694498856)) (n 7 (s 1694498855 (l 2181038121)) (n 364904488 (l 2181038120) (s 436207658 (l 490733612))))))) (n 5 (n 255854885 (n 5 (l 3842044453) (s 1207978790 (l 1749024808))) (n 6 (s 1753219111 (l 2315255849)) (n 369098791 (l 2319450152) (s 490733609 (l 570425387))))) (n 88080422 (n 369098790 (s 1753219110 (l 2373976104)) (n 7 (l 2378170407) (s 494927912 (l 624951338)))) (n 7 (s 494927911 (l 629145641)) (n 117440552 (l 629145640) (s 130023466 (l 138412076))))))) (n 5 (n 88080421 (n 5 (s 1212173093 (s 1778400615 (l 2394947625))) (n 373293094 (s 1782594918 (l 2424307752)) (n 7 (l 2428502055) (s 515899432 (l 650117162))))) (n 6 (n 6 (l 2453667879) (s 520093735 (l 675282985))) (n 121634855 (l 679477288) (n 8 (l 847249449) (s 150994985 (s 163577899 (l 171966509))))))) (n 33554470 (n 121634854 (n 524288038 (l 2478833702) (l 700448808)) (n 7 (s 704643111 (l 893386793)) (n 155189288 (l 897581096) (s 184549418 (l 197132332))))) (n 7 (n 155189287 (l 918552616) (s 188743721 (l 218103851))) (n 37748776 (s 188743720 (l 222298154)) (n 9 (l 222298153) (s 4194346 (s 4194348 (l 4194350))))))))) (n 5 (n 33554469 (n 5 (n 377487397 (s 1795177830 (l 2478833704)) (n 6 (l 2499805223) (s 532676647 (l 704643113)))) (n 125829158 (n 536870950 (l 2516582438) (l 721420328)) (n 7 (s 725614631 (l 922746921)) (n 163577896 (l 926941224) (s 192938026 (l 205520940)))))) (n 6 (n 6 (s 738197543 (l 952107049)) (n 167772199 (l 968884264) (s 205520937 (l 234881067)))) (n 41943079 (n 7 (l 981467175) (s 209715240 (l 247463978))) (n 8 (l 251658281) (s 46137385 (s 4194347 (l 4194349))))))) (n 4194342 (n 41943078 (n 171966502 (s 750780454 (l 989855784)) (n 7 (l 1002438695) (s 218103848 (l 255852586)))) (n 7 (n 222298151 (l 1304428584) (s 268435497 (l 306184235))) (n 50331688 (s 272629800 (l 318767146)) (s 54525994 (s 4194348 (l 4194350)))))) (n 7 (n 50331687 (n 7 (l 1325400103) (s 281018408 (l 327155754))) (n 8 (l 339738665) (s 58720297 (s 62914603 (l 4194349))))) (n 4194344 (s 58720296 (s 67108906 (l 71303212))) (n 9 (s 67108905 (l 75497515)) (n 4194346 (l 75497514) (s 4194348 (s 4194350 (l 4194352))))))))))
def t22 : Tab := (n 33554979 (n 3 (n 125831459 (n 3 (n 545270435 (n 3 (s 2512440419 (l 5826017381)) (n 1749061348 (l 5826017380) (s 4081134630 (l 6832631848)))) (n 4 (s 4081134629 (l 7726037031)) (n 1207985253 (l 7726037030) (s 2432737319 (s 3493909865 (l 4320133163)))))) (n 377494884 (n 1207985252 (s 4081134628 (l 8057400294)) (n 5 (l 8057400293) (s 2655040550 (s 4169205160 (l 5335154730))))) (n 5 (s 2655040549 (s 4370533927 (l 6232832489))) (n 834681318 (s 4370533926 (l 6232839016)) (n 7 (l 6232839015) (s 1308643432 (l 1627389994))))))) (n 4 (n 4 (n 4 (l 8057400293) (s 2655040549 (s 4622200807 (l 6509660201)))) (n 834681317 (s 4622200806 (l 7252065704)) (n 6 (l 7252065703) (s 1480613735 (l 1996488745))))) (n 255857765 (n 5 (s 4622200805 (l 7415659111)) (n 1480613734 (l 7415659110) (s 2223016488 (l 2776629290)))) (n 6 (s 2223016487 (l 3061841961)) (n 482352743 (s 3061841960 (l 3946840106)) (n 8 (l 3946840105) (s 612368425 (s 746586155 (l 889192493))))))))) (n 88081956 (n 255857764 (n 834681316 (n 2655040548 (l 8057400292) (s 4836114470 (l 7554061928))) (n 5 (s 4836114469 (l 7826700903)) (n 1539337254 (l 7826700902) (s 2382402152 (l 2910847018))))) (n 5 (n 1539337253 (l 8090942054) (s 2558566951 (l 3401580585))) (n 532685286 (s 2558566950 (s 3632323944 (l 4475322410))) (n 7 (s 3632323943 (l 4789895209)) (n 746586152 (l 4789895208) (s 914358314 (l 1077936172))))))) (n 5 (n 532685285 (n 5 (l 8090942053) (s 2642453030 (s 3745573992 (l 4647288874)))) (n 6 (s 3829460071 (l 5213519913)) (n 801124711 (l 5213519912) (s 1027604521 (l 1249902635))))) (n 171969382 (n 801124710 (s 3829460070 (l 5398153960)) (n 7 (l 5398153959) (s 1111490600 (l 1350565930)))) (n 7 (s 1111490599 (l 1434452009)) (n 234881064 (l 1434452008) (s 285212714 (l 327155756)))))))) (n 4 (n 4 (n 4 (n 4 (s 4836114469 (l 8128696359)) (n 1539337253 (l 8128696358) (s 2722145383 (l 3539992617)))) (n 532685285 (n 5 (l 8128696357) (s 2722145382 (s 3967873064 (l 4877975594)))) (n 6 (s 3967873063 (l 5356126249)) (n 847263271 (l 5356126248) (s 1086324777 (l 1308622891)))))) (n 171969381 (n 5 (s 2722145381 (s 4081123751 (l 5666504745))) (n 847263270 (s 4081123750 (l 5800813608)) (n 7 (l 5800813607) (s 1249902632 (l 1480589354))))) (n 6 (n 6 (l 5964391463) (s 1249902631 (l 1644167209))) (n 281018407 (l 1644167208) (n 8 (l 2080374825) (s 343932969 (s 398458923 (l 440401965)))))))) (n 58721317 (n 5 (n 847263269 (s 4118872486 (l 6023113960)) (n 6 (l 6136360167) (s 1291866407 (l 1702887465)))) (n 281018406 (n 1291866406 (l 6178303206) (l 1816133672)) (n 7 (s 1816133671 (l 2323644457)) (n 385876008 (l 2323644456) (s 457179178 (l 511705132)))))) (n 6 (n 6 (s 1858076711 (l 2382364713)) (n 385876007 (l 2424307752) (n 8 (l 3045064745) (s 499122217 (s 570425387 (l 624951341)))))) (n 92274727 (n 7 (s 2466250791 (l 3103785001)) (n 499122216 (l 3145728040) (s 612368426 (l 683671596)))) (n 8 (s 612368425 (l 725614635)) (n 109051945 (l 725614634) (s 117440555 (s 4194349 (l 4194351))))))))))
def t23 : Tab := (n 25165860 (n 58721316 (n 171969380 (n 532685284 (n 1539337252 (s 4836114468 (l 8392949926)) (n 5 (l 8392949925) (s 2759898150 (s 4068540456 (l 5104468010))))) (n 5 (s 2759898149 (s 4332785383 (l 5863637033))) (n 885012582 (s 4332785382 (l 6111196584)) (n 7 (l 6111196583) (s 1312817192 (l 1568669738)))))) (n 5 (n 885012581 (s 4437642982 (l 6337694696)) (n 6 (l 6442552295) (s 1350587495 (l 1795162153)))) (n 293606118 (n 1350587494 (l 6442552294) (l 1900019752)) (n 7 (s 1900019751 (l 2445279273)) (n 406847528 (l 2445279272) (s 486539306 (l 549453868))))))) (n 5 (n 293606117 (n 5 (s 4437642981 (l 6543219751)) (n 1388336230 (l 6543219750) (l 1967128616))) (n 6 (s 2000683047 (l 2600468521)) (n 444596263 (l 2634022952) (n 8 (l 3330277417) (s 549453865 (s 637534251 (l 700448813))))))) (n 104857638 (n 444596262 (s 2000683046 (l 2701131816)) (n 7 (s 2734686247 (l 3485466665)) (n 587202600 (l 3519021096) (s 700448810 (l 788529196))))) (n 7 (n 587202599 (l 3586129960) (s 738197545 (l 851443755))) (n 130023464 (s 738197544 (l 889192490)) (n 9 (l 889192489) (s 146800682 (s 155189292 (l 4194350))))))))) (n 5 (n 104857637 (n 5 (n 1400919141 (l 6589357094) (s 2034261543 (l 2692743209))) (n 457179174 (s 2046844454 (l 2785017896)) (n 7 (s 2797600807 (l 3607101481)) (n 608174120 (l 3619684392) (s 729808938 (l 826277932)))))) (n 6 (n 6 (s 2831155239 (l 3703570473)) (n 620757031 (l 3770679336) (s 788529193 (l 918552619)))) (n 142606375 (n 7 (l 3804233767) (s 801112104 (l 977272874))) (n 8 (l 989855785) (s 167772201 (s 184549419 (l 192938029))))))) (n 37748774 (n 142606374 (n 633339942 (s 2864709670 (l 3833593896)) (n 7 (l 3867148327) (s 822083624 (l 1006633002)))) (n 7 (s 834666535 (l 1040187433)) (n 180355112 (l 1052770344) (s 205520938 (l 222298156))))) (n 7 (n 180355111 (l 1073741864) (s 218103849 (l 243269675))) (n 41943080 (s 218103848 (l 255852586)) (n 9 (l 255852585) (s 4194346 (s 4194348 (l 4194350)))))))))
def t24 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 8392949925) (s 2759898149 (s 4534116519 (l 6186598441)))) (n 885012581 (s 4534116518 (l 6731963432)) (n 6 (l 6731963431) (s 1409309223 (l 1891631145))))) (n 293606117 (n 5 (s 4534116517 (l 6933297447)) (n 1409309222 (l 6933297446) (l 2092957736))) (n 6 (s 2092957735 (l 2768240681)) (n 465567783 (l 2768240680) (n 8 (l 3514826793) (s 583008297 (s 679477291 (l 750780461)))))))) (n 104857637 (n 5 (n 1409309221 (l 7113652518) (s 2151712615 (l 2864709673))) (n 465567782 (s 2151712614 (l 3045064744)) (n 7 (s 3045064743 (l 3921674281)) (n 641728552 (l 3921674280) (s 775946282 (l 880803884)))))) (n 6 (n 6 (s 3103784999 (l 4018143273)) (n 641728551 (l 4076863528) (s 834666537 (l 977272875)))) (n 150994983 (n 7 (l 4135583783) (s 834666536 (l 1035993130))) (n 8 (l 1035993129) (s 180355113 (s 197132331 (l 205520941)))))))) (n 37748773 (n 5 (n 465567781 (n 5 (l 7113652517) (s 2172684134 (l 3137339432))) (n 6 (s 3158310951 (l 4152361001)) (n 662700071 (l 4173332520) (s 868220969 (l 1019215915))))) (n 150994982 (n 662700070 (s 3179282470 (l 4265607208)) (n 7 (l 4286578727) (s 889192488 (l 1111490602)))) (n 7 (s 889192487 (l 1132462121)) (n 201326632 (l 1132462120) (s 230686762 (l 247463980)))))) (n 6 (n 6 (n 6 (l 4341104679) (s 910164007 (l 1166016553))) (n 201326631 (l 1186988072) (s 251658281 (l 281018411)))) (n 50331687 (n 7 (l 1207959591) (s 251658280 (l 301989930))) (n 8 (l 301989929) (s 54525993 (s 4194347 (l 4194349)))))))) (n 16777253 (n 5 (n 150994981 (n 5 (s 2181072741 (s 3200291367 (l 4290773033))) (n 671088678 (s 3208679974 (l 4366270504)) (n 7 (l 4374659111) (s 922746920 (l 1157627946))))) (n 6 (n 6 (l 4429185063) (s 931135527 (l 1212153897))) (n 209715239 (l 1220542504) (s 264241193 (l 293601323))))) (n 50331686 (n 209715238 (n 939524134 (l 4458545190) (l 1254096936)) (n 7 (l 1262485543) (s 272629800 (l 327155754)))) (n 7 (n 272629799 (l 1648361512) (s 335544361 (l 390070315))) (n 62914600 (s 335544360 (l 398458922)) (s 67108906 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 1283457063) (n 281018407 (l 1681915944) (s 348127273 (l 402653227)))) (n 62914599 (n 7 (l 1702887463) (s 356515880 (l 423624746))) (n 8 (l 432013353) (s 75497513 (s 79691819 (l 4194349)))))) (n 4194343 (n 7 (n 364904487 (l 2210398248) (s 444596265 (l 511705131))) (n 75497512 (s 452984872 (l 532676650)) (s 88080426 (s 92274732 (l 4194350))))) (n 8 (s 88080425 (s 100663339 (l 104857645))) (n 4194345 (l 100663338) (n 10 (l 113246251) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t25 : Tab := (n 16777252 (n 37748772 (n 104857636 (n 293606116 (n 885012580 (s 2759898148 (s 4659951142 (l 7025574440))) (n 5 (s 4659951141 (l 7386289127)) (n 1472225702 (l 7386289126) (s 2185232424 (l 2713714730))))) (n 5 (n 1472225701 (l 7629558758) (s 2311098535 (l 3007316009))) (n 469770086 (s 2311098534 (l 3250585640)) (n 7 (s 3250585639 (l 4185915433)) (n 675282984 (l 4185915432) (s 826277930 (l 939524140))))))) (n 5 (n 469770085 (n 5 (l 7629558757) (s 2374013094 (l 3342860328))) (n 6 (s 3405774887 (l 4424990761)) (n 738197543 (l 4487905320) (s 918552617 (l 1086324779))))) (n 155189286 (n 738197542 (s 3405774886 (l 4580180008)) (n 7 (l 4643094567) (s 981467176 (l 1178599466)))) (n 7 (s 981467175 (l 1241514025)) (n 213909544 (l 1241514024) (s 247463978 (l 264241196))))))) (n 5 (n 155189285 (n 5 (s 2378207397 (s 3443579175 (l 4567597097))) (n 742391846 (s 3447773478 (l 4869586984)) (n 7 (l 4869586983) (s 1015021608 (l 1228931114))))) (n 6 (n 6 (l 4970250279) (s 1019215911 (l 1325400105))) (n 218103847 (l 1329594408) (s 281018409 (l 314572843))))) (n 54525990 (n 218103846 (n 1023410214 (l 5003804710) (l 1363148840)) (n 7 (s 1367343143 (l 1740636201)) (s 285212712 (s 348127274 (l 381681708))))) (n 7 (n 285212711 (l 1778384936) (s 352321577 (l 415236139))) (n 67108904 (s 352321576 (l 419430442)) (n 9 (l 419430441) (s 71303210 (s 4194348 (l 4194350))))))))) (n 5 (n 54525989 (n 5 (n 746586149 (s 3464550694 (l 5016387624)) (n 6 (l 5041553447) (s 1035993127 (l 1375731753)))) (n 222298150 (n 1040187430 (l 5058330662) (l 1396703272)) (n 7 (s 1400897575 (l 1790967849)) (s 297795624 (s 364904490 (l 398458924)))))) (n 6 (n 6 (s 1417674791 (l 1841299497)) (n 301989927 (l 1862271016) (s 381681705 (l 448790571)))) (n 71303207 (n 7 (l 1879048231) (s 385876008 (l 465567786))) (n 8 (l 469762089) (s 83886121 (s 88080427 (l 4194349))))))) (n 20971558 (n 71303206 (n 306184230 (s 1434452006 (l 1895825448)) (n 7 (l 1912602663) (s 398458920 (l 482345002)))) (n 7 (n 402653223 (l 2491416616) (s 499122217 (l 583008299))) (n 88080424 (s 503316520 (l 599785514)) (s 100663338 (s 104857644 (l 4194350)))))) (n 7 (n 88080423 (n 7 (l 2524971047) (s 515899432 (l 616562730))) (n 8 (l 633339945) (s 104857641 (s 117440555 (l 121634861))))) (n 4194344 (s 104857640 (s 121634858 (l 134217772))) (n 9 (s 121634857 (l 138412075)) (n 4194346 (l 138412074) (s 4194348 (s 4194350 (l 4194352))))))))))
def t26 : Tab := (n 5 (n 20971557 (n 5 (n 226492453 (n 5 (s 3477133605 (l 5087774375)) (n 1052770342 (l 5100357286) (l 1430257704))) (n 6 (s 1447034919 (l 1895825449)) (n 310378535 (l 1912602664) (s 398458921 (l 469762091))))) (n 75497510 (n 314572838 (s 1459617830 (l 1946157096)) (n 7 (l 1958740007) (s 411041832 (l 503316522)))) (n 7 (n 415236135 (l 2562719784) (s 515899433 (l 608174123))) (n 92274728 (s 520093736 (l 620757034)) (s 104857642 (s 109051948 (l 4194350))))))) (n 6 (n 6 (n 6 (l 1988100135) (n 423624743 (l 2613051432) (s 532676649 (l 629145643)))) (n 96469031 (n 7 (l 2642411559) (s 545259560 (l 658505770))) (n 8 (l 671088681) (s 113246249 (s 125829163 (l 130023469)))))) (n 25165863 (n 7 (s 553648167 (l 687865897)) (n 117440552 (l 696254504) (s 134217770 (l 146800684)))) (n 8 (s 138412073 (l 155189291)) (n 4194345 (l 159383594) (s 4194347 (s 4194349 (l 4194351)))))))) (n 4194342 (n 25165862 (n 100663334 (n 432013350 (s 2013265958 (l 2663383080)) (n 7 (l 2688548903) (s 557842472 (l 679477290)))) (n 7 (s 566231079 (l 704643113)) (n 121634856 (l 713031720) (s 138412074 (l 150994988))))) (n 7 (n 125829159 (l 725614632) (s 146800681 (l 163577899))) (n 29360168 (s 150994984 (l 171966506)) (n 9 (l 176160809) (s 4194346 (s 4194348 (l 4194350))))))) (n 7 (n 29360167 (n 7 (l 738197543) (s 155189288 (l 176160810))) (n 8 (l 184549417) (s 33554473 (s 4194347 (l 4194349))))) (n 4194344 (n 33554472 (l 188743720) (s 37748778 (l 4194348))) (n 9 (s 37748777 (l 41943083)) (n 4194346 (l 41943082) (s 4194348 (s 4194350 (l 4194352)))))))))
def t27 : Tab := (n 2 (n 2 (n 2 (n 2 (n 2 (s 12583651 (l 88083493)) (n 12583587 (l 92278372) (s 79694309 (l 264246439)))) (n 12583523 (n 3 (s 92278371 (l 440413989)) (n 83889124 (l 440413988) (s 322968550 (l 675294184)))) (n 4 (s 331359013 (l 859847655)) (n 71305189 (l 859851750) (s 205524647 (s 339743849 (l 457179179))))))) (n 12583459 (n 3 (n 83889123 (l 440414180) (s 360719205 (l 868236391))) (n 75499940 (s 360719204 (l 1019235878)) (n 5 (l 1019235877) (s 255857702 (s 473963880 (l 650117162)))))) (n 4 (n 4 (l 1023430245) (s 264247717 (s 608184295 (l 868234217)))) (n 62916133 (s 608186982 (l 1086341672)) (n 6 (l 1086345319) (s 155191847 (s 230686761 (l 306184235)))))))) (n 12583395 (n 3 (n 75499939 (n 3 (s 440414179 (l 1409317157)) (n 360719396 (l 1409317156) (s 1027624614 (l 1774218984)))) (n 4 (s 1040208869 (l 2189463655)) (n 289413605 (l 2189467814) (s 616573031 (s 885011689 (l 1128267819)))))) (n 67110820 (n 289413604 (s 1040208868 (l 2285936998)) (n 5 (l 2285936997) (s 734016614 (s 1145062824 (l 1455423530))))) (n 5 (s 734016613 (s 1388337127 (l 1807772649))) (n 197135910 (s 1388337126 (l 2155905576)) (n 7 (l 2155905575) (s 322966376 (l 423624746))))))) (n 4 (n 4 (n 4 (l 2290131365) (s 738210981 (s 1312839719 (l 1816161385)))) (n 205525541 (s 1421892070 (l 2151711976)) (n 6 (l 2281736615) (s 415242727 (l 549453865))))) (n 54527141 (n 5 (s 1426086373 (l 2285930983)) (n 419438694 (l 2315291110) (s 675293288 (l 809500714)))) (n 6 (s 696266791 (l 943718441)) (n 113247975 (s 1010843688 (l 1212153898)) (n 8 (l 1346371625) (s 155189289 (s 205520939 (l 272629805)))))))))) (n 12583331 (n 3 (n 67110819 (n 3 (n 360719395 (l 1409317924) (s 1052792101 (l 2206241191))) (n 289413796 (s 1052792100 (l 2369825126)) (n 5 (l 2369825125) (s 742405350 (s 1161840296 (l 1488977962)))))) (n 4 (n 4 (l 2390797221) (s 754989413 (s 1451252647 (l 1916826217)))) (n 226497125 (s 1451255654 (l 2378207080)) (n 6 (l 2378211623) (s 423631463 (s 566231081 (l 708837419))))))) (n 58721764 (n 226497124 (n 754989412 (l 2390797220) (s 1535141926 (l 2386595816))) (n 5 (s 1535141925 (l 2638259815)) (n 511713830 (l 2638259814) (s 725625704 (l 893386794))))) (n 5 (n 511713829 (l 2650842918) (s 880817639 (l 1086324777))) (n 146803110 (s 880817638 (s 1279282280 (l 1480589354))) (n 7 (s 1279282279 (l 1681915945)) (n 213909544 (l 1681915944) (s 272629802 (l 339738668)))))))) (n 4 (n 4 (n 4 (s 1539336293 (l 2655037351)) (n 515908197 (l 2680203494) (s 847263271 (l 1094713385)))) (n 155192421 (n 5 (l 2684397797) (s 910178214 (s 1308643048 (l 1556086826)))) (n 6 (s 1375752743 (l 1820327977)) (n 272633959 (l 1887464744) (s 339738665 (l 406847531)))))) (n 46138213 (n 5 (s 914372517 (s 1379947111 (l 1795162153))) (n 285217830 (s 1405112934 (l 1929408424)) (n 7 (l 1983934375) (s 406847528 (l 473956394))))) (n 6 (n 6 (l 1988128743) (s 440409127 (l 541065257))) (n 79691815 (s 608174120 (l 675282986)) (n 8 (l 742391849) (s 104857641 (s 138412075 (l 4194349))))))))))
def t28 : Tab := (n 12583267 (n 3 (n 58721763 (n 3 (n 289413795 (n 3 (s 1409317923 (l 3561035557)) (n 1052792868 (l 3561035556) (s 2411768806 (l 4001429480)))) (n 4 (s 2462104421 (l 4701893927)) (n 767572645 (l 4701903398) (s 1468030183 (s 1958769897 (l 2436890667)))))) (n 226497316 (n 767572644 (s 2462104420 (l 5003894502)) (n 5 (l 5003894501) (s 1606446822 (s 2495649512 (l 3107979306))))) (n 5 (s 1606446821 (s 2827007591 (l 3854624297))) (n 520102566 (s 2827007590 (l 4316006696)) (n 7 (l 4316006695) (s 742403176 (l 926941226))))))) (n 4 (n 4 (n 4 (l 5041643813) (s 1627418917 (s 2852173991 (l 3871401769)))) (n 532686437 (s 2952840166 (l 4508947880)) (n 6 (l 4672532071) (s 935344423 (l 1178599465))))) (n 171969701 (n 5 (s 2990588901 (l 4735447207)) (n 935346470 (l 4899025062) (s 1447057000 (l 1723858986)))) (n 6 (s 1447059495 (l 2021654569)) (n 281022695 (s 2051047464 (l 2621440042)) (n 8 (l 2688548905) (s 356515881 (s 440401963 (l 541065261))))))))) (n 50332772 (n 171969700 (n 532686436 (n 1627418916 (l 5041643812) (s 3003172134 (l 4555085992))) (n 5 (s 3003172133 (l 4974524263)) (n 1006649830 (l 4974524262) (s 1455445736 (l 1740636202))))) (n 5 (n 1006649829 (l 4995496102) (s 1635804327 (l 2101346345))) (n 343938470 (s 1635804326 (s 2353040616 (l 2860515370))) (n 7 (s 2353040615 (l 3091202089)) (n 448790568 (l 3091202088) (s 541065258 (l 641728556))))))) (n 5 (n 343938469 (n 5 (l 5008079013) (s 1648387430 (s 2327874984 (l 2839543850)))) (n 6 (s 2428539239 (l 3204448297)) (n 541073511 (l 3305158184) (s 641728553 (l 742391851))))) (n 104859238 (n 541073510 (s 2441122150 (l 3317741288)) (n 7 (l 3380655847) (s 742391848 (l 843055146)))) (n 7 (s 742391847 (l 943718441)) (n 138412072 (l 943718440) (s 171966506 (l 205520940)))))))) (n 4 (n 4 (n 4 (n 4 (s 3007367397 (l 5016467943)) (n 1010844197 (l 5079387238) (s 1652581863 (l 2105540649)))) (n 348132837 (n 5 (l 5096164453) (s 1673553638 (s 2466288616 (l 3007316010)))) (n 6 (s 2499843495 (l 3405774889)) (n 532684967 (l 3439380200) (s 650117161 (l 775946283)))))) (n 113248293 (n 5 (s 1677747941 (s 2520815335 (l 3422552105))) (n 566239718 (s 2537592550 (l 3556822504)) (n 7 (l 3586182631) (s 780140584 (l 910164010))))) (n 6 (n 6 (l 3607154471) (s 813706535 (l 1044381737))) (n 171966503 (l 1077936168) (n 8 (l 1346371625) (s 205520937 (s 239075371 (l 272629805)))))))) (n 37749349 (n 5 (n 570434021 (s 2562758630 (l 3594571816)) (n 6 (l 3678458663) (s 817900903 (l 1048576041)))) (n 188746790 (n 838872422 (l 3686847270) (l 1115684904)) (n 7 (s 1149239335 (l 1447034921)) (n 239075368 (l 1480589352) (s 272629802 (l 306184236)))))) (n 6 (n 6 (s 1153443431 (l 1451229225)) (n 272629799 (l 1518338088) (n 8 (l 1916796969) (s 306184233 (s 339738667 (l 373293101)))))) (n 54525991 (n 7 (s 1522532391 (l 1920991273)) (n 339738664 (l 1954545704) (s 373293098 (l 406847532)))) (n 8 (s 406847529 (l 440401963)) (n 71303209 (l 473956394) (s 4194347 (s 4194349 (l 4194351))))))))))
def t29 : Tab := (n 3 (n 50332771 (n 3 (n 226497315 (n 3 (n 1052792867 (l 3561038948) (s 2512437029 (l 4785781479))) (n 767573412 (s 2512437028 (l 5255557542)) (n 5 (l 5255557541) (s 1648390502 (s 2537593640 (l 3250585642)))))) (n 4 (n 4 (l 5318475365) (s 1698725349 (s 3057697767 (l 4097897961)))) (n 545269669 (s 3091258470 (l 4924189928)) (n 6 (l 4924198759) (s 952121959 (s 1220542505 (l 1514143787))))))) (n 171969892 (n 545269668 (n 1698725348 (l 5318475364) (s 3309363494 (l 4999688552))) (n 5 (s 3309363493 (l 5561738727)) (n 1065371494 (l 5561738726) (s 1547721896 (l 1891631146))))) (n 5 (n 1065371493 (l 5641432230) (s 1765830439 (l 2311061545))) (n 352327206 (s 1765830438 (s 2554370600 (l 3179282474))) (n 7 (s 2554370599 (l 3359637545)) (n 465567784 (l 3359637544) (s 574619690 (l 708837420)))))))) (n 4 (n 4 (n 4 (s 3347112805 (l 5679180199)) (n 1086343589 (l 5830178470) (s 1790996839 (l 2327838761)))) (n 364910885 (n 5 (l 5867927205) (s 1870690918 (s 2726339688 (l 3330277418)))) (n 6 (s 2806035495 (l 3745513513)) (n 587211559 (l 3879792680) (s 717226025 (l 859832363)))))) (n 125831269 (n 5 (s 1908439653 (s 2915087975 (l 3766485033))) (n 599795750 (s 2994779750 (l 4181785448)) (n 7 (l 4232117095) (s 864026664 (l 1010827306))))) (n 6 (n 6 (l 4269866407) (s 893401127 (l 1161822249))) (n 180355111 (s 1212153896 (l 1463812138)) (n 8 (l 1514143785) (s 222298153 (s 272629803 (l 306184237))))))))) (n 41943844 (n 125831268 (n 364910884 (n 1086343588 (s 3347112804 (l 5888900198)) (n 5 (l 5888900197) (s 1921022886 (s 2772477800 (l 3359637546))))) (n 5 (s 1921022885 (s 3057695719 (l 3988783145))) (n 645933286 (s 3057695718 (l 4383114920)) (n 7 (l 4383114919) (s 872415272 (l 1035993130)))))) (n 5 (n 645933285 (s 3078667558 (l 4433447528)) (n 6 (l 4513140327) (s 994065383 (l 1233125417)))) (n 222301542 (n 994065382 (l 4534111846) (s 1363148840 (l 1631584298))) (n 7 (s 1363148839 (l 1732247593)) (n 272629800 (l 1732247592) (s 322961450 (l 373293100))))))) (n 5 (n 222301541 (n 5 (s 3091250469 (l 4576055655)) (n 1006648486 (l 4597027174) (s 1375731752 (l 1652555818)))) (n 6 (s 1426081319 (l 1832910889)) (n 322961447 (l 1883242536) (n 8 (l 2353004585) (s 373293097 (s 423624747 (l 473956397))))))) (n 71303206 (n 322961446 (s 1438664230 (l 1895825448)) (n 7 (s 1946157095 (l 2453667881)) (n 423624744 (l 2503999528) (s 473956394 (l 524288044))))) (n 7 (n 423624743 (l 2516582440) (s 524288041 (l 574619691))) (n 88080424 (s 524288040 (l 624951338)) (n 9 (l 624951337) (s 104857642 (s 4194348 (l 4194350))))))))))
def t30 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (l 5951816677) (s 1925218149 (s 3099639399 (l 4064280617)))) (n 650127653 (s 3162557734 (l 4609610792)) (n 6 (l 4697697511) (s 1010842919 (l 1258291241))))) (n 226495909 (n 5 (s 3175140645 (l 4899024935)) (n 1027620326 (l 4915802150) (s 1459617832 (l 1753219114)))) (n 6 (s 1476415975 (l 1950351401)) (n 327155751 (l 1967128616) (n 8 (l 2470445097) (s 390070313 (s 457179179 (l 507510829)))))))) (n 79693093 (n 5 (n 1031814629 (l 4949356966) (s 1497387815 (l 1979711529))) (n 343937318 (s 1509970726 (l 2063597608)) (n 7 (s 2080374823 (l 2688548905)) (n 457179176 (l 2705326120) (s 524288042 (l 591396908)))))) (n 6 (n 6 (s 2101364711 (l 2717909033)) (n 473956391 (l 2801795112) (s 591396905 (l 658505771)))) (n 104857639 (n 7 (l 2822766631) (s 608174120 (l 725614634))) (n 8 (l 742391849) (s 121634857 (s 138412075 (l 4194349)))))))) (n 29360165 (n 5 (n 348131621 (n 5 (l 4970328485) (s 1530942502 (l 2101346344))) (n 6 (s 2151704871 (l 2835349545)) (n 478150695 (l 2885681192) (s 608174121 (l 692060203))))) (n 121634854 (n 494927910 (s 2168482086 (l 2923429928)) (n 7 (l 2956984359) (s 641728552 (l 775946282)))) (n 7 (s 658505767 (l 809500713)) (n 138412072 (l 826277928) (s 155189290 (l 171966508)))))) (n 6 (n 6 (n 6 (l 3007341927) (s 662700071 (l 826277929))) (n 155189287 (l 859832360) (n 8 (l 1061158953) (s 171966505 (s 188743723 (l 205520941)))))) (n 37748775 (n 7 (s 864026663 (l 1077936169)) (n 188743720 (l 1094713384) (s 205520938 (l 222298156)))) (n 8 (s 222298153 (l 239075371)) (n 4194345 (l 255852586) (s 4194347 (s 4194349 (l 4194351)))))))))
def t31 : Tab := (n 41943843 (n 3 (n 171969891 (n 3 (n 767573411 (n 3 (s 3561038947 (l 8334247717)) (n 2512440420 (l 8334247716) (s 5381388454 (l 8665570984)))) (n 4 (s 5603698469 (l 10230078631)) (n 1749057957 (l 10481752678) (s 3141585319 (s 4290838889 (l 5389680683)))))) (n 545270436 (n 1749057956 (s 5603698468 (l 11127684134)) (n 5 (l 11127684133) (s 3510693926 (s 5335238376 (l 6681526314))))) (n 5 (s 3510693925 (s 5997953639 (l 8048992809))) (n 1107315174 (s 5997953638 (l 8954980776)) (n 7 (l 8954980775) (s 1598054632 (l 2034237482))))))) (n 4 (n 4 (n 4 (l 11341597797) (s 3573611749 (s 6157339303 (l 8199990185)))) (n 1157649253 (s 6329316326 (l 9630273128)) (n 6 (l 9814838631) (s 1954576935 (l 2503999529))))) (n 377494117 (n 5 (s 6543225829 (l 10313964647)) (n 2009106726 (l 10641120358) (s 2973807336 (l 3674210346)))) (n 6 (s 3057698407 (l 4064280617)) (n 603989095 (s 4253091880 (l 5255462954)) (n 8 (l 5557452841) (s 759169065 (s 926941227 (l 1128267821))))))))) (n 125831460 (n 377494116 (n 1157649252 (n 3573611748 (l 11341597796) (s 6622918182 (l 9756104360))) (n 5 (s 6622918181 (l 10938918055)) (n 2155908582 (l 10938918054) (s 3049305960 (l 3711959082))))) (n 5 (n 2155908581 (l 11052168742) (s 3410024487 (l 4370464809))) (n 692071718 (s 3410024486 (s 4806748456 (l 5876219946))) (n 7 (s 4806748455 (l 6345981993)) (n 947912744 (l 6345981992) (s 1145045034 (l 1363148844))))))) (n 5 (n 692071717 (n 5 (l 11089917477) (s 3489717990 (s 4991299560 (l 5955911722)))) (n 6 (s 5104550951 (l 6798966825)) (n 1077953063 (l 7025569832) (s 1367343145 (l 1589641259))))) (n 230690278 (n 1077953062 (s 5217797158 (l 7252063976)) (n 7 (l 7335950055) (s 1480589352 (l 1816133674)))) (n 7 (s 1480589351 (l 1900019753)) (n 289407016 (l 1900019752) (s 356515882 (l 423624748)))))))) (n 4 (n 4 (n 4 (n 4 (s 6660670949 (l 11039585447)) (n 2193657893 (l 11303838438) (s 3527465959 (l 4471128105)))) (n 713043813 (n 5 (l 11484193509) (s 3640714918 (s 5238766568 (l 6312427562)))) (n 6 (s 5389767143 (l 7117733929)) (n 1115702375 (l 7314981928) (s 1388314665 (l 1648361515)))))) (n 243273765 (n 5 (s 3678463653 (s 5540763111 (l 7289700393))) (n 1161841446 (s 5633037798 (l 7856052264)) (n 7 (l 7935744039) (s 1614807080 (l 1946157098))))) (n 6 (n 6 (l 8002853671) (s 1690331431 (l 2134900777))) (n 360710183 (l 2269118504) (n 8 (l 2839543849) (s 432013353 (s 507510827 (l 574619693)))))))) (n 88081765 (n 5 (n 1199590181 (s 5670787366 (l 7927356840)) (n 6 (l 8187406247) (s 1765829479 (l 2193621033)))) (n 381687846 (n 1799383910 (l 8225154982) (l 2420113448)) (n 7 (s 2453667879 (l 3074424873)) (n 507510824 (l 3107979304) (s 583008298 (l 658505772)))))) (n 6 (n 6 (s 2491438119 (l 3149922345)) (n 541065255 (l 3258974248) (n 8 (l 4064280617) (s 658505769 (s 734003243 (l 809500717)))))) (n 113246247 (n 7 (s 3296722983 (l 4139778089)) (n 692060200 (l 4215275560) (s 809500714 (l 884998188)))) (n 8 (s 843055145 (l 960495659)) (n 138412073 (l 994050090) (s 155189291 (s 4194349 (l 4194351))))))))))
def t32 : Tab := (n 33554980 (n 88081764 (n 243273764 (n 713043812 (n 2193657892 (s 6660670948 (l 11580667046)) (n 5 (l 11580667045) (s 3699436646 (s 5352014568 (l 6467616810))))) (n 5 (s 3699436645 (s 5742094567 (l 7625244713))) (n 1212173414 (s 5742094566 (l 8204186408)) (n 7 (l 8204186407) (s 1665138728 (l 2000683050)))))) (n 5 (n 1212173413 (s 5838566310 (l 8380349672)) (n 6 (l 8590073319) (s 1849716647 (l 2327838761)))) (n 406853862 (n 1849716646 (l 8770428390) (l 2537553960)) (n 7 (s 2537553959 (l 3242197033)) (n 520093736 (l 3242197032) (s 616562730 (l 708837420))))))) (n 5 (n 406853861 (n 5 (s 5859537829 (l 8833344359)) (n 1870688486 (l 8879481702) (l 2600468520))) (n 6 (s 2646639335 (l 3451912233)) (n 591396903 (l 3510632488) (n 8 (l 4416602153) (s 717226025 (s 817889323 (l 910164013))))))) (n 138412070 (n 591396902 (s 2667610854 (l 3573547048)) (n 7 (s 3619684391 (l 4626317353)) (n 775946280 (l 4685037608) (s 918552618 (l 1019215916))))) (n 7 (n 775946279 (l 4747952168) (s 977272873 (l 1119879211))) (n 163577896 (s 977272872 (l 1178599466)) (n 9 (l 1178599465) (s 188743722 (s 205520940 (l 4194350))))))))) (n 5 (n 138412069 (n 5 (n 1883271397 (l 8950785702) (s 2696971559 (l 3548381225))) (n 603985190 (s 2717943078 (l 3678404648)) (n 7 (s 3703570471 (l 4794089513)) (n 801112104 (l 4819255336) (s 952107050 (l 1069547564)))))) (n 6 (n 6 (s 3753935015 (l 4890558505)) (n 826277927 (l 4987027496) (s 1035993129 (l 1203765291)))) (n 188743719 (n 7 (l 5037359143) (s 1061158952 (l 1287651370))) (n 8 (l 1312817193) (s 213909545 (s 239075371 (l 255852589))))))) (n 46137382 (n 188743718 (n 838860838 (s 3800072358 (l 5070913576)) (n 7 (l 5121245223) (s 1086324776 (l 1321205802)))) (n 7 (s 1111490599 (l 1371537449)) (n 239075368 (l 1396703272) (s 264241194 (l 289407020))))) (n 7 (n 239075367 (l 1421869096) (s 289407017 (l 314572843))) (n 54525992 (s 289407016 (l 339738666)) (n 9 (l 339738665) (s 4194346 (s 4194348 (l 4194350)))))))))
def t33 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 11706501669) (s 3762353125 (s 5880508007 (l 7822377001)))) (n 1216368677 (s 6065064934 (l 8774619368)) (n 6 (l 9047262247) (s 1891660327 (l 2407530537))))) (n 411048229 (n 5 (s 6190894053 (l 9361836455)) (n 1954577702 (l 9592523174) (l 2722103336))) (n 6 (s 2843783143 (l 3636461609)) (n 612368423 (l 3816816680) (n 8 (l 4789895209) (s 746586153 (s 868220971 (l 977272877)))))))) (n 142607653 (n 5 (n 1962966309 (l 9647053734) (s 2948641575 (l 3741319209))) (n 620764902 (s 2957030182 (l 4051697704)) (n 7 (s 4060086311 (l 5184159785)) (n 851443752 (l 5192548392) (s 1010827306 (l 1136656428)))))) (n 6 (n 6 (s 4114648359 (l 5326766121)) (n 859832359 (l 5427429416) (s 1103101993 (l 1279262763)))) (n 197132327 (n 7 (l 5481955367) (s 1111490600 (l 1371537450))) (n 8 (l 1379926057) (s 230686761 (s 255852587 (l 272629805)))))))) (n 54525989 (n 5 (n 624959205 (n 5 (l 9672219557) (s 2986390694 (l 4148166696))) (n 6 (s 4198550887 (l 5511315497)) (n 880803879 (l 5561647144) (s 1145045033 (l 1329594411))))) (n 205520934 (n 889192486 (s 4219522406 (l 5658116136)) (n 7 (l 5700059175) (s 1186988072 (l 1463812138)))) (n 7 (s 1195376679 (l 1505755177)) (n 264241192 (l 1514143784) (s 297795626 (l 322961452)))))) (n 6 (n 6 (n 6 (l 5783995303) (s 1216348199 (l 1547698217))) (n 272629799 (l 1589641256) (s 331350057 (l 364904491)))) (n 62914599 (n 7 (l 1610612775) (s 339738664 (l 398458922))) (n 8 (l 406847529) (s 71303209 (s 4194347 (l 4194349)))))))) (n 20971557 (n 5 (n 209715237 (n 5 (s 3003167909 (s 4253077671 (l 5666504745))) (n 905977702 (s 4278243494 (l 5809111080)) (n 7 (l 5834276903) (s 1224736808 (l 1522532394))))) (n 6 (n 6 (l 5893048615) (s 1249902631 (l 1614807081))) (n 281018407 (l 1639972904) (s 348127273 (l 381681707))))) (n 71303206 (n 289407014 (n 1266679846 (l 5951768870) (l 1677721640)) (n 7 (l 1694498855) (s 364904488 (l 432013354)))) (n 7 (n 373293095 (l 2206203944) (s 448790569 (l 515899435))) (n 79691816 (s 457179176 (l 532676650)) (s 88080426 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 1728053287) (n 381681703 (l 2256535592) (s 465567785 (l 532676651)))) (n 88080423 (n 7 (l 2290090023) (s 482345000 (l 566231082))) (n 8 (l 583008297) (s 96469033 (s 104857643 (l 4194349)))))) (n 4194343 (n 7 (n 490733607 (l 2969567272) (s 599785513 (l 683671595))) (n 104857640 (s 608174120 (l 717226026)) (s 113246250 (s 121634860 (l 4194350))))) (n 8 (s 121634857 (s 130023467 (l 138412077))) (n 4194345 (l 138412074) (n 10 (l 155189291) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t34 : Tab := (n 3 (n 125831459 (n 3 (n 545270435 (n 3 (n 2512440419 (l 8334263460) (s 5826001637 (l 10464962343))) (n 1749061348 (s 5826001636 (l 11802977318)) (n 5 (l 11802977317) (s 3636524838 (s 5528180008 (l 7159676970)))))) (n 4 (n 4 (l 12134340581) (s 3858831461 (s 6597748135 (l 8824951593)))) (n 1207981861 (s 6849413670 (l 10397843304)) (n 6 (l 10397852007) (s 2038464487 (s 2696937513 (l 3250585643))))))) (n 377494884 (n 1207981860 (n 3858831460 (l 12134340580) (s 7273047014 (l 10674671016))) (n 5 (s 7273047013 (l 11844906343)) (n 2306906406 (l 11844906342) (s 3300968232 (l 4018143274))))) (n 5 (n 2306906405 (l 12033665574) (s 3695241575 (l 4752146473))) (n 734015398 (s 3695241574 (s 5263933544 (l 6392119338))) (n 7 (s 5263933543 (l 6928990249)) (n 1019215912 (l 6928990248) (s 1220542506 (l 1488977964)))))))) (n 4 (n 4 (n 4 (s 7486960677 (l 12172068391)) (n 2369824229 (l 12650232422) (s 3854627239 (l 4911530025)))) (n 784348709 (n 5 (l 12922862181) (s 4034989606 (s 5779840232 (l 6912213034)))) (n 6 (s 6048284519 (l 7818182697)) (n 1224755879 (l 8254519976) (s 1518338089 (l 1824522283)))))) (n 255856997 (n 5 (s 4177595941 (s 6283169383 (l 8044675113))) (n 1287672614 (s 6467718758 (l 8841732840)) (n 7 (l 8929813223) (s 1753219112 (l 2160066602))))) (n 6 (n 6 (l 9181476647) (s 1858106215 (l 2332033065))) (n 381681703 (s 2499805224 (l 2977955882)) (n 8 (l 3145728041) (s 465567785 (s 566231083 (l 650117165))))))))) (n 88081956 (n 255856996 (n 784348708 (n 2369824228 (s 7486960676 (l 12960616486)) (n 5 (l 12960616485) (s 4257288294 (s 5905671464 (l 7117733930))))) (n 5 (s 4257288293 (s 6685824103 (l 8396996649))) (n 1375754214 (s 6685824102 (l 9265360680)) (n 7 (l 9265360679) (s 1828716584 (l 2210398250)))))) (n 5 (n 1375754213 (s 6799074790 (l 9630269864)) (n 6 (l 9856771495) (s 2046853223 (l 2545942569)))) (n 440409062 (n 2046853222 (l 9911297446) (s 2835349544 (l 3351248938))) (n 7 (s 2835349543 (l 3623878697)) (n 574619688 (l 3623878696) (s 683671594 (l 792723500))))))) (n 5 (n 440409061 (n 5 (s 6836823525 (l 10024545895)) (n 2118158118 (l 10251038310) (s 2948595752 (l 3451912234)))) (n 6 (s 3061890343 (l 3854565417)) (n 645922855 (l 4081057832) (n 8 (l 5096079401) (s 796917801 (s 910164011 (l 1019215917))))))) (n 146800678 (n 645922854 (s 3120610598 (l 4194304040)) (n 7 (s 4253024295 (l 5326766121)) (n 855638056 (l 5385486376) (s 1023410218 (l 1136656428))))) (n 7 (n 855638055 (l 5498732584) (s 1082130473 (l 1249902635))) (n 180355112 (s 1082130472 (l 1308622890)) (n 9 (l 1308622889) (s 213909546 (s 230686764 (l 4194350))))))))))
def t35 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (l 13224870053) (s 4295041061 (s 6786491495 (l 8640266281)))) (n 1413503525 (s 7050740454 (l 9869352296)) (n 6 (l 10213295207) (s 2155906087 (l 2650800169))))) (n 461381157 (n 5 (s 7193346789 (l 10649508519)) (n 2231405734 (l 10876000934) (s 3087007784 (l 3665821738)))) (n 6 (s 3183527271 (l 4051697705)) (n 683671591 (l 4278190120) (n 8 (l 5368709161) (s 826277929 (s 968884267 (l 1094713389)))))))) (n 159386149 (n 5 (n 2269154469 (l 10943113958) (s 3313551719 (l 4206886953))) (n 721431846 (s 3368077670 (l 4546625576)) (n 7 (s 4605345831 (l 5813305385)) (n 935329832 (l 5872025640) (s 1124073514 (l 1270874156)))))) (n 6 (n 6 (s 4672495271 (l 5968494633)) (n 1010827303 (l 6140461096) (s 1220542505 (l 1426063403)))) (n 218103847 (n 7 (l 6190792743) (s 1296039976 (l 1522532394))) (n 8 (l 1598029865) (s 255852585 (s 289407019 (l 306184237)))))))) (n 58720293 (n 5 (n 742403365 (n 5 (l 10997639909) (s 3426798758 (l 4638900264))) (n 6 (s 4773183975 (l 6165626921)) (n 1048576039 (l 6337593384) (s 1262485545 (l 1484783659))))) (n 239075366 (n 1069547558 (s 4810932710 (l 6446645288)) (n 7 (l 6505365543) (s 1375731752 (l 1623195690)))) (n 7 (s 1396703271 (l 1736441897)) (n 293601320 (l 1757413416) (s 331350058 (l 364904492)))))) (n 6 (n 6 (n 6 (l 6606086055) (s 1434452007 (l 1778384937))) (n 314572839 (l 1837105192) (n 8 (l 2273312809) (s 369098793 (s 406847531 (l 440401965)))))) (n 71303207 (n 7 (s 1874853927 (l 2315255849)) (n 390070312 (l 2353004584) (s 444596266 (l 482345004)))) (n 8 (s 465567785 (l 520093739)) (n 79691817 (l 541065258) (s 4194347 (s 4194349 (l 4194351)))))))))
def t36 : Tab := (n 25165860 (n 58720292 (n 159386148 (n 461381156 (n 1413503524 (n 4295041060 (l 13224870052) (s 7289820326 (l 10255233192))) (n 5 (s 7289820325 (l 11165416615)) (n 2290127462 (l 11165416614) (s 3204448296 (l 3825205290))))) (n 5 (n 2290127461 (l 11463219622) (s 3456161447 (l 4424990761))) (n 754986598 (s 3456161446 (l 4777312296)) (n 7 (s 4777312295 (l 6127878185)) (n 989855784 (l 6127878184) (s 1178599466 (l 1354760236))))))) (n 5 (n 754986597 (n 5 (l 11643574693) (s 3552633190 (l 4940890152))) (n 6 (s 5121326247 (l 6513754153)) (n 1098907687 (l 6887047208) (s 1342177321 (l 1577058347))))) (n 251658278 (n 1098907686 (s 5230378150 (l 7038042152)) (n 7 (l 7147094055) (s 1451229224 (l 1728053290)))) (n 7 (s 1451229223 (l 1837105193)) (n 310378536 (l 1837105192) (s 356515882 (l 390070316))))))) (n 5 (n 251658277 (n 5 (s 3573604709 (s 5284905511 (l 6731857961))) (n 1119889254 (s 5318459942 (l 7268728872)) (n 7 (l 7302283303) (s 1505755176 (l 1795162154))))) (n 6 (n 6 (l 7394622695) (s 1539309607 (l 1958740009))) (n 343932967 (l 1992294440) (n 8 (l 2478833705) (s 411041833 (s 457179179 (l 490733613))))))) (n 83886118 (n 343932966 (n 1560281126 (l 7449148646) (l 2046820392)) (n 7 (s 2080374823 (l 2600468521)) (n 444596264 (l 2634022952) (s 511705130 (l 557842476))))) (n 7 (n 444596263 (l 2688548904) (s 545259561 (l 612368427))) (n 96469032 (s 545259560 (l 645922858)) (n 9 (l 645922857) (s 104857642 (s 4194348 (l 4194350))))))))) (n 5 (n 83886117 (n 5 (n 1132472165 (s 5368792422 (l 7440695336)) (n 6 (l 7537267943) (s 1577058343 (l 2038431785)))) (n 356515878 (n 1589641254 (l 7579210982) (l 2122317864)) (n 7 (s 2134900775 (l 2701131817)) (n 461373480 (l 2713714728) (s 536870954 (l 583008300)))))) (n 6 (n 6 (s 2172649511 (l 2780823593)) (n 473956391 (l 2843738152) (s 587202601 (l 662700075)))) (n 109051943 (n 7 (l 2881486887) (s 599785512 (l 713031722))) (n 8 (l 725614633) (s 121634857 (s 130023467 (l 4194349))))))) (n 29360166 (n 109051942 (n 486539302 (s 2202009638 (l 2906652712)) (n 7 (l 2936012839) (s 616562728 (l 738197546)))) (n 7 (n 629145639 (l 3821010984) (s 767557673 (l 889192491))) (n 134217768 (s 780140584 (l 918552618)) (s 146800682 (s 155189292 (l 4194350)))))) (n 7 (n 134217767 (n 7 (l 3875536935) (s 796917800 (l 943718442))) (n 8 (l 973078569) (s 159383593 (s 171966507 (l 180355117))))) (n 4194344 (s 159383592 (s 184549418 (l 197132332))) (n 9 (s 184549417 (l 209715243)) (n 4194346 (l 209715242) (s 4194348 (s 4194350 (l 4194352))))))))))
def t37 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (s 7415654949 (l 11555496615)) (n 2353043941 (l 11924605414) (s 3594574887 (l 4622123049)))) (n 759181861 (n 5 (l 12285315557) (s 3720409638 (l 5184159784))) (n 6 (s 5482041895 (l 6845104169)) (n 1140850727 (l 7335837736) (s 1421869097 (l 1665138731)))))) (n 255854885 (n 5 (s 3842044453 (s 5645621159 (l 7088373801))) (n 1203784486 (s 5754673062 (l 7742685224)) (n 7 (l 7851737127) (s 1585446952 (l 1908408362))))) (n 6 (n 6 (l 7944080679) (s 1694498855 (l 2071986217))) (n 364904487 (l 2181038120) (n 8 (l 2701131817) (s 436207657 (s 490733611 (l 524288045)))))))) (n 88080421 (n 5 (n 1207978789 (s 5813397926 (l 7914651688)) (n 6 (l 8216771367) (s 1749024807 (l 2151677993)))) (n 369098790 (n 1753219110 (l 8380349222) (l 2315255848)) (n 7 (s 2319450151 (l 2936012841)) (n 490733608 (l 2940207144) (s 570425386 (l 624951340)))))) (n 6 (n 6 (s 2373976103 (l 3015704617)) (n 494927911 (l 3074424872) (s 624951337 (l 704643115)))) (n 117440551 (n 7 (l 3128950823) (s 629145640 (l 759169066))) (n 8 (l 763363369) (s 130023465 (s 138412075 (l 4194349)))))))) (n 33554469 (n 5 (n 373293093 (n 5 (s 5838563749 (l 8460043239)) (n 1778400614 (l 8489403366) (l 2394947624))) (n 6 (s 2424307751 (l 3128950825)) (n 515899431 (l 3158310952) (s 650117161 (l 738197547))))) (n 121634854 (n 520093734 (s 2449473574 (l 3238002728)) (n 7 (l 3263168551) (s 675282984 (l 817889322)))) (n 7 (n 679477287 (l 4244635688) (s 843055145 (l 985661483))) (n 150994984 (s 847249448 (l 1010827306)) (s 163577898 (s 171966508 (l 4194350))))))) (n 6 (n 6 (n 6 (l 3313500199) (n 700448807 (l 4328521768) (s 868220969 (l 1019215915)))) (n 155189287 (n 7 (l 4378853415) (s 893386792 (l 1069547562))) (n 8 (l 1094713385) (s 184549417 (s 197132331 (l 205520941)))))) (n 37748775 (n 7 (s 914358311 (l 1119879209)) (n 188743720 (l 1140850728) (s 218103850 (l 230686764)))) (n 8 (s 222298153 (l 251658283)) (n 4194345 (l 255852586) (s 4194347 (s 4194349 (l 4194351))))))))) (n 4194341 (n 5 (n 125829157 (n 5 (n 1790983525 (l 8560713638) (s 2478833703 (l 3242197033))) (n 532676646 (s 2495610918 (l 3326083112)) (n 7 (l 3342860327) (s 704643112 (l 851443754))))) (n 6 (n 6 (l 3397386279) (n 721420327 (l 4454350888) (s 905969705 (l 1061158955)))) (n 163577895 (n 7 (l 4508876839) (s 922746920 (l 1115684906))) (n 8 (l 1132462121) (s 192938025 (s 205520939 (l 213909549))))))) (n 41943078 (n 167772198 (n 734003238 (s 3443523622 (l 4542431272)) (n 7 (l 4588568615) (s 952107048 (l 1149239338)))) (n 7 (s 964689959 (l 1195376681)) (n 205520936 (l 1207959592) (s 234881066 (l 247463980))))) (n 7 (n 209715239 (l 1237319720) (s 247463977 (l 276824107))) (n 46137384 (s 251658280 (l 289407018)) (n 9 (l 293601321) (s 4194346 (s 4194348 (l 4194350)))))))) (n 6 (n 6 (n 6 (n 6 (l 4672454695) (s 985661479 (l 1233125417))) (n 218103847 (l 1266679848) (s 255852585 (l 285212715)))) (n 50331687 (n 7 (l 1287651367) (s 268435496 (l 306184234))) (n 8 (l 318767145) (s 54525993 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (n 276824103 (l 1648361512) (s 327155753 (l 364904491))) (n 58720296 (s 335544360 (l 385876010)) (s 62914602 (s 4194348 (l 4194350))))) (n 8 (s 67108905 (s 71303211 (l 4194349))) (n 4194345 (l 75497514) (n 10 (l 83886123) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t38 : Tab := (n 3 (n 88081955 (n 3 (n 377494883 (n 3 (n 1749061347 (n 3 (l 8334263459) (s 5826017380 (l 12465692774))) (n 4 (l 13497516517) (s 4081134629 (s 6832631847 (l 9303111529))))) (n 1207985252 (n 4081134628 (l 13497516516) (s 7726037030 (l 11463213864))) (n 5 (s 7726037029 (l 12083994855)) (n 2432737318 (l 12083994854) (s 3493909864 (l 4320133162)))))) (n 4 (n 4 (s 8057400293 (l 13216471015)) (n 2655040549 (l 13715612006) (s 4169205159 (l 5335154729)))) (n 834681317 (n 5 (l 13858218341) (s 4370533926 (s 6232832488 (l 7524581418)))) (n 6 (s 6232839015 (l 8434745385)) (n 1308643431 (l 8728482984) (s 1627389993 (l 1962934315))))))) (n 255857764 (n 834681316 (n 2655040548 (s 8057400292 (l 14424452454)) (n 5 (l 14424452453) (s 4622200806 (s 6509660200 (l 7818182698))))) (n 5 (s 4622200805 (s 7252065703 (l 9252634665))) (n 1480613734 (s 7252065702 (l 10146181608)) (n 7 (l 10146181607) (s 1996488744 (l 2428502058)))))) (n 5 (n 1480613733 (s 7415659110 (l 10649506664)) (n 6 (l 11270276327) (s 2223016487 (l 2776629289)))) (n 482352742 (n 2223016486 (l 11555488998) (s 3061841960 (l 3678404650))) (n 7 (s 3061841959 (l 3946840105)) (n 612368424 (l 3946840104) (s 746586154 (l 889192492)))))))) (n 4 (n 4 (n 4 (n 4 (l 14697099301) (s 4836114469 (s 7554061927 (l 9529458729)))) (n 1539337253 (s 7826700902 (l 10876003560)) (n 6 (l 11404497191) (s 2382402151 (l 2910847017))))) (n 532685285 (n 5 (s 8090942053 (l 12461471591)) (n 2558566950 (l 12461471590) (s 3401580584 (l 4022337578)))) (n 6 (s 3632323943 (l 4475322409)) (n 746586151 (l 4789895208) (n 8 (l 6014631977) (s 914358313 (s 1077936171 (l 1228931117)))))))) (n 171969381 (n 5 (n 2642453029 (l 12461478566) (s 3745573991 (l 4647288873))) (n 801124710 (s 3829460070 (l 5213519912)) (n 7 (s 5213519911 (l 6627000361)) (n 1027604520 (l 6627000360) (s 1249902634 (l 1417674796)))))) (n 6 (n 6 (s 5398153959 (l 6798966825)) (n 1111490599 (l 7138705448) (s 1350565929 (l 1589641259)))) (n 234881063 (n 7 (l 7239368743) (s 1434452008 (l 1690304554))) (n 8 (l 1774190633) (s 285212713 (s 327155755 (l 343932973))))))))) (n 58721316 (n 171969380 (n 532685284 (n 1539337252 (n 4836114468 (l 14697099300) (s 8128696358 (l 11429657640))) (n 5 (s 8128696357 (l 12524389927)) (n 2722145382 (l 12524389926) (s 3539992616 (l 4215275562))))) (n 5 (n 2722145381 (l 12889312934) (s 3967873063 (l 4877975593))) (n 847263270 (s 3967873062 (l 5356126248)) (n 7 (s 5356126247 (l 6866075689)) (n 1086324776 (l 6866075688) (s 1308622890 (l 1514143788))))))) (n 5 (n 847263269 (n 5 (l 13182914213) (s 4081123750 (l 5666504744))) (n 6 (s 5800813607 (l 7419723817)) (n 1249902631 (l 7730102312) (s 1480589353 (l 1757413419))))) (n 281018406 (n 1249902630 (s 5964391462 (l 7931428904)) (n 7 (l 8053063719) (s 1644167208 (l 1916796970)))) (n 7 (s 1644167207 (l 2080374825)) (n 343932968 (l 2080374824) (s 398458922 (l 440401964))))))) (n 5 (n 281018405 (n 5 (s 4118872485 (s 6023113959 (l 7650410537))) (n 1291866406 (s 6136360166 (l 8183087144)) (n 7 (l 8296333351) (s 1702887464 (l 1988100138))))) (n 6 (n 6 (l 8443255847) (s 1816133671 (l 2210398249))) (n 385876007 (l 2323644456) (n 8 (l 2873098281) (s 457179177 (s 511705131 (l 553648173))))))) (n 92274726 (n 385876006 (n 1858076710 (l 8514559014) (l 2382364712)) (n 7 (s 2424307751 (l 3003121705)) (n 499122216 (l 3045064744) (s 570425386 (l 624951340))))) (n 7 (n 499122215 (l 3103785000) (s 612368425 (l 683671595))) (n 109051944 (s 612368424 (l 725614634)) (n 9 (l 725614633) (s 117440554 (s 4194348 (l 4194350))))))))))
def t39 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (s 8392949925 (l 13157740071)) (n 2759898149 (l 13971449382) (s 4068540455 (l 5104468009)))) (n 885012581 (n 5 (l 14218913317) (s 4332785382 (l 5863637032))) (n 6 (s 6111196583 (l 7713325097)) (n 1312817191 (l 8120172584) (s 1568669737 (l 1853882411)))))) (n 293606117 (n 5 (s 4437642981 (s 6337694695 (l 8090812457))) (n 1350587494 (s 6442552294 (l 8753512488)) (n 7 (l 8753512487) (s 1795162152 (l 2113929258))))) (n 6 (n 6 (l 9085004775) (s 1900019751 (l 2340421673))) (n 406847527 (l 2445279272) (n 8 (l 3032481833) (s 486539305 (s 549453867 (l 591396909)))))))) (n 104857637 (n 5 (n 1388336229 (s 6543219750 (l 9068085288)) (n 6 (l 9340860775) (s 1967128615 (l 2428502057)))) (n 444596262 (n 2000683046 (l 9512827238) (l 2600468520)) (n 7 (s 2634022951 (l 3296722985)) (n 549453864 (l 3330277416) (s 637534250 (l 700448812)))))) (n 6 (n 6 (s 2701131815 (l 3384803369)) (n 587202599 (l 3485466664) (s 700448809 (l 788529195)))) (n 130023463 (n 7 (l 3548381223) (s 738197544 (l 851443754))) (n 8 (l 889192489) (s 146800681 (s 155189291 (l 4194349)))))))) (n 37748773 (n 5 (n 457179173 (n 5 (s 6576774181 (l 9605104871)) (n 2034261542 (l 9697379558) (l 2692743208))) (n 6 (s 2785017895 (l 3514826793)) (n 608174119 (l 3607101480) (s 729808937 (l 826277931))))) (n 142606374 (n 620757030 (s 2818572326 (l 3703570472)) (n 7 (l 3758096423) (s 788529192 (l 918552618)))) (n 7 (n 801112103 (l 4865392680) (s 977272873 (l 1107296299))) (n 167772200 (s 989855784 (l 1166016554)) (s 184549418 (s 192938028 (l 4194350))))))) (n 6 (n 6 (n 6 (l 3821010983) (n 822083623 (l 4987027496) (s 1006633001 (l 1145045035)))) (n 180355111 (n 7 (l 5049942055) (s 1040187432 (l 1233125418))) (n 8 (l 1266679849) (s 205520937 (s 222298155 (l 230686765)))))) (n 41943079 (n 7 (s 1061158951 (l 1296039977)) (n 218103848 (l 1317011496) (s 243269674 (l 260046892)))) (n 8 (s 255852585 (l 281018411)) (n 4194345 (l 293601322) (s 4194347 (s 4194349 (l 4194351)))))))))
def t40 : Tab := (n 16777252 (n 37748772 (n 104857636 (n 293606116 (n 885012580 (n 2759898148 (s 8392949924 (l 14516726822)) (n 5 (l 14516726821) (s 4534116518 (l 6186598440)))) (n 5 (s 4534116517 (s 6731963431 (l 8426356777))) (n 1409309222 (s 6731963430 (l 9156165672)) (n 7 (l 9156165671) (s 1891631144 (l 2243952682)))))) (n 5 (n 1409309221 (s 6933297446 (l 9504292904)) (n 6 (l 9965821735) (s 2092957735 (l 2566914089)))) (n 465567782 (n 2092957734 (l 10167148326) (l 2768240680)) (n 7 (s 2768240679 (l 3514826793)) (n 583008296 (l 3514826792) (s 679477290 (l 750780460))))))) (n 5 (n 465567781 (n 5 (s 7113652517 (l 10263624103)) (n 2151712614 (l 10443979174) (l 2864709672))) (n 6 (s 3045064743 (l 3741319209)) (n 641728551 (l 3921674280) (s 775946281 (l 880803883))))) (n 150994982 (n 641728550 (s 3103784998 (l 4018143272)) (n 7 (l 4076863527) (s 834666536 (l 977272874)))) (n 7 (n 834666535 (l 5251268648) (s 1035993129 (l 1178599467))) (n 180355112 (s 1035993128 (l 1237319722)) (s 197132330 (s 205520940 (l 4194350)))))))) (n 5 (n 150994981 (n 5 (n 2172684133 (l 10557232230) (s 3137339431 (l 3879731241))) (n 662700070 (s 3158310950 (l 4152361000)) (n 7 (l 4173332519) (s 868220968 (l 1019215914))))) (n 6 (n 6 (l 4265607207) (n 889192487 (l 5532287016) (s 1111490601 (l 1270874155)))) (n 201326631 (n 7 (l 5624561703) (s 1132462120 (l 1363148842))) (n 8 (l 1384120361) (s 230686761 (s 247463979 (l 255852589))))))) (n 50331686 (n 201326630 (n 910164006 (s 4320133158 (l 5666504744)) (n 7 (l 5721030695) (s 1166016552 (l 1405091882)))) (n 7 (s 1186988071 (l 1459617833)) (n 251658280 (l 1480589352) (s 281018410 (l 297795628))))) (n 7 (n 251658279 (l 1514143784) (s 301989929 (l 331350059))) (n 54525992 (s 301989928 (l 352321578)) (n 9 (l 352321577) (s 4194346 (s 4194348 (l 4194350))))))))) (n 5 (n 50331685 (n 5 (n 671088677 (n 5 (l 10599175269) (s 3200291366 (l 4290773032))) (n 6 (l 4366270503) (n 922746919 (l 5687476264) (s 1157627945 (l 1325400107))))) (n 209715238 (n 931135526 (s 4408213542 (l 5825888296)) (n 7 (l 5880414247) (s 1212153896 (l 1463812138)))) (n 7 (s 1220542503 (l 1518338089)) (n 264241192 (l 1526726696) (s 293601322 (l 310378540)))))) (n 6 (n 6 (n 6 (l 5968494631) (s 1254096935 (l 1564475433))) (n 272629799 (l 1606418472) (s 327155753 (l 356515883)))) (n 62914599 (n 7 (l 1639972903) (s 335544360 (l 390070314))) (n 8 (l 398458921) (s 67108905 (s 4194347 (l 4194349))))))) (n 4194342 (n 62914598 (n 281018406 (n 1275068454 (l 6056575014) (l 1652555816)) (n 7 (l 1673527335) (s 348127272 (l 402653226)))) (n 7 (n 356515879 (l 2147483688) (s 423624745 (l 478150699))) (n 75497512 (s 432013352 (l 499122218)) (s 79691818 (s 4194348 (l 4194350)))))) (n 7 (n 75497511 (n 7 (l 2181038119) (s 444596264 (l 511705130))) (n 8 (l 532676649) (s 88080425 (s 92274731 (l 4194349))))) (n 4194344 (s 88080424 (s 100663338 (l 104857644))) (n 9 (s 100663337 (l 113246251)) (n 4194346 (l 113246250) (s 4194348 (s 4194350 (l 4194352))))))))))
def t41 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 14877459109) (s 4659951141 (s 7025574439 (l 8896118825)))) (n 1472225701 (s 7386289126 (l 10263461928)) (n 6 (l 10561421991) (s 2185232423 (l 2713714729))))) (n 469770085 (n 5 (s 7629558757 (l 10855032103)) (n 2311098534 (l 11098301734) (l 3007316008))) (n 6 (s 3250585639 (l 3942645801)) (n 675282983 (l 4185915432) (s 826277929 (l 939524139)))))) (n 155189285 (n 5 (n 2374013093 (l 11253500198) (s 3342860327 (l 4089446441))) (n 738197542 (s 3405774886 (l 4424990760)) (n 7 (l 4487905319) (s 918552616 (l 1086324778))))) (n 6 (n 6 (l 4580180007) (n 981467175 (l 5930745896) (s 1178599465 (l 1354760235)))) (n 213909543 (n 7 (l 6023020583) (s 1241514024 (l 1447034922))) (n 8 (l 1509949481) (s 247463977 (s 264241195 (l 272629805)))))))) (n 54525989 (n 5 (n 742391845 (n 5 (l 11492575525) (s 3443579174 (l 4567597096))) (n 6 (l 4869586983) (n 1015021607 (l 6278873128) (s 1228931113 (l 1413480491))))) (n 218103846 (n 1019215910 (s 4966055974 (l 6421479464)) (n 7 (l 6517948455) (s 1325400104 (l 1556086826)))) (n 7 (s 1329594407 (l 1652555817)) (n 281018408 (l 1656750120) (s 314572842 (l 331350060)))))) (n 6 (n 6 (n 6 (l 6664749095) (s 1363148839 (l 1702887465))) (n 285212711 (l 1740636200) (s 348127273 (l 381681707)))) (n 67108903 (n 7 (l 1774190631) (s 352321576 (l 415236138))) (n 8 (l 419430441) (s 71303209 (s 4194347 (l 4194349)))))))) (n 20971557 (n 5 (n 222298149 (n 5 (s 3460356389 (l 5016387623)) (n 1035993126 (s 5037359142 (l 6635388968)) (n 7 (l 6656360487) (s 1375731752 (l 1623195690))))) (n 6 (n 6 (l 6803161127) (s 1396703271 (l 1769996329))) (n 297795623 (l 1790967848) (s 364904489 (l 398458923))))) (n 71303206 (n 301989926 (n 1413480486 (l 6874464294) (l 1841299496)) (n 7 (l 1858076711) (s 381681704 (l 448790570)))) (n 7 (n 385876007 (l 2386559016) (s 465567785 (l 532676651))) (n 83886120 (s 469762088 (l 549453866)) (s 88080426 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 1891631143) (n 398458919 (l 2436890664) (s 482345001 (l 549453867)))) (n 88080423 (n 7 (l 2470445095) (s 499122216 (l 583008298))) (n 8 (l 599785513) (s 100663337 (s 104857643 (l 4194349)))))) (n 4194343 (n 7 (s 511705127 (l 616562729)) (n 104857640 (l 629145640) (s 117440554 (l 121634860)))) (n 8 (s 121634857 (l 134217771)) (n 4194345 (l 138412074) (s 4194347 (s 4194349 (l 4194351))))))))) (n 4194341 (n 5 (n 75497509 (n 5 (n 1048576037 (s 5083580070 (l 6853492776)) (n 6 (l 7319060519) (s 1430257703 (l 1841299497)))) (n 310378534 (n 1442840614 (l 7373586470) (l 1895825448)) (n 7 (l 1908408359) (s 398458920 (l 469762090))))) (n 6 (n 6 (l 1941962791) (n 411041831 (l 2512388136) (s 503316521 (l 574619691)))) (n 92274727 (n 7 (l 2545942567) (s 515899432 (l 608174122))) (n 8 (l 620757033) (s 104857641 (s 109051947 (l 4194349))))))) (n 25165862 (n 96469030 (n 419430438 (s 1971322918 (l 2566914088)) (n 7 (l 2596274215) (s 532676648 (l 629145642)))) (n 7 (s 541065255 (l 658505769)) (n 113246248 (l 666894376) (s 125829162 (l 130023468))))) (n 7 (n 117440551 (l 683671592) (s 134217769 (l 146800683))) (n 4194344 (s 138412072 (l 155189290)) (n 9 (l 159383593) (s 4194346 (s 4194348 (l 4194350)))))))) (n 6 (n 6 (n 6 (n 6 (l 2646605863) (s 553648167 (l 679477289))) (n 121634855 (l 700448808) (s 138412073 (l 150994987)))) (n 29360167 (n 7 (l 713031719) (s 146800680 (l 163577898))) (n 8 (l 171966505) (s 4194345 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (n 150994983 (l 901775400) (s 176160809 (l 192938027))) (n 33554472 (s 180355112 (l 205520938)) (s 4194346 (s 4194348 (l 4194350))))) (n 8 (s 37748777 (s 4194347 (l 4194349))) (n 4194345 (l 41943082) (n 10 (l 46137387) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t42 : Tab := (n 8389090 (n 8389154 (n 8389218 (n 8389282 (n 8389346 (s 8389410 (l 96472740)) (n 3 (s 100667683 (l 482357669)) (n 88083492 (l 490749220) (s 331357286 (l 692071656))))) (n 3 (n 92278371 (l 528498020) (s 398468517 (l 935346279))) (n 79694308 (s 406859492 (l 1178621862)) (n 5 (l 1132490469) (s 264246438 (s 490741352 (l 683671594))))))) (n 3 (n 83889123 (n 3 (s 528498211 (l 1820369125)) (n 440413988 (l 1832953764) (s 1187010598 (l 2025881064)))) (n 4 (s 1375760741 (l 2621483559)) (n 322968549 (l 3133200934) (s 675294183 (s 985676521 (l 1296039979)))))) (n 71305188 (n 331359012 (s 1379955108 (l 2906708582)) (n 5 (l 3175144613) (s 859847654 (s 1338003752 (l 1740636202))))) (n 5 (s 834685925 (s 1690331623 (l 2218820713))) (n 205524646 (s 1614840486 (l 2696979048)) (n 7 (l 2646655079) (s 339743848 (l 457179178)))))))) (n 3 (n 75499939 (n 3 (n 440414179 (l 1845536996) (s 1384149477 (l 2638261031))) (n 360719204 (s 1396733924 (l 3212893926)) (n 5 (l 3212899429) (s 868236390 (s 1354781224 (l 1774190634)))))) (n 4 (n 4 (l 3321951525) (s 1019235877 (s 1757441511 (l 2336263017)))) (n 255857701 (s 2118159398 (l 2948641128)) (n 6 (l 3540048359) (s 473963879 (s 650117161 (l 843055147))))))) (n 62916132 (n 264247716 (n 1023430244 (l 3326145892) (s 1979747430 (l 2957029864))) (n 5 (s 2155908709 (l 3460357351)) (n 608184294 (l 3699434342) (s 868234216 (l 1094713386))))) (n 5 (n 599798373 (l 3703628710) (s 1086341671 (l 1354760233))) (n 155191846 (s 1073762406 (s 1614831720 (l 1883242538))) (n 7 (s 1652584487 (l 2151677993)) (n 230686760 (l 2285932584) (s 306184234 (l 406847532))))))))) (n 3 (n 67110819 (n 3 (n 360719395 (n 3 (s 1845537763 (l 4865489381)) (n 1409317156 (l 4915826532) (s 3229671462 (l 4886440488)))) (n 4 (s 3418422885 (l 6161532199)) (n 1027624613 (l 6794890854) (s 1774218983 (s 2369817961 (l 2973761579)))))) (n 289413604 (n 1040208868 (s 3439394980 (l 6820057254)) (n 5 (l 6962667621) (s 2189463654 (s 3074472168 (l 3837788202))))) (n 5 (s 2189467813 (s 3825265383 (l 4810940137))) (n 616573030 (s 3825272934 (l 5838560744)) (n 7 (l 5838569767) (s 885011688 (l 1128267818))))))) (n 4 (n 4 (n 4 (l 7012999589) (s 2285936997 (s 3833654119 (l 4827717609)))) (n 734016613 (s 4169207398 (l 5935031208)) (n 6 (l 6618716071) (s 1145062823 (l 1455423529))))) (n 197135909 (n 5 (s 4181790501 (l 6346086503)) (n 1388337126 (l 6719380902) (s 1807772648 (l 2168455210)))) (n 6 (s 2155905575 (l 2562719785)) (n 322966375 (s 2957029480 (l 3359637546)) (n 8 (l 3762290729) (s 423624745 (s 541065259 (l 675282989))))))))) (n 54527140 (n 205525540 (n 738210980 (n 2290131364 (l 7017194852) (s 4185984934 (l 5767259112))) (n 5 (s 4215345445 (l 6765519143)) (n 1312839718 (l 6845211942) (s 1816161384 (l 2185232426))))) (n 5 (n 1421892069 (l 6866183782) (s 2151711975 (l 2646605865))) (n 415242726 (s 2281736614 (s 3124804392 (l 3636461610))) (n 7 (s 3259023975 (l 4169138217)) (n 549453864 (l 4303420712) (s 675282986 (l 809500716))))))) (n 5 (n 419438693 (n 5 (l 6895544165) (s 2285930982 (s 3036723624 (l 3586129962)))) (n 6 (s 3305162023 (l 4215275561)) (n 675293287 (l 4483778536) (s 809500713 (l 943718443))))) (n 113247974 (n 696266790 (s 3254830246 (l 4458612328)) (n 7 (l 4517333671) (s 943718440 (l 1077936170)))) (n 7 (s 1010843687 (l 1212153897)) (n 155189288 (l 1346371624) (s 205520938 (l 272629804)))))))))
def t43 : Tab := (n 3 (n 58721763 (n 3 (n 289413795 (n 3 (n 1409317923 (l 4966159140) (s 3460366565 (l 6203476327))) (n 1052792100 (s 3510702948 (l 7109468390)) (n 5 (l 7109481829) (s 2206241190 (s 3116415848 (l 3921674282)))))) (n 4 (n 4 (l 7461804581) (s 2369825125 (s 3959485351 (l 5062602217)))) (n 742405349 (s 4429260070 (l 6346079464)) (n 6 (l 7138819943) (s 1161840295 (s 1488977961 (l 1849688107))))))) (n 226497124 (n 754989412 (n 2390797220 (l 7499553892) (s 4454426470 (l 6362856936))) (n 5 (s 4576064741 (l 7327567399)) (n 1451252646 (l 7621177894) (s 1916826216 (l 2353004586))))) (n 5 (n 1451255653 (l 7658927206) (s 2378207079 (l 2898264105))) (n 423631462 (s 2378211622 (s 3464548008 (l 4039114794))) (n 7 (s 3464552487 (l 4638900265)) (n 566231080 (l 4638973992) (s 708837418 (l 876609580)))))))) (n 4 (n 4 (n 4 (s 4626396709 (l 7369511207)) (n 1535141925 (l 7973502054) (s 2386595815 (l 2915041321)))) (n 511713829 (n 5 (l 7994473893) (s 2638259814 (s 3552629736 (l 4198498346)))) (n 6 (s 3984650599 (l 4957667369)) (n 725625703 (l 5440095464) (s 893386793 (l 1077936171)))))) (n 146803109 (n 5 (s 2650842917 (s 3875598887 (l 4907335721))) (n 880817638 (s 4072732326 (l 5528177768)) (n 7 (l 5729506855) (s 1086324776 (l 1279262762))))) (n 6 (n 6 (l 5742089959) (s 1279282279 (l 1480589353))) (n 213909543 (s 1681915944 (l 1883242538)) (n 8 (l 2084569129) (s 272629801 (s 339738667 (l 406847533))))))))) (n 46138212 (n 155192420 (n 515908196 (n 1539336292 (s 4630591972 (l 8015445734)) (n 5 (l 8078365989) (s 2655037350 (s 3506492456 (l 4206886954))))) (n 5 (s 2680203493 (s 4114676135 (l 5108662313))) (n 847263270 (s 4169202790 (l 5867921064)) (n 7 (l 5935030887) (s 1094713384 (l 1296039978)))))) (n 5 (n 910178213 (s 4190174630 (l 5855338408)) (n 6 (l 6073445031) (s 1308643047 (l 1556086825)))) (n 272633958 (n 1375752742 (l 6073445286) (s 1820327976 (l 2084569130))) (n 7 (s 1887464743 (l 2353004585)) (n 339738664 (l 2420113448) (s 406847530 (l 473956396))))))) (n 5 (n 285217829 (n 5 (s 4215340709 (l 6115388647)) (n 1379947110 (l 6182498534) (s 1795162152 (l 2092957738)))) (n 6 (s 1929408423 (l 2424307753)) (n 406847527 (l 2558525480) (n 8 (l 3225419817) (s 473956393 (s 541065259 (l 608174125))))))) (n 79691814 (n 440409126 (s 1921019878 (l 2533359656)) (n 7 (s 2600500903 (l 3296722985)) (n 541065256 (l 3363831848) (s 608174122 (l 675282988))))) (n 7 (n 608174119 (l 3338666024) (s 675282985 (l 742391851))) (n 104857640 (s 742391848 (l 809500714)) (n 9 (l 876609577) (s 138412074 (s 4194348 (l 4194350))))))))))
def t44 : Tab := (n 50332771 (n 3 (n 226497315 (n 3 (n 1052792867 (n 3 (s 4966162531 (l 11446472357)) (n 3561035556 (l 11668789156) (s 7193355942 (l 10758558760)))) (n 4 (s 7763800229 (l 13254216487)) (n 2411768805 (l 14755816422) (s 4001429479 (s 5205210729 (l 6496976939)))))) (n 767572644 (n 2462104420 (s 7826718052 (l 14915202086)) (n 5 (l 15213014757) (s 4701893926 (s 6618714344 (l 8250196010))))) (n 5 (s 4701903397 (s 7977693351 (l 10251036009))) (n 1468030182 (s 7977708454 (l 11953951144)) (n 7 (l 11953970599) (s 1958769896 (l 2436890666))))))) (n 4 (n 4 (n 4 (l 15506616613) (s 5003894501 (s 8053191975 (l 10284590953)))) (n 1606446821 (s 8866907878 (l 12411137256)) (n 6 (l 13770122983) (s 2495649511 (l 3107979305))))) (n 520102565 (n 5 (s 8946601381 (l 13640101287)) (n 2827007590 (l 14227312486) (s 3854624296 (l 4617928746)))) (n 6 (s 4316006695 (l 5486149673)) (n 742403175 (s 5909865000 (l 7256145962)) (n 8 (l 7520387113) (s 926941225 (s 1145045035 (l 1413480493))))))))) (n 171969700 (n 532686436 (n 1627418916 (n 5041643812 (l 15544369380) (s 8984349350 (l 12511802088))) (n 5 (s 9173096933 (l 14437024039)) (n 2852173990 (l 14852271846) (s 3871401768 (l 4651483178))))) (n 5 (n 2952840165 (l 15003267814) (s 4508947879 (l 5653921833))) (n 935344422 (s 4672532070 (s 6467715944 (l 7813988394))) (n 7 (s 6597747751 (l 8560574505)) (n 1178599464 (l 8762039336) (s 1430257706 (l 1715470380))))))) (n 5 (n 935346469 (n 5 (l 15208789541) (s 4735447206 (s 6438356136 (l 7742685226)))) (n 6 (s 7092679079 (l 8816427049)) (n 1447056999 (l 9668018792) (s 1723858985 (l 2017460267))))) (n 281022694 (n 1447059494 (s 7130428390 (l 9592521896)) (n 7 (l 9894514663) (s 2021654568 (l 2319450154)))) (n 7 (s 2051047463 (l 2621440041)) (n 356515880 (l 2688548904) (s 440401962 (l 541065260)))))))) (n 4 (n 4 (n 4 (n 4 (s 9231818661 (l 14550272039)) (n 3003172133 (l 15322042726) (s 4555085991 (l 5662310441)))) (n 1006649829 (n 5 (l 15418514469) (s 4974524262 (s 6757127400 (l 8111783978)))) (n 6 (s 7436616295 (l 9357492265)) (n 1455445735 (l 10137787816) (s 1740636201 (l 2067791915)))))) (n 343938469 (n 5 (s 4995496101 (s 7486948903 (l 9357492265))) (n 1635804326 (s 7587613542 (l 10477531816)) (n 7 (l 10645306343) (s 2101346344 (l 2462056490))))) (n 6 (n 6 (l 10708221863) (s 2353040615 (l 2860515369))) (n 448790567 (l 3091202088) (n 8 (l 3829399593) (s 541065257 (s 641728555 (l 742391853)))))))) (n 104859237 (n 5 (n 1648387429 (s 7663111782 (l 10456561384)) (n 6 (l 10922134695) (s 2327874983 (l 2839543849)))) (n 541073510 (n 2428539238 (l 11022798950) (l 3204448296)) (n 7 (s 3305158183 (l 4131389481)) (n 641728552 (l 4232052776) (s 742391850 (l 843055148)))))) (n 6 (n 6 (s 3317741287 (l 4143972393)) (n 742391847 (l 4345298984) (n 8 (l 5473566761) (s 843055145 (s 943718443 (l 1044381741)))))) (n 138412071 (n 7 (s 4357919463 (l 5486149673)) (n 943718440 (l 5586812968) (s 1044381738 (l 1145045036)))) (n 8 (s 1145045033 (l 1245708331)) (n 171966505 (l 1346371626) (s 205520939 (s 4194349 (l 4194351))))))))))
def t45 : Tab := (n 37749348 (n 113248292 (n 348132836 (n 1010844196 (n 3007367396 (s 9294735140 (l 15460456166)) (n 5 (l 15770846053) (s 5016467942 (s 6811654504 (l 8170504234))))) (n 5 (s 5079387237 (s 7705055847 (l 9797894185))) (n 1652581862 (s 7734426086 (l 10959883944)) (n 7 (l 10997645287) (s 2105540648 (l 2512388138)))))) (n 5 (n 1673553637 (s 8057388326 (l 11039577128)) (n 6 (l 11891037287) (s 2466288615 (l 3007316009)))) (n 532684966 (n 2499843494 (l 11945564070) (l 3405774888)) (n 7 (s 3439380199 (l 4399824937)) (n 650117160 (l 4433379368) (s 775946282 (l 910164012))))))) (n 5 (n 566239717 (n 5 (s 8107720357 (l 11962341927)) (n 2520815334 (l 12096561062) (l 3422552104))) (n 6 (s 3556822503 (l 4580180009)) (n 780140583 (l 4747952168) (n 8 (l 6010437673) (s 910164009 (s 1044381739 (l 1178599469))))))) (n 171966502 (n 813706534 (s 3573600038 (l 4764729384)) (n 7 (s 4865453479 (l 6190792745)) (n 1044381736 (l 6325010472) (s 1178599466 (l 1312817196))))) (n 7 (n 1077936167 (l 6341787688) (s 1312817193 (l 1447034923))) (n 205520936 (s 1346371624 (l 1581252650)) (n 9 (l 1614807081) (s 239075370 (s 272629804 (l 4194350))))))))) (n 5 (n 188746789 (n 5 (n 2541787109 (l 12184642406) (s 3594571815 (l 4630511657))) (n 817900902 (s 3644904230 (l 4932501544)) (n 7 (s 4999680999 (l 6459228201)) (n 1048576040 (l 6526337064) (s 1212153898 (l 1379926060)))))) (n 6 (n 6 (s 5037430311 (l 6509559849)) (n 1115684903 (l 6710886440) (s 1379926057 (l 1547698219)))) (n 239075367 (n 7 (l 6748693799) (s 1447034920 (l 1715470378))) (n 8 (l 1782579241) (s 272629801 (s 306184235 (l 339738669))))))) (n 54525990 (n 272629798 (n 1119888998 (s 5091957030 (l 6811549736)) (n 7 (l 6882938727) (s 1451229224 (l 1749024810)))) (n 7 (s 1484783655 (l 1849688105)) (n 306184232 (l 1883242536) (s 339738666 (l 373293100))))) (n 7 (n 339738663 (l 1887436840) (s 373293097 (l 406847531))) (n 71303208 (s 406847528 (l 440401962)) (n 9 (l 473956393) (s 4194346 (s 4194348 (l 4194350)))))))))
def t46 : Tab := (n 3 (n 171969891 (n 3 (n 767573411 (n 3 (n 3561038947 (l 11891092324) (s 7889631141 (l 13447158119))) (n 2512437028 (s 8111944548 (l 15607272742)) (n 5 (l 15808627045) (s 4785781478 (s 6765517928 (l 8636071978)))))) (n 4 (n 4 (l 16727188261) (s 5255557541 (s 8472629351 (l 10968272745)))) (n 1648390501 (s 9504453222 (l 13380036840)) (n 6 (l 14948740071) (s 2537593639 (s 3250585641 (l 4064280619))))))) (n 545269668 (n 1698725348 (n 5318475364 (l 16941101924) (s 9663838886 (l 13531034216))) (n 5 (s 9898733733 (l 15783418087)) (n 3057697766 (l 16135766310) (s 4097897960 (l 5003804714))))) (n 5 (n 3091258469 (l 16601337894) (s 4924189927 (l 6169821225))) (n 952121958 (s 4924198758 (s 7033955560 (l 8661237802))) (n 7 (s 7138823783 (l 9298772009)) (n 1220542504 (l 9605108520) (s 1514143786 (l 1849688108)))))))) (n 4 (n 4 (n 4 (s 10192335589 (l 15909249319)) (n 3309363493 (l 17557641894) (s 4999688551 (l 6203375657)))) (n 1065371493 (n 5 (l 17670892581) (s 5561738726 (s 7415643048 (l 8980004906)))) (n 6 (s 8212578599 (l 10242490409)) (n 1547721895 (l 11115078440) (s 1891631145 (l 2285895723)))))) (n 352327205 (n 5 (s 5641432229 (s 8313243623 (l 10284433449))) (n 1765830438 (s 8590074598 (l 11786175720)) (n 7 (l 11966542887) (s 2311061544 (l 2730491946))))) (n 6 (n 6 (l 12352420583) (s 2554370599 (l 3179282473))) (n 465567783 (s 3359637544 (l 4081057834)) (n 8 (l 4198498345) (s 574619689 (s 708837419 (l 843055149))))))))) (n 125831268 (n 364910884 (n 1086343588 (n 3347112804 (s 10230088356 (l 17658309286)) (n 5 (l 17922566309) (s 5679180198 (s 7516307880 (l 9017753642))))) (n 5 (s 5830178469 (s 8762038183 (l 10779361321))) (n 1790996838 (s 9026287718 (l 12352414696)) (n 7 (l 12637640167) (s 2327838760 (l 2772434986)))))) (n 5 (n 1870690917 (s 9177283686 (l 12486635048)) (n 6 (l 13392621031) (s 2726339687 (l 3330277417)))) (n 587211558 (n 2806035494 (l 13430370534) (s 3745513512 (l 4487905322))) (n 7 (s 3879792679 (l 4819255337)) (n 717226024 (l 5037359144) (s 859832362 (l 1010827308))))))) (n 5 (n 599795749 (n 5 (s 9345056677 (l 13367456615)) (n 2915087974 (l 13820444838) (s 3766485032 (l 4487905322)))) (n 6 (s 4181785447 (l 5054136361)) (n 864026663 (l 5490343976) (n 8 (l 6798966825) (s 1010827305 (s 1161822251 (l 1312817197))))))) (n 180355110 (n 893401126 (s 4219534758 (l 5528092712)) (n 7 (s 5679158311 (l 7100956713)) (n 1161822248 (l 7251951656) (s 1312817194 (l 1463812140))))) (n 7 (n 1212153895 (l 7289700392) (s 1463812137 (l 1614807083))) (n 222298152 (s 1514143784 (l 1765802026)) (n 9 (l 1816133673) (s 272629802 (s 306184236 (l 4194350))))))))))
def t47 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (l 18237143653) (s 5888900197 (s 8875286183 (l 10930356265)))) (n 1921022885 (s 9437336870 (l 12973181224)) (n 6 (l 13942086631) (s 2772477799 (l 3359637545))))) (n 645933285 (n 5 (s 9533808613 (l 14072112551)) (n 3057695718 (l 14424445286) (s 3988783144 (l 4756340778)))) (n 6 (s 4383114919 (l 5372903465)) (n 872415271 (l 5758779432) (n 8 (l 7168065577) (s 1035993129 (s 1228931115 (l 1413480493)))))))) (n 222301541 (n 5 (n 3078667557 (l 14667716326) (s 4433447527 (l 5414846505))) (n 994065382 (s 4513140326 (l 6048186408)) (n 7 (s 6136353767 (l 7788822569)) (n 1233125416 (l 7889485864) (s 1430257706 (l 1631584300)))))) (n 6 (n 6 (s 6199269287 (l 7876902953)) (n 1363148839 (l 8178892840) (s 1631584297 (l 1832910891)))) (n 272629799 (n 7 (l 8229295975) (s 1732247592 (l 2034237482))) (n 8 (l 2134900777) (s 322961449 (s 373293099 (l 406847533)))))))) (n 71303205 (n 5 (n 1006648485 (n 5 (l 14785157669) (s 4576055654 (l 6119489576))) (n 6 (s 6367043623 (l 8195670057)) (n 1375731751 (l 8434745384) (s 1652555817 (l 1900019755))))) (n 322961446 (n 1426081318 (s 6429958950 (l 8547991592)) (n 7 (l 8665540647) (s 1832910888 (l 2151677994)))) (n 7 (s 1883242535 (l 2302672937)) (n 373293096 (l 2353004584) (s 423624746 (l 473956396)))))) (n 6 (n 6 (n 6 (l 8816536871) (s 1895825447 (l 2353004585))) (n 423624743 (l 2453667880) (n 8 (l 3024093225) (s 473956393 (s 524288043 (l 574619693)))))) (n 88080423 (n 7 (s 2466250791 (l 3074424873)) (n 524288040 (l 3124756520) (s 574619690 (l 624951340)))) (n 8 (s 624951337 (l 675282987)) (n 104857641 (l 725614634) (s 4194347 (s 4194349 (l 4194351)))))))))
def t48 : Tab := (n 29360164 (n 79693092 (n 226495908 (n 650127652 (n 1925218148 (n 5951816676 (l 18362978276) (s 9575750310 (l 13166122216))) (n 5 (s 9823223717 (l 14650933031)) (n 3099639398 (l 15066189798) (s 4064280616 (l 4844421162))))) (n 5 (n 3162557733 (l 15363986790) (s 4609610791 (l 5737807913))) (n 1010842918 (s 4697697510 (l 6354370600)) (n 7 (s 6534828839 (l 8208252969)) (n 1258291240 (l 8493465640) (s 1488977962 (l 1732247596))))))) (n 5 (n 1027620325 (n 5 (l 15833753445) (s 4899024934 (l 6446645288))) (n 6 (s 6996206695 (l 8648654889)) (n 1459617831 (l 9214885928) (s 1753219113 (l 2017460267))))) (n 327155750 (n 1476415974 (s 7050733478 (l 9336520744)) (n 7 (l 9504411623) (s 1950351400 (l 2285895722)))) (n 7 (s 1967128615 (l 2453667881)) (n 390070312 (l 2470445096) (s 457179178 (l 507510828))))))) (n 5 (n 343937317 (n 5 (s 4936774053 (s 7080094247 (l 8782872617))) (n 1497387814 (s 7163981350 (l 9655287848)) (n 7 (l 9739311143) (s 1979711528 (l 2340421674))))) (n 6 (n 6 (l 9835781607) (s 2063597607 (l 2604662825))) (n 457179175 (l 2688548904) (n 8 (l 3326083113) (s 524288041 (s 591396907 (l 641728557))))))) (n 104857638 (n 473956390 (n 2084587494 (l 9932251878) (l 2717909032)) (n 7 (s 2785017895 (l 3477078057)) (n 591396904 (l 3544186920) (s 658505770 (l 725614636))))) (n 7 (n 608174119 (l 3573547048) (s 725614633 (l 792723499))) (n 121634856 (s 742391848 (l 859832362)) (n 9 (l 876609577) (s 138412074 (s 4194348 (l 4194350))))))))) (n 5 (n 121634853 (n 5 (n 1514165285 (s 7235285478 (l 9814671400)) (n 6 (l 10049694247) (s 2101346343 (l 2667577385)))) (n 478150694 (n 2134927654 (l 10120998374) (l 2835349544)) (n 7 (s 2868903975 (l 3628073001)) (n 608174120 (l 3661627432) (s 692060202 (l 759169068)))))) (n 6 (n 6 (s 2906652711 (l 3690987561)) (n 641728551 (l 3808428072) (s 775946281 (l 859832363)))) (n 138412071 (n 7 (l 3846176807) (s 809500712 (l 943718442))) (n 8 (l 977272873) (s 155189289 (s 171966507 (l 4194349))))))) (n 37748774 (n 155189286 (n 645922854 (s 2957010278 (l 3879731240)) (n 7 (l 3930062887) (s 826277928 (l 977272874)))) (n 7 (n 843055143 (l 5104468008) (s 1027604521 (l 1178599467))) (n 171966504 (s 1044381736 (l 1228931114)) (s 188743722 (s 205520940 (l 4194350)))))) (n 7 (n 188743719 (n 7 (l 5188354087) (s 1061158952 (l 1262485546))) (n 8 (l 1296039977) (s 205520937 (s 222298155 (l 239075373))))) (n 4194344 (s 222298152 (s 239075370 (l 255852588))) (n 9 (s 255852585 (l 272629803)) (n 4194346 (l 289407018) (s 4194348 (s 4194350 (l 4194352))))))))))
def t49 : Tab := (n 125831459 (n 3 (n 545270435 (n 3 (n 2512440419 (n 3 (s 11891108067 (l 26617553445)) (n 8334247716 (l 27649408676) (s 15842156454 (l 23488473832)))) (n 4 (s 17624784613 (l 28752419367)) (n 5381388453 (l 31604620518) (s 8665570983 (s 11446430697 (l 14315159595)))))) (n 1749057956 (n 5603698468 (s 17956147876 (l 32737096678)) (n 5 (l 33173349605) (s 10230078630 (s 14348937256 (l 17821597738))))) (n 5 (s 10481752677 (s 16991397095 (l 21659717673))) (n 3141585318 (s 16991413094 (l 25057161128)) (n 7 (l 25057184039) (s 4290838888 (l 5389680682))))))) (n 4 (n 4 (n 4 (l 34607804645) (s 11127684133 (s 17268224807 (l 21978489641)))) (n 3510693925 (s 18866295078 (l 26428718312)) (n 6 (l 29234764967) (s 5335238375 (l 6681526313))))) (n 1107315173 (n 5 (s 19302518245 (l 29738090023)) (n 5997953638 (l 29977209126) (s 8048992808 (l 9839837226)))) (n 6 (s 8954980775 (l 11123294249)) (n 1598054631 (s 12188835112 (l 14550040618)) (n 8 (l 15539896361) (s 2034237481 (s 2436890667 (l 2973761581))))))))) (n 377494116 (n 1157649252 (n 3573611748 (n 11341597796 (l 34880451492) (s 19440921062 (l 26705546600))) (n 5 (s 20132998757 (l 30593745191)) (n 6157339302 (l 31650743718) (s 8199990184 (l 9911140394))))) (n 5 (n 6329316325 (l 32921627622) (s 9630273127 (l 11811160105))) (n 1954576934 (s 9814838630 (s 13593947816 (l 16114516010))) (n 7 (s 13992425959 (l 17670602793)) (n 2503999528 (l 18572670248) (s 3032481834 (l 3644850220))))))) (n 5 (n 2009106725 (n 5 (l 33466894117) (s 10313964646 (s 13820443688 (l 16236150826)))) (n 6 (s 15024238887 (l 18689818665)) (n 2973807335 (l 20183308840) (s 3674210345 (l 4315938859))))) (n 603989094 (n 3057698406 (s 15275902310 (l 20846014056)) (n 7 (l 21185768231) (s 4064280616 (l 4991221802)))) (n 7 (s 4253091879 (l 5255462953)) (n 759169064 (l 5557452840) (s 926941226 (l 1128267820)))))))) (n 4 (n 4 (n 4 (n 4 (s 20443382821 (l 31147399271)) (n 6622918181 (l 33605314086) (s 9756104359 (l 12012486697)))) (n 2155908581 (n 5 (l 33970237093) (s 10938918054 (s 14286018920 (l 17087594538)))) (n 6 (s 15946990439 (l 19541262377)) (n 3049305959 (l 21273837928) (s 3711959081 (l 4416602155)))))) (n 692071717 (n 5 (s 11052168741 (s 16311899623 (l 19872612393))) (n 3410024486 (s 16651651942 (l 22653782504)) (n 7 (l 23106786855) (s 4370464808 (l 5272240170))))) (n 6 (n 6 (l 23559774759) (s 4806748455 (l 5876219945))) (n 947912743 (l 6345981992) (n 8 (l 7923040297) (s 1145045033 (s 1363148843 (l 1581252653)))))))) (n 230690277 (n 5 (n 3489717989 (s 16790066214 (l 22427291816)) (n 6 (l 24167957159) (s 4991299559 (l 5955911721)))) (n 1077953062 (n 5104550950 (l 24734191014) (l 6798966824)) (n 7 (s 7025569831 (l 8610906153)) (n 1367343144 (l 9063890984) (s 1589641258 (l 1816133676)))))) (n 6 (n 6 (s 7252063975 (l 8837398569)) (n 1480589351 (l 9516875816) (n 8 (l 11781799977) (s 1816133673 (s 2042626091 (l 2269118509)))))) (n 289407015 (n 7 (s 9630204967 (l 12008292393)) (n 1900019752 (l 12234784808) (s 2269118506 (l 2495610924)))) (n 8 (s 2353004585 (l 2722103339)) (n 356515881 (l 2805989418) (s 423624747 (s 457179181 (l 4194351))))))))))
def t50 : Tab := (n 88081764 (n 243273764 (n 713043812 (n 2193657892 (n 6660670948 (s 20707636388 (l 34238664230)) (n 5 (l 35052398373) (s 11039585446 (s 14520903656 (l 17393778730))))) (n 5 (s 11303838437 (s 16651649447 (l 20694695977))) (n 3527465958 (s 17020765990 (l 23278747048)) (n 7 (l 23748533671) (s 4471128104 (l 5356126250)))))) (n 5 (n 3640714917 (s 17696054630 (l 23761099112)) (n 6 (l 25489190887) (s 5238766567 (l 6312427561)))) (n 1115702374 (n 5389767142 (l 25862492710) (l 7117733928)) (n 7 (s 7314981927 (l 9047113769)) (n 1388314664 (l 9516875816) (s 1648361514 (l 1933574188))))))) (n 5 (n 1161841445 (n 5 (s 18132266405 (l 26034455207)) (n 5540763110 (l 26667810854) (l 7289700392))) (n 6 (s 7856052263 (l 9659482153)) (n 1614807079 (l 10322182184) (n 8 (l 12855541801) (s 1946157097 (s 2243952683 (l 2537553965))))))) (n 360710182 (n 1690331430 (s 7893801766 (l 10510925864)) (n 7 (s 10624305127 (l 13467910185)) (n 2134900776 (l 13627293736) (s 2545942570 (l 2847932460))))) (n 7 (n 2269118503 (l 13816037416) (s 2705326121 (l 3149922347))) (n 432013352 (s 2839543848 (l 3309305898)) (n 9 (l 3443523625) (s 507510826 (s 574619692 (l 608174126))))))))) (n 5 (n 381687845 (n 5 (n 5670787365 (l 27032718246) (s 7927356839 (l 9885974569))) (n 1765829478 (s 8153851814 (l 10783555624)) (n 7 (s 10993432551 (l 13904117801)) (n 2193621032 (l 14113833000) (s 2600468522 (l 2965372972)))))) (n 6 (n 6 (s 11144428903 (l 14176747561)) (n 2420113447 (l 14575206440) (s 2864709673 (l 3351248939)))) (n 507510823 (n 7 (l 14726328999) (s 3074424872 (l 3586129962))) (n 8 (l 3795845161) (s 583008297 (s 658505771 (l 725614637))))))) (n 113246246 (n 541065254 (n 2457883686 (s 11328980646 (l 14810087464)) (n 7 (l 15095488231) (s 3149922344 (l 3670016042)))) (n 7 (s 3225419815 (l 3955228713)) (n 658505768 (l 4030726184) (s 734003242 (l 809500716))))) (n 7 (n 692060199 (l 4106223656) (s 809500713 (l 884998187))) (n 138412072 (s 843055144 (l 960495658)) (n 9 (l 994050089) (s 155189290 (s 4194348 (l 4194350)))))))))
def t51 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 36126158117) (s 11580667045 (s 17037530343 (l 21093154857)))) (n 3699436645 (s 18451042598 (l 24830661992)) (n 6 (l 26747501095) (s 5352014567 (l 6467616809))))) (n 1212173413 (n 5 (s 18748845605 (l 27284377319)) (n 5742094566 (l 27989045670) (l 7625244712))) (n 6 (s 8204186407 (l 10162798633)) (n 1665138727 (l 10825498664) (n 8 (l 13526630441) (s 2000683049 (s 2353004587 (l 2705326125)))))))) (n 406853861 (n 5 (n 5838566309 (l 28706278438) (s 8380349671 (l 10427039785))) (n 1849716646 (s 8590073318 (l 11421089832)) (n 7 (s 11849094887 (l 14675869737)) (n 2327838760 (l 15342764072) (s 2759852074 (l 3149922348)))))) (n 6 (n 6 (s 12138504167 (l 14977859625)) (n 2537553959 (l 16013852712) (s 3049259049 (l 3560964139)))) (n 520093735 (n 7 (l 16164987431) (s 3242197032 (l 3821010986))) (n 8 (l 4013948969) (s 616562729 (s 708837419 (l 775946285)))))))) (n 138412069 (n 5 (n 1870688485 (n 5 (l 29285099237) (s 8833344358 (l 11676942376))) (n 6 (s 12541162279 (l 15481176105)) (n 2600468519 (l 16550723624) (s 3141533737 (l 3665821739))))) (n 591396902 (n 2646639334 (s 12662798502 (l 16810770472)) (n 7 (l 17024892775) (s 3451912232 (l 4064280618)))) (n 7 (s 3510632487 (l 4357881897)) (n 717226024 (l 4416602152) (s 817889322 (l 910164012)))))) (n 6 (n 6 (n 6 (l 17293330663) (s 3573547047 (l 4466933801))) (n 775946279 (l 4626317352) (s 918552617 (l 1019215915)))) (n 163577895 (n 7 (l 4689231911) (s 977272872 (l 1119879210))) (n 8 (l 1178599465) (s 188743721 (s 205520939 (l 4194349)))))))) (n 46137381 (n 5 (n 603985189 (n 5 (s 8929814181 (s 12729908583 (l 15879634985))) (n 2696971558 (s 12859934118 (l 17318281256)) (n 7 (l 17461143207) (s 3548381224 (l 4206886954))))) (n 6 (n 6 (l 17649889511) (s 3678404647 (l 4651483177))) (n 801112103 (l 4794089512) (s 952107049 (l 1069547563))))) (n 188743718 (n 826277926 (n 3728769190 (l 17867995814) (l 4890558504)) (n 7 (l 4961861671) (s 1035993128 (l 1203765290)))) (n 7 (n 1061158951 (l 6425673768) (s 1287651369 (l 1455423531))) (n 213909544 (s 1312817192 (l 1539309610)) (s 239075370 (s 255852588 (l 4194350))))))) (n 6 (n 6 (n 6 (l 5045747751) (n 1086324775 (l 6580863016) (s 1321205801 (l 1505755179)))) (n 239075367 (n 7 (l 6664749095) (s 1371537448 (l 1623195690))) (n 8 (l 1673527337) (s 264241193 (s 289407019 (l 306184237)))))) (n 54525991 (n 7 (n 1396703271 (l 8636071976) (s 1707081769 (l 1975517227))) (n 289407016 (s 1732247592 (l 2059403306)) (s 314572842 (s 339738668 (l 356515886))))) (n 8 (s 339738665 (s 364904491 (l 390070317))) (n 4194345 (l 390070314) (n 10 (l 440401963) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t52 : Tab := (n 54525988 (n 142607652 (n 411048228 (n 1216368676 (n 3762353124 (s 11706501668 (s 18841122598 (l 25350763688))) (n 5 (s 19336066021 (l 28488173607)) (n 5880508006 (l 29348028454) (s 7822377000 (l 9328132138))))) (n 5 (n 6065064933 (l 30144955046) (s 8774619367 (l 10955522089))) (n 1891660326 (s 9047262246 (l 12008292392)) (n 7 (s 12595693351 (l 15430844457)) (n 2407530536 (l 16328425512) (s 2864709674 (l 3326083116))))))) (n 5 (n 1954577701 (n 5 (l 31097071269) (s 9361836454 (l 12276727848))) (n 6 (s 13367452903 (l 16328425513)) (n 2722103335 (l 17611882536) (s 3334471721 (l 3892314155))))) (n 612368422 (n 2843783142 (s 13459728998 (l 17825792040)) (n 7 (l 18111231143) (s 3636461608 (l 4324327466)))) (n 7 (s 3816816679 (l 4609540137)) (n 746586152 (l 4789895208) (s 868220970 (l 977272876))))))) (n 5 (n 620764901 (n 5 (s 9647053733 (s 13564587815 (l 16739467305))) (n 2948641574 (s 13874980006 (l 18412994600)) (n 7 (l 19038244007) (s 3741319208 (l 4466933802))))) (n 6 (n 6 (l 19482843943) (s 4051697703 (l 4911530025))) (n 851443751 (l 5184159784) (s 1010827305 (l 1136656427))))) (n 197132326 (n 859832358 (n 4106259750 (l 19898083750) (l 5326766120)) (n 7 (s 5419040807 (l 6727663657)) (s 1103101992 (s 1279262762 (l 1405091884))))) (n 7 (n 1111490599 (l 6962544680) (s 1371537449 (l 1547698219))) (n 230686760 (s 1379926056 (l 1639972906)) (n 9 (l 1648361513) (s 255852586 (s 272629804 (l 4194350))))))))) (n 5 (n 205520933 (n 5 (n 2978002085 (s 14273441126 (l 18740150312)) (n 6 (l 20082637095) (s 4148166695 (l 5066719273)))) (n 880803878 (n 4190162278 (l 20229439974) (l 5511315496)) (n 7 (s 5553258535 (l 6979321897)) (s 1145045032 (s 1329594410 (l 1472200748)))))) (n 6 (n 6 (s 5649727527 (l 7172259881)) (n 1186988071 (l 7348420648) (s 1463812137 (l 1665138731)))) (n 264241191 (n 7 (l 7444889639) (s 1505755176 (l 1799356458))) (n 8 (l 1841299497) (s 297795625 (s 322961451 (l 339738669))))))) (n 62914598 (n 272629798 (n 1207959590 (s 5733663654 (l 7495221288)) (n 7 (l 7579107367) (s 1547698216 (l 1849688106)))) (n 7 (n 1581252647 (l 9827254312) (s 1933574185 (l 2252341291))) (n 331350056 (s 1967128616 (l 2336227370)) (s 364904490 (s 390070316 (l 406847534)))))) (n 7 (n 339738663 (n 7 (l 9961472039) (s 2009071656 (l 2386559018))) (n 8 (l 2462056489) (s 398458921 (s 432013355 (l 457179181))))) (n 71303208 (s 406847528 (s 465567786 (l 499122220))) (n 9 (s 473956393 (l 532676651)) (n 4194346 (l 541065258) (s 4194348 (s 4194350 (l 4194352))))))))))
def t53 : Tab := (n 5 (n 71303205 (n 5 (n 897589093 (n 5 (s 14378305829 (l 20384630951)) (n 4253077670 (l 20850219558) (l 5666504744))) (n 6 (s 5800722471 (l 7432306729)) (n 1224736807 (l 7566524456) (s 1522532393 (l 1732247595))))) (n 281018406 (n 1241514022 (s 5863688486 (l 7721713704)) (n 7 (l 7813988391) (s 1614807080 (l 1925185578)))) (n 7 (n 1631584295 (l 10154410024) (s 2017460265 (l 2344615979))) (n 348127272 (s 2034237480 (l 2436890666)) (s 381681706 (s 406847532 (l 423624750))))))) (n 6 (n 6 (n 6 (l 7939817511) (n 1669333031 (l 10372513832) (s 2076180521 (l 2411724843)))) (n 364904487 (n 7 (l 10498342951) (s 2143289384 (l 2562719786))) (n 8 (l 2629828649) (s 432013353 (s 465567787 (l 490733613)))))) (n 79691815 (n 7 (s 2181038119 (l 2688548905)) (n 448790568 (l 2738880552) (s 515899434 (l 549453868)))) (n 8 (s 532676649 (l 599785515)) (n 88080425 (l 616562730) (s 4194347 (s 4194349 (l 4194351)))))))) (n 4194342 (n 88080422 (n 373293094 (n 1702887462 (s 8057328166 (l 10573840424)) (n 7 (l 10708058151) (s 2197815336 (l 2638217258)))) (n 7 (s 2231369767 (l 2772434985)) (n 465567784 (l 2805989416) (s 532676650 (l 566231084))))) (n 7 (n 473956391 (l 2860515368) (s 566231081 (l 633339947))) (n 96469032 (s 574619688 (l 666894378)) (n 9 (l 675282985) (s 104857642 (s 4194348 (l 4194350))))))) (n 7 (n 104857639 (n 7 (l 2910847015) (s 591396904 (l 683671594))) (n 8 (l 708837417) (s 113246249 (s 121634859 (l 4194349))))) (n 4194344 (n 121634856 (l 725614632) (s 130023466 (l 138412076))) (n 9 (s 138412073 (l 146800683)) (n 4194346 (l 155189290) (s 4194348 (s 4194350 (l 4194352)))))))))
def t54 : Tab := (n 3 (n 377494883 (n 3 (n 1749061347 (n 3 (n 8334263459 (l 28681217444) (s 18287500069 (l 29104757287))) (n 5826001636 (s 19319339556 (l 34410668390)) (n 5 (l 35991978341) (s 10464962342 (s 14827097192 (l 19037945898)))))) (n 4 (n 4 (l 38089140197) (s 11802977317 (s 18291651367 (l 23727540265)))) (n 3636524837 (s 19805837542 (l 28525904936)) (n 6 (l 30144959463) (s 5528180007 (s 7159676969 (l 8636071979))))))) (n 1207981860 (n 3858831460 (n 12134340580 (l 38957401828) (s 20938313702 (l 29004067368))) (n 5 (s 21433273637 (l 33261371943)) (n 6597748134 (l 33827643046) (s 8824951592 (l 10695475242))))) (n 5 (n 6849413669 (l 35643809446) (s 10397843303 (l 12838764585))) (n 2038464486 (s 10397852006 (s 14663512168 (l 17511219242))) (n 7 (s 14663526375 (l 19226689577)) (n 2696937512 (l 19621262952) (s 3250585642 (l 3921674284)))))))) (n 4 (n 4 (n 4 (s 22477658405 (l 34091854695)) (n 7273047013 (l 37489310758) (s 10674671015 (l 13157531689)))) (n 2306906405 (n 5 (l 38508551909) (s 11844906342 (s 15758241640 (l 18719178794)))) (n 6 (s 17394052967 (l 21483225129)) (n 3300968231 (l 23429746728) (s 4018143273 (l 4852809771)))))) (n 734015397 (n 5 (s 12033665573 (s 17897378023 (l 22124953641))) (n 3695241574 (s 18342002470 (l 25031995752)) (n 7 (l 26214818663) (s 4752146472 (l 5830082602))))) (n 6 (n 6 (l 26776867047) (s 5263933543 (l 6392119337))) (n 1019215911 (s 6928990248 (l 8229224490)) (n 8 (l 8698986537) (s 1220542505 (s 1488977963 (l 1774190637))))))))) (n 255856996 (n 784348708 (n 2369824228 (n 7486960676 (s 22750305252 (l 38105876838)) (n 5 (l 39225804517) (s 12172068390 (s 16035069928 (l 19126026282))))) (n 5 (s 12650232421 (s 18425871143 (l 22779265065))) (n 3854627238 (s 19004705638 (l 25791177000)) (n 7 (l 26508428903) (s 4911530024 (l 5918162986)))))) (n 5 (n 4034989605 (s 20275589542 (l 26579717352)) (n 6 (l 29561914727) (s 5779840231 (l 6912213033)))) (n 1224755878 (n 6048284518 (l 29901665638) (s 7818182696 (l 9223274538))) (n 7 (s 8254519975 (l 9965666345)) (n 1518338088 (l 10649337896) (s 1824522282 (l 2151677996))))))) (n 5 (n 1287672613 (n 5 (s 20548226277 (l 29276707815)) (n 6283169382 (l 30409189478) (s 8044675112 (l 9403629610)))) (n 6 (s 8841732839 (l 10649337897)) (n 1753219111 (l 11668553768) (n 8 (l 14495514665) (s 2160066601 (s 2495610923 (l 2831155245))))))) (n 381681702 (n 1858106214 (s 9013704486 (l 12008292392)) (n 7 (s 12348224551 (l 15179186217)) (n 2332033064 (l 15858663464) (s 2835349546 (l 3175088172))))) (n 7 (n 2499805223 (l 16198402088) (s 2977955881 (l 3514826795))) (n 465567784 (s 3145728040 (l 3657433130)) (n 9 (l 3825205289) (s 566231082 (s 650117164 (l 683671598))))))))))
def t55 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (l 40467336741) (s 12960616485 (s 18979525223 (l 23492296745)))) (n 4257288293 (s 20648891942 (l 27640890216)) (n 6 (l 29972969255) (s 5905671463 (l 7117733929))))) (n 1375754213 (n 5 (s 21013814949 (l 30925091815)) (n 6685824102 (l 31529104038) (s 8396996648 (l 9974054954)))) (n 6 (s 9265360679 (l 11165237289)) (n 1828716583 (l 12121538600) (n 8 (l 15141437481) (s 2210398249 (s 2613051435 (l 3024093229)))))))) (n 440409061 (n 5 (n 6799074789 (l 32753849766) (s 9630269863 (l 11492393001))) (n 2046853222 (s 9856771494 (l 13027508264)) (n 7 (s 13359067303 (l 16533946409)) (n 2545942568 (l 17209229352) (s 3066036266 (l 3510632492)))))) (n 6 (n 6 (s 13707197607 (l 16991125545)) (n 2835349543 (l 18010341416) (s 3351248937 (l 3967811627)))) (n 574619687 (n 7 (l 18123744679) (s 3623878696 (l 4223664170))) (n 8 (l 4496293929) (s 683671593 (s 792723499 (l 876609581)))))))) (n 146800677 (n 5 (n 2118158117 (n 5 (l 33504640549) (s 10024545894 (l 13140754472))) (n 6 (s 14147605607 (l 17507024937)) (n 2948595751 (l 18568183848) (s 3451912233 (l 4081057835))))) (n 645922854 (n 3061890342 (s 14487346854 (l 18886950952)) (n 7 (l 19226978279) (s 3854565416 (l 4483711018)))) (n 7 (s 4081057831 (l 4869586985)) (n 796917800 (l 5096079400) (s 910164010 (l 1019215916)))))) (n 6 (n 6 (n 6 (l 19625440871) (s 4194304039 (l 4987027497))) (n 855638055 (l 5326766120) (n 8 (l 6568280105) (s 1023410217 (s 1136656427 (l 1245708333)))))) (n 180355111 (n 7 (s 5440012327 (l 6685720617)) (n 1082130472 (l 6798966824) (s 1249902634 (l 1363148844)))) (n 8 (s 1308622889 (l 1476395051)) (n 213909545 (l 1535115306) (s 230686763 (s 4194349 (l 4194351)))))))))
def t56 : Tab := (n 58720292 (n 159386148 (n 461381156 (n 1413503524 (n 4295041060 (n 13224870052 (l 41281068196) (s 21282242086 (l 28274239528))) (n 5 (s 22095963813 (l 32003047463)) (n 6786491494 (l 32909046374) (s 8640266280 (l 10288627754))))) (n 5 (n 7050740453 (l 34427395622) (s 9869352295 (l 12058624041))) (n 2155906086 (s 10213295206 (l 13430161448)) (n 7 (s 13984029031 (l 17259561001)) (n 2650800168 (l 18085838888) (s 3175088170 (l 3703570476))))))) (n 5 (n 2231405733 (n 5 (l 35455023397) (s 10649508518 (l 13895729192))) (n 6 (s 14860653927 (l 18496880681)) (n 3087007783 (l 19721617448) (s 3665821737 (l 4332716075))))) (n 683671590 (n 3183527270 (s 15233955750 (l 20162019368)) (n 7 (l 20736964711) (s 4051697704 (l 4773117994)))) (n 7 (s 4278190119 (l 5142216745)) (n 826277928 (l 5368709160) (s 968884266 (l 1094713388))))))) (n 5 (n 721431845 (n 5 (s 10943113957 (s 15389141031 (l 18824036393))) (n 3313551718 (s 15728891238 (l 20862468136)) (n 7 (l 21395479015) (s 4206886952 (l 4932501546))))) (n 6 (n 6 (l 21936549543) (s 4546625575 (l 5473566761))) (n 935329831 (l 5813305384) (n 8 (l 7205814313) (s 1124073513 (s 1270874155 (l 1396703277))))))) (n 218103846 (n 1010827302 (n 4596997798 (l 22431480870) (l 5968494632)) (n 7 (s 6064963623 (l 7537164329)) (n 1220542504 (l 7633633320) (s 1426063402 (l 1572864044))))) (n 7 (n 1296039975 (l 7788822568) (s 1522532393 (l 1728053291))) (n 255852584 (s 1598029864 (l 1824522282)) (n 9 (l 1900019753) (s 289407018 (s 306184236 (l 4194350))))))))) (n 5 (n 239075365 (n 5 (n 3405827237 (s 16093798630 (l 21390950440)) (n 6 (l 22628618087) (s 4638900263 (l 5687476265)))) (n 1048576038 (n 4752212454 (l 22834141926) (l 6165626920)) (n 7 (s 6278873127 (l 7809794089)) (n 1262485544 (l 7923040296) (s 1484783658 (l 1648361516)))))) (n 6 (n 6 (s 6371147815 (l 8023703593)) (n 1375731751 (l 8275361832) (s 1623195689 (l 1862271019)))) (n 293601319 (n 7 (l 8367636519) (s 1736441896 (l 2000683050))) (n 8 (l 2113929257) (s 331350057 (s 364904491 (l 381681709))))))) (n 71303206 (n 314572838 (n 1413480486 (s 6526394278 (l 8426356776)) (n 7 (l 8581546023) (s 1778384936 (l 2059403306)))) (n 7 (n 1816133671 (l 11089739816) (s 2214592553 (l 2512388139))) (n 369098792 (s 2252341288 (l 2667577386)) (s 406847530 (s 440401964 (l 457179182)))))) (n 7 (n 390070311 (n 7 (l 11303649319) (s 2294284328 (l 2726297642))) (n 8 (l 2805989417) (s 444596265 (s 482345003 (l 515899437))))) (n 79691816 (s 465567784 (s 520093738 (l 557842476))) (n 9 (s 541065257 (l 595591211)) (n 4194346 (l 616562730) (s 4194348 (s 4194350 (l 4194352))))))))))
def t57 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (s 22905482405 (l 32997114407)) (n 7289820325 (l 36025467878) (s 10255233191 (l 12461277225)))) (n 2290127461 (n 5 (l 37199895269) (s 11165416614 (l 14579400744))) (n 6 (s 15586278823 (l 19201523753)) (n 3204448295 (l 20589838376) (s 3825205289 (l 4525654059)))))) (n 754986597 (n 5 (s 11463219621 (s 16177680999 (l 19889389609))) (n 3456161446 (s 16664238118 (l 21902655528)) (n 7 (l 22821564455) (s 4424990760 (l 5238685738))))) (n 6 (n 6 (l 23358440295) (s 4777312295 (l 5775556649))) (n 989855783 (l 6127878184) (n 8 (l 7621050409) (s 1178599465 (s 1354760235 (l 1497366573)))))))) (n 251658277 (n 5 (n 3552633189 (s 17180144294 (l 22435332136)) (n 6 (l 24096653351) (s 4940890151 (l 5997854761)))) (n 1098907686 (n 5121326246 (l 24620954406) (l 6513754152)) (n 7 (s 6887047207 (l 8266973225)) (n 1342177320 (l 8640266280) (s 1577058346 (l 1757413420)))))) (n 6 (n 6 (s 7038042151 (l 8489271337)) (n 1451229223 (l 9013559336) (s 1728053289 (l 1979711531)))) (n 310378535 (n 7 (l 9164554279) (s 1837105192 (l 2130706474))) (n 8 (l 2239758377) (s 356515881 (s 390070315 (l 406847533)))))))) (n 83886117 (n 5 (n 1119889253 (n 5 (s 17645718885 (l 24759360039)) (n 5284905510 (l 25296249702) (l 6731857960))) (n 6 (s 7268728871 (l 8791261225)) (n 1505755175 (l 9328132136) (s 1795162153 (l 2063597611))))) (n 343932966 (n 1539309606 (s 7361068262 (l 9546235944)) (n 7 (l 9709813799) (s 1958740008 (l 2281701418)))) (n 7 (n 1992294439 (l 12490637352) (s 2445279273 (l 2785017899))) (n 411041832 (s 2478833704 (l 2948595754)) (s 457179178 (s 490733612 (l 507510830))))))) (n 6 (n 6 (n 6 (l 9869197351) (n 2046820391 (l 12805210152) (s 2512388137 (l 2868903979)))) (n 444596263 (n 7 (l 12964593703) (s 2600468520 (l 3099590698))) (n 8 (l 3187671081) (s 511705129 (s 557842475 (l 591396909)))))) (n 96469031 (n 7 (s 2654994471 (l 3254779945)) (n 545259560 (l 3309305896) (s 612368426 (l 658505772)))) (n 8 (s 645922857 (l 713031723)) (n 104857641 (l 746586154) (s 4194347 (s 4194349 (l 4194351))))))))) (n 29360165 (n 5 (n 356515877 (n 5 (n 5356209509 (l 25917017126) (s 7440695335 (l 9101639721))) (n 1577058342 (s 7524685030 (l 9881780264)) (n 7 (l 9965666343) (s 2038431784 (l 2373976106))))) (n 6 (n 6 (l 10137632807) (n 2122317863 (l 13191086120) (s 2617245737 (l 2986344491)))) (n 461373479 (n 7 (l 13363052583) (s 2701131816 (l 3229614122))) (n 8 (l 3313500201) (s 536870953 (s 583008299 (l 616562733))))))) (n 109051942 (n 473956390 (n 2160066598 (s 10301300710 (l 13455327272)) (n 7 (l 13618905127) (s 2780823592 (l 3321888810)))) (n 7 (s 2831155239 (l 3485466665)) (n 587202600 (l 3535798312) (s 662700074 (l 708837420))))) (n 7 (n 599785511 (l 3615490088) (s 713031721 (l 788529195))) (n 121634856 (s 725614632 (l 838860842)) (n 9 (l 851443753) (s 130023466 (s 4194348 (l 4194350)))))))) (n 6 (n 6 (n 6 (n 6 (l 13887340583) (s 2894069799 (l 3590324265))) (n 616562727 (l 3716153384) (s 738197545 (l 813695019)))) (n 134217767 (n 7 (l 3779067943) (s 767557672 (l 889192490))) (n 8 (l 918552617) (s 146800681 (s 155189291 (l 4194349)))))) (n 4194343 (n 7 (n 784334887 (l 4840226856) (s 943718441 (l 1065353259))) (n 159383592 (s 960495656 (l 1119879210)) (s 171966506 (s 180355116 (l 4194350))))) (n 8 (s 184549417 (s 197132331 (l 205520941))) (n 4194345 (l 209715242) (n 10 (l 234881067) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t58 : Tab := (n 33554468 (n 88080420 (n 255854884 (n 759181860 (n 2353043940 (n 7415654948 (s 23266214692 (l 37837429990)) (n 5 (l 39288705573) (s 11555496614 (l 15103688744)))) (n 5 (s 11924605413 (s 17012368807 (l 20904411177))) (n 3594574886 (s 17670887014 (l 23295164456)) (n 7 (l 24113431143) (s 4622123048 (l 5486149674)))))) (n 5 (n 3720409637 (s 18232932582 (l 24138219560)) (n 6 (l 25535325031) (s 5184159783 (l 6329204777)))) (n 1140850726 (n 5482041894 (l 26051236582) (l 6845104168)) (n 7 (s 7335837735 (l 8715763753)) (n 1421869096 (l 9206497320) (s 1665138730 (l 1874853932))))))) (n 5 (n 1203784485 (n 5 (s 18815950053 (l 26294500775)) (n 5645621158 (l 26948839078) (l 7088373800))) (n 6 (s 7742685223 (l 9281994793)) (n 1585446951 (l 9936306216) (s 1908408361 (l 2197815339))))) (n 364904486 (n 1694498854 (s 7835028774 (l 10166992936)) (n 7 (l 10330570791) (s 2071986216 (l 2428502058)))) (n 7 (n 2181038119 (l 13291749416) (s 2592079913 (l 2965372971))) (n 436207656 (s 2701131816 (l 3128950826)) (s 490733610 (s 524288044 (l 541065262)))))))) (n 5 (n 369098789 (n 5 (n 5809203621 (l 27724795366) (s 7914651687 (l 9613344809))) (n 1749024806 (s 8216771366 (l 10510925864)) (n 7 (l 11035213863) (s 2151677992 (l 2529165354))))) (n 6 (n 6 (l 11278483495) (n 2315255847 (l 14457765928) (s 2772434985 (l 3183476779)))) (n 490733607 (n 7 (l 14701035559) (s 2936012840 (l 3426746410))) (n 8 (l 3590324265) (s 570425385 (s 624951339 (l 658505773))))))) (n 117440550 (n 494927910 (n 2369781798 (s 11521853286 (l 14801698856)) (n 7 (l 15044968487) (s 3015704616 (l 3527409706)))) (n 7 (s 3070230567 (l 3770679337)) (n 624951336 (l 3825205288) (s 704643114 (l 759169068))))) (n 7 (n 629145639 (l 3904897064) (s 759169065 (l 838860843))) (n 130023464 (s 763363368 (l 893386794)) (n 9 (l 897581097) (s 138412074 (s 4194348 (l 4194350))))))))) (n 5 (n 121634853 (n 5 (n 1774206309 (n 5 (l 28467197349) (s 8460043238 (l 10796138536))) (n 6 (l 11634999335) (n 2394947623 (l 14948499496) (s 2885681193 (l 3317694507))))) (n 515899430 (n 2420113446 (s 11781903398 (l 15305015336)) (n 7 (l 15548284967) (s 3128950824 (l 3674210346)))) (n 7 (s 3154116647 (l 3917479977)) (n 650117160 (l 3942645800) (s 738197546 (l 792723500)))))) (n 6 (n 6 (n 6 (l 15808331815) (s 3233808423 (l 4030726185))) (n 675282983 (l 4135583784) (s 817889321 (l 905969707)))) (n 150994983 (n 7 (l 4215275559) (s 843055144 (l 985661482))) (n 8 (l 1010827305) (s 163577897 (s 171966507 (l 4194349))))))) (n 37748774 (n 155189286 (n 696254502 (n 3284140070 (l 16026575334) (l 4248829992)) (n 7 (l 4299161639) (s 868220968 (l 1019215914)))) (n 7 (n 889192487 (l 5515509800) (s 1069547561 (l 1220542507))) (n 184549416 (s 1090519080 (l 1270874154)) (s 197132330 (s 205520940 (l 4194350)))))) (n 7 (n 188743719 (n 7 (l 5599395879) (s 1115684904 (l 1304428586))) (n 8 (l 1350565929) (s 218103849 (s 230686763 (l 239075373))))) (n 4194344 (s 222298152 (s 251658282 (l 264241196))) (n 9 (s 255852585 (l 285212715)) (n 4194346 (l 289407018) (s 4194348 (s 4194350 (l 4194352))))))))))
def t59 : Tab := (n 5 (n 41943077 (n 5 (n 528482341 (n 5 (s 8539742117 (l 11895046183)) (n 2474639398 (s 12360809126 (l 15816720424)) (n 7 (l 16622026791) (s 3242197032 (l 3829399594))))) (n 6 (n 6 (l 16978542631) (s 3321888807 (l 4185915433))) (n 704643111 (l 4265607208) (s 851443753 (l 947912747))))) (n 163577894 (n 717226022 (n 3376414758 (l 17171629734) (l 4378853416)) (n 7 (l 4433379367) (s 905969704 (l 1061158954)))) (n 7 (n 918552615 (l 5700059176) (s 1115684905 (l 1270874155))) (n 192938024 (s 1128267816 (l 1325400106)) (s 205520938 (s 213909548 (l 4194350))))))) (n 6 (n 6 (n 6 (l 4521459751) (n 947912743 (l 5830082600) (s 1149239337 (l 1312817195)))) (n 205520935 (n 7 (l 5918162983) (s 1191182376 (l 1400897578))) (n 8 (l 1442840617) (s 234881065 (s 247463979 (l 255852589)))))) (n 46137383 (n 7 (s 1220542503 (l 1476395049)) (n 247463976 (l 1505755176) (s 276824106 (l 289407020)))) (n 8 (s 289407017 (l 318767147)) (n 4194345 (l 331350058) (s 4194347 (s 4194349 (l 4194351)))))))) (n 4194342 (n 50331686 (n 213909542 (n 968884262 (s 4601151526 (l 5960106024)) (n 7 (l 6039797799) (s 1228931112 (l 1442840618)))) (n 7 (s 1249902631 (l 1522532393)) (n 255852584 (l 1543503912) (s 285212714 (l 297795628))))) (n 7 (n 264241191 (l 1581252648) (s 306184233 (l 335544363))) (n 54525992 (s 314572840 (l 356515882)) (n 9 (l 364904489) (s 4194346 (s 4194348 (l 4194350))))))) (n 7 (n 58720295 (n 7 (l 1610612775) (s 322961448 (l 364904490))) (n 8 (l 381681705) (s 62914601 (s 4194347 (l 4194349))))) (n 4194344 (n 67108904 (l 390070312) (s 71303210 (l 4194348))) (n 9 (s 75497513 (l 79691819)) (n 4194346 (l 83886122) (s 4194348 (s 4194350 (l 4194352)))))))))
def t60 : Tab := (n 255857763 (n 3 (n 1207985251 (n 3 (n 5826017379 (n 3 (n 28681292259 (l 2114212) (s 62391488549 (l 1737767))) (n 20351148356 (s 67294716708 (l 2110310)) (n 5 (l 2305509) (s 36432356070 (s 51762738664 (l 1026666)))))) (n 4 (n 4 (l 2425829) (s 40735817125 (s 63930618087 (l 1297897)))) (n 12465692773 (s 69811186406 (l 1575848)) (n 6 (l 1755047) (s 18643989287 (s 24759362665 (l 30509367339))))))) (n 4081134660 (n 13497516516 (n 41390144580 (l 2554468) (s 72994716966 (l 1651176))) (n 5 (s 75117144933 (l 1951847)) (n 21949169958 (l 2091238) (s 30975420648 (l 38000394282))))) (n 5 (n 23387848613 (l 2233510) (s 35329197927 (l 46259687785))) (n 6832631878 (s 36356838886 (l 51657857320)) (n 7 (s 51657896167 (l 1068649)) (n 9303111528 (l 1105000) (l 11475615786))))))) (n 4 (n 4 (n 4 (s 76811705701 (l 1994471)) (n 24595818053 (l 2258918) (s 37174720231 (l 47803222057)))) (n 7726037061 (n 5 (l 2425125) (s 40509277094 (l 56582046696))) (n 6 (s 60600296935 (l 1221993)) (n 11463213863 (l 1328296) (l 14243856425))))) (n 2432737349 (n 5 (s 40920386149 (s 64895329383 (l 1267945))) (n 12083994854 (s 66766061286 (l 1448424)) (n 7 (l 1537191) (s 17066885416 (l 20359151658))))) (n 6 (n 6 (l 1641703) (s 18065158951 (l 23202889769))) (n 3493909863 (s 24637725864 (l 30094131242)) (n 8 (l 31545360425) (s 4320133161 (s 5209325611 (l 6291456045))))))))) (n 834681348 (n 2655040580 (n 8057400324 (n 25464079652 (s 79479271492 (l 2315110)) (n 5 (l 2488933) (s 41843087014 (l 57966188392)))) (n 5 (s 44510717925 (s 66271078951 (l 1300201))) (n 13216471014 (s 68032756454 (l 1481000)) (n 7 (l 1564903) (s 17545047848 (l 20971520042)))))) (n 5 (n 13715612005 (s 74219410534 (l 1543272)) (n 6 (l 1722407) (s 20049095271 (l 25077743657)))) (n 4169205158 (n 20925726054 (l 1820518) (s 28475574248 (l 33768341546))) (n 7 (s 28945359719 (l 37287362601)) (n 5335154728 (l 38403643944) (s 6442450986 (l 7746879532))))))) (n 5 (n 4370533957 (n 5 (s 74714386469 (l 1750311)) (n 22087581030 (l 1844966) (s 29599666024 (l 34808528938)))) (n 6 (s 32279879783 (l 39988494377)) (n 6232832487 (l 43059402536) (s 7524581417 (l 9231663147))))) (n 1308643430 (n 6232839014 (s 33085229862 (l 44510659752)) (n 7 (l 46758847527) (n 8434745384 (l 944808) (l 10066329642)))) (n 7 (n 8728482983 (l 979816) (l 10871636009)) (n 1627389992 (l 11307843624) (s 1962934314 (l 2373976108)))))))) (n 4 (n 4 (n 4 (n 4 (n 4 (l 2554533) (s 45945191461 (s 68355664551 (l 1331369)))) (n 14424452485 (s 75007966182 (l 1577320)) (n 6 (l 1756839) (s 20938298279 (l 25786581033))))) (n 4622200837 (n 5 (s 76664804133 (l 1836327)) (n 23069052646 (l 1938726) (s 30602118056 (l 36045848618)))) (n 6 (s 33005505255 (l 41410363433)) (n 6509660231 (l 44053469416) (s 7818182697 (l 9428795435)))))) (n 1480613733 (n 5 (n 24088293797 (l 1984102) (s 35715052967 (l 43008393257))) (n 7252065734 (s 36545560486 (l 48293968360)) (n 7 (l 49577462823) (n 9252634664 (l 1004904) (l 10930356266))))) (n 6 (n 6 (l 53004244583) (n 10146181607 (l 1079144) (l 12289310761))) (n 1996488743 (n 7 (l 1114791) (l 13396607016)) (n 8 (l 16768827433) (s 2428502057 (s 2898264107 (l 3376414765)))))))) (n 482352741 (n 5 (n 7415659109 (n 5 (l 2058405) (s 37665452390 (l 49019598120))) (n 6 (l 53113308199) (n 10649506663 (l 1097128) (l 12687769641)))) (n 2223016486 (n 11270276326 (s 54958835686 (l 1128104)) (n 7 (l 1166183) (l 14466154536))) (n 7 (s 15296863911 (l 18371051561)) (n 2776629288 (l 19453181992) (s 3405774890 (l 3909091372)))))) (n 6 (n 6 (n 6 (l 1179559) (s 15569505319 (l 18882756649))) (n 3061841959 (l 20728250408) (n 8 (l 25652363305) (s 3678404649 (s 4420796459 (l 4928307245)))))) (n 612368423 (n 7 (s 20971851815 (l 26164068393)) (n 3946840104 (l 27183284264) (s 4664066090 (l 5440012332)))) (n 8 (s 4932501545 (l 5683281963)) (n 746586153 (l 5951717418) (s 889192491 (s 989855789 (l 1023410223))))))))))
def t61 : Tab := (n 171969380 (n 532685284 (n 1539337252 (n 4836114500 (n 14697099332 (s 47065119204 (s 76643777510 (l 1617256))) (n 5 (s 79827343013 (l 1874343)) (n 23685618758 (l 1977766) (s 31382271720 (l 37228642346))))) (n 5 (n 24805529317 (l 2077286) (s 36302267303 (l 44468011049))) (n 7554061926 (s 37044695398 (l 49514532520)) (n 7 (l 50810609255) (n 9529458728 (l 1034088) (l 11328815146)))))) (n 5 (n 7826700933 (n 5 (l 2166373) (s 39343213670 (l 52039539944))) (n 6 (l 56066142759) (n 10876003559 (l 1157032) (l 13270777897)))) (n 2382402182 (n 11404497190 (s 57056056422 (l 1207848)) (n 7 (l 1254567) (l 14973665320))) (n 7 (s 15611442535 (l 19092471849)) (n 2910847016 (l 20048773160) (s 3514826794 (l 4123000876))))))) (n 5 (n 2558566949 (n 5 (s 39968187813 (l 57790023143)) (n 12461471590 (s 59501354534 (l 1228392)) (n 7 (l 1278503) (l 15707668520)))) (n 6 (n 6 (l 1323239) (s 17104637479 (l 20522729513))) (n 3401580583 (l 22234005544) (n 8 (l 27703377961) (s 4022337577 (s 4819255339 (l 5473566765))))))) (n 746586150 (n 3632323942 (n 17444388390 (l 1355622) (l 23106420776)) (n 7 (s 23484274855 (l 29276241961)) (n 4475322408 (l 30207377448) (s 5263851562 (l 6174015532))))) (n 7 (n 4789895207 (l 30807162920) (s 5700059177 (l 6589251627))) (n 914358312 (s 6014631976 (l 7025459242)) (n 9 (l 7340032041) (s 1077936170 (s 1228931116 (l 1329594414))))))))) (n 5 (n 801124709 (n 5 (n 12461478565 (s 61376228454 (l 1255720)) (n 6 (l 1346535) (s 17385661607 (l 21139292201)))) (n 3745573990 (n 17951905254 (l 1390694) (l 23475519528)) (n 7 (s 24054709351 (l 29855055913)) (n 4647288872 (l 31016878120) (s 5435818026 (l 6383730732)))))) (n 6 (n 6 (s 25019408295 (l 30916214825)) (n 5213519911 (l 32585547816) (s 6060769321 (l 7017070635)))) (n 1027604519 (n 7 (l 33097756391) (s 6627000360 (l 7625244714))) (n 8 (l 8191475753) (s 1249902633 (s 1417674795 (l 1568669741))))))) (n 234881062 (n 1111490598 (n 5314267878 (s 25417873638 (l 33038532648)) (n 7 (l 33777242663) (s 6798966824 (l 7813988394)))) (n 7 (s 7138705447 (l 8552185897)) (n 1350565928 (l 8891924520) (s 1589641258 (l 1757413420))))) (n 7 (n 1434452007 (n 7 (l 512743) (l 9063890984)) (s 1690304553 (l 1929379883))) (n 285212712 (s 1774190632 (l 2030043178)) (n 9 (l 2113929257) (s 327155754 (s 343932972 (l 4194350)))))))))
def t62 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (s 83082194085 (l 1940903)) (n 25774431813 (l 2159014) (s 36914655335 (l 45797605417)))) (n 8128696389 (n 5 (l 2322277) (s 40215644198 (l 53335602600))) (n 6 (l 57488035559) (n 11429657671 (l 1190184) (l 13740539945))))) (n 2722145413 (n 5 (s 41432030885 (l 61107762663)) (n 12524389958 (s 62017978726 (l 1290600)) (n 7 (l 1342695) (l 16231956520)))) (n 6 (n 6 (l 1392743) (s 17452773671 (l 21357396009))) (n 3539992615 (l 23026729000) (n 8 (l 28823257129) (s 4215275561 (s 5024776235 (l 5800722477)))))))) (n 847263269 (n 5 (n 12889312933 (s 64635261414 (l 1322216)) (n 6 (l 1427559) (s 18404896231 (l 22334668841)))) (n 3967873094 (n 19080193062 (l 1510182) (l 24834474024)) (n 7 (s 25707289255 (l 31612469289)) (n 4877975592 (l 32996589608) (s 5775556650 (l 6782189612)))))) (n 6 (n 6 (s 26319675879 (l 32728154153)) (n 5356126247 (l 34879832104) (s 6387925033 (l 7470055467)))) (n 1086324775 (n 7 (l 35475982759) (s 6866075688 (l 8065646634))) (n 8 (l 8543797289) (s 1308622889 (s 1514143787 (l 1681915949)))))))) (n 281018405 (n 5 (n 4081123749 (n 5 (s 66132666085 (l 1460199)) (n 19868731174 (l 1538598) (l 25652363304))) (n 6 (s 27351484583 (l 33424408617)) (n 5666504743 (l 35798384680) (s 6631194665 (l 7738490923))))) (n 1249902630 (n 5800813606 (s 27938704038 (l 37035704360)) (n 7 (l 37761906471) (s 7419723816 (l 8594128938)))) (n 7 (s 7730102311 (l 9382658089)) (n 1480589352 (l 9693036584) (s 1757413418 (l 1967128620)))))) (n 6 (n 6 (n 6 (l 38793715175) (s 7931428903 (l 9625927721))) (n 1644167207 (n 7 (l 741671) (l 10137632808)) (s 1916796969 (l 2210398251)))) (n 343932967 (n 7 (l 10297016359) (s 2080374824 (l 2369781802))) (n 8 (l 2533359657) (s 398458921 (s 440401963 (l 457179181)))))))) (n 92274725 (n 5 (n 1291866405 (n 5 (n 20325920677 (l 1580966) (s 28169383527 (l 34582036521))) (n 6023113958 (s 28848876390 (l 38012977192)) (n 7 (l 38651112039) (s 7650410536 (l 8933867562))))) (n 6 (n 6 (l 39926193575) (s 8183087143 (l 9953083433))) (n 1702887463 (n 7 (l 802599) (l 10485760040)) (s 1988100137 (l 2306867243))))) (n 385876006 (n 1816133670 (n 8355175462 (l 40475655782) (n 7 (l 815143) (l 10758389800))) (n 7 (l 10938744871) (s 2210398248 (l 2537553962)))) (n 7 (n 2323644455 (l 14080278568) (s 2759852073 (l 3103785003))) (n 457179176 (s 2873098280 (l 3326083114)) (s 511705130 (s 553648172 (l 570425390))))))) (n 6 (n 6 (n 6 (n 6 (l 826791) (l 11182014503)) (n 2382364711 (l 14428405800) (s 2831155241 (l 3200253995)))) (n 499122215 (n 7 (l 14671675431) (s 3003121704 (l 3493855274))) (n 8 (l 3665821737) (s 570425385 (s 624951339 (l 666894381)))))) (n 109051943 (n 7 (n 3061841959 (l 18937282600) (s 3737124905 (l 4269801515))) (n 612368424 (s 3795845160 (l 4513071146)) (s 683671594 (s 738197548 (l 780140590))))) (n 8 (s 725614633 (s 796917803 (l 851443757))) (n 117440553 (l 838860842) (n 10 (l 952107051) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))))
def t63 : Tab := (n 104857636 (n 293606116 (n 885012612 (n 2759898148 (n 8392949924 (n 26588163236 (s 1454148 (l 2250406)) (n 5 (l 2420645) (s 42082144294 (l 55239848360)))) (n 5 (s 44472943717 (l 62718414695)) (n 13157740102 (s 65239252262 (l 1335016)) (n 7 (l 1396455) (s 16848519208 (l 19801309226)))))) (n 5 (n 13971449413 (s 68024336038 (l 1406632)) (n 6 (l 1524967) (s 18849501735 (l 23215472681)))) (n 4068540486 (n 19700960358 (l 1608870) (l 25715277864)) (n 7 (s 26671993703 (l 32833011753)) (n 5104468008 (l 34288435240) (s 6064963626 (l 7121928236))))))) (n 5 (n 4332785381 (n 5 (s 69735653221 (l 1568551)) (n 20846016582 (l 1650534) (l 27111981096))) (n 6 (s 28685296487 (l 35370565673)) (n 5863637031 (l 37807456296) (s 6987710505 (l 8225030187))))) (n 1312817190 (n 6111196582 (s 29259938918 (l 38860226600)) (n 7 (l 40161085607) (s 7713325096 (l 9084862506)))) (n 7 (s 8120172583 (l 9810477097)) (n 1568669736 (l 10217324584) (s 1853882410 (l 2101346348))))))) (n 5 (n 1350587493 (n 5 (n 21240304421 (l 1694246) (s 29587085543 (l 36544970793))) (n 6337694694 (s 30958647590 (l 40122712104)) (n 7 (l 41532642983) (s 8090812456 (l 9437184042))))) (n 6 (n 6 (l 42635771687) (s 8753512487 (l 10540285993))) (n 1795162151 (n 7 (l 899111) (l 11202986024)) (s 2113929257 (l 2453667883))))) (n 406847526 (n 1900019750 (n 8980147174 (l 43545955238) (n 7 (l 914599) (l 11450449960))) (n 7 (s 12025069607 (l 14503903273)) (s 2340421672 (s 2701131818 (l 3057647660))))) (n 7 (n 2445279271 (l 15325986856) (s 2927624233 (l 3305111595))) (n 486539304 (s 3032481832 (l 3531604010)) (n 9 (l 3636461609) (s 549453866 (s 591396908 (l 608174126))))))))) (n 5 (n 444596261 (n 5 (n 6509665317 (n 5 (l 1755237) (s 31935933926 (l 41376809000))) (n 6 (l 43969575271) (s 9068085287 (l 10896801833)))) (n 1967128614 (n 9340860774 (l 44854599590) (n 7 (l 941927) (l 11874074664))) (n 7 (s 12360613927 (l 15061745705)) (s 2428502056 (s 2810183722 (l 3191865388)))))) (n 6 (n 6 (n 6 (l 956839) (s 12708741159 (l 15418261545))) (n 2600468519 (l 16252928040) (s 3124756521 (l 3548381227)))) (n 549453863 (n 7 (l 16567500839) (s 3296722984 (l 3862954026))) (n 8 (l 4034920489) (s 637534249 (s 700448811 (l 742391853))))))) (n 130023462 (n 587202598 (n 2663383078 (n 12935384358 (l 971494) (l 16676552744)) (n 7 (l 16936599591) (s 3384803368 (l 3972005930)))) (n 7 (n 3447717927 (l 21793603624) (s 4232052777 (l 4861198379))) (n 700448808 (s 4294967336 (l 5121245226)) (s 788529194 (s 851443756 (l 893386798)))))) (n 7 (n 738197543 (n 7 (l 22162702375) (s 4383047720 (l 5230297130))) (n 8 (l 5381292073) (s 851443753 (s 939524139 (l 1002438701))))) (n 146800680 (s 889192488 (s 1002438698 (l 1090519084))) (n 9 (s 1040187433 (l 1153433643)) (n 155189290 (l 1191182378) (s 4194348 (s 4194350 (l 4194352))))))))))
def t64 : Tab := (n 5 (n 142606373 (n 5 (n 2021678629 (n 5 (s 32615433509 (l 45294995367)) (n 9605104870 (l 46758836646) (n 7 (l 970855) (l 12314476584)))) (n 6 (n 6 (l 1010407) (s 13065256999 (l 16005464105))) (n 2692743207 (l 16756244520) (s 3250585641 (l 3695181867))))) (n 608174118 (n 2751463462 (n 13258387110 (l 1039142) (l 17230200872)) (n 7 (l 17460887591) (s 3514826792 (l 4135583786)))) (n 7 (n 3573547047 (l 22552772648) (s 4399824937 (l 5062524971))) (n 729808936 (s 4458545192 (l 5326766122)) (s 826277930 (s 889192492 (l 931135534))))))) (n 6 (n 6 (n 6 (l 17779654695) (n 3665821735 (l 23056089128) (s 4525654057 (l 5209325611)))) (n 788529191 (n 7 (l 23374856231) (s 4676649000 (l 5599395882))) (n 8 (l 5750390825) (s 918552617 (s 1015021611 (l 1077936173)))))) (n 167772199 (n 7 (s 4768923687 (l 5876219945)) (n 977272872 (l 5968494632) (s 1107296298 (l 1203765292)))) (n 8 (s 1166016553 (l 1296039979)) (n 184549417 (l 1354760234) (s 192938027 (s 4194349 (l 4194351)))))))) (n 41943078 (n 180355110 (n 809500710 (n 3753902118 (s 18060883494 (l 23538434088)) (n 7 (l 23819452455) (s 4806672424 (l 5762973738)))) (n 7 (s 4894752807 (l 6043992105)) (n 1006633000 (l 6132072488) (s 1145045034 (l 1241514028))))) (n 7 (n 1027604519 (l 6262095912) (s 1233125417 (l 1371537451))) (n 205520936 (s 1254096936 (l 1459617834)) (n 9 (l 1480589353) (s 222298154 (s 230686764 (l 4194350))))))) (n 7 (n 218103847 (n 7 (l 6387925031) (s 1283457064 (l 1497366570))) (n 8 (l 1547698217) (s 243269673 (s 260046891 (l 268435501))))) (n 4194344 (n 255852584 (l 1577058344) (s 281018410 (l 297795628))) (n 9 (s 293601321 (l 318767147)) (n 4194346 (l 331350058) (s 4194348 (s 4194350 (l 4194352)))))))))
def t65 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 2542757) (s 46586917861 (l 66107458791))) (n 14516726821 (s 72076087142 (l 1458344)) (n 6 (l 1590567) (s 19944231975 (l 24188551209))))) (n 4534116517 (n 5 (s 74286557221 (l 1665511)) (n 21957531622 (l 1760102) (l 28080865320))) (n 6 (s 30291738471 (l 36737908777)) (n 6186598439 (l 39787167784) (s 7344226345 (l 8661237803)))))) (n 1409309221 (n 5 (n 22687362789 (l 1833254) (s 31373894631 (l 38637928489))) (n 6731963462 (s 32833533734 (l 42786095144)) (n 7 (l 44183484647) (s 8426356776 (l 9974054954))))) (n 6 (n 6 (l 45232088807) (s 9156165671 (l 11022630953))) (n 1891631143 (n 7 (l 952743) (l 11752439848)) (s 2243952681 (l 2600468523)))))) (n 465567781 (n 5 (n 6933297445 (n 5 (l 1894309) (s 33911489702 (l 44342181928))) (n 6 (l 47039855655) (s 9504292903 (l 11530141737)))) (n 2092957734 (n 9965821734 (l 48000384870) (n 7 (l 1014951) (l 12490637352))) (n 7 (s 13174308903 (l 15888023593)) (s 2566914088 (s 2990538794 (l 3401580588)))))) (n 6 (n 6 (n 6 (l 1045863) (s 13497270311 (l 16265510953))) (n 2768240679 (l 17272143912) (s 3313500201 (l 3779067947)))) (n 583008295 (n 7 (l 17595105319) (s 3514826792 (l 4102029354))) (n 8 (l 4303355945) (s 679477289 (s 750780459 (l 792723501)))))))) (n 150994981 (n 5 (n 2151712613 (n 5 (s 35039781285 (l 48453356007)) (n 10263624102 (l 50013674022) (n 7 (l 1045223) (l 12943622184)))) (n 6 (n 6 (l 1083303) (s 14071889959 (l 16877879337))) (n 2864709671 (l 18006147112) (s 3443523625 (l 3938451499))))) (n 641728550 (n 3045064742 (n 14369913254 (l 1111910) (l 18459131944)) (n 7 (l 19314769959) (s 3741319208 (l 4391436330)))) (n 7 (n 3921674279 (l 24691867688) (s 4689231913 (l 5381292075))) (n 775946280 (s 4869586984 (l 5679087658)) (s 880803882 (s 952107052 (l 994050094))))))) (n 6 (n 6 (n 6 (l 19742588967) (n 4018143271 (l 25279070248) (s 4819255337 (l 5540675627)))) (n 834666535 (n 7 (l 25706889255) (s 5096079400 (l 5968494634))) (n 8 (l 6245318697) (s 977272873 (s 1082130475 (l 1153433645)))))) (n 180355111 (n 7 (s 5192548391 (l 6375342121)) (n 1035993128 (l 6471811112) (s 1178599466 (l 1283457068)))) (n 8 (s 1237319721 (l 1379926059)) (n 197132329 (l 1438646314) (s 205520939 (s 4194349 (l 4194351))))))))) (n 50331685 (n 5 (n 662700069 (n 5 (n 10536260709 (l 51578173478) (n 6 (l 1113191) (s 14508097575 (l 17511219241)))) (n 3137339430 (n 14957121318 (l 1156646) (l 19075694632)) (n 7 (l 19855835175) (s 3879731240 (l 4571791402))))) (n 6 (n 6 (l 20342374439) (n 4152360999 (l 26109542440) (s 5007999017 (l 5771362347)))) (n 868220967 (n 7 (l 26545750055) (s 5280628776 (l 6207569962))) (n 8 (l 6480199721) (s 1019215913 (s 1132462123 (l 1203765293))))))) (n 201326630 (n 889192486 (n 4244635686 (s 20703325670 (l 26726105128)) (n 7 (l 27137146919) (s 5419040808 (l 6387925034)))) (n 7 (s 5511315495 (l 6798966825)) (n 1111490600 (l 6891241512) (s 1270874154 (l 1384120364))))) (n 7 (n 1132462119 (l 7029653544) (s 1363148841 (l 1522532395))) (n 230686760 (s 1384120360 (l 1614807082)) (n 9 (l 1635778601) (s 247463978 (s 255852588 (l 4194350)))))))) (n 6 (n 6 (n 6 (n 6 (l 27686600743) (s 5645533223 (l 6987710505))) (n 1166016551 (l 7214202920) (s 1405091881 (l 1572864043)))) (n 251658279 (n 7 (l 7348420647) (s 1459617832 (l 1707081770))) (n 8 (l 1761607721) (s 281018409 (s 297795627 (l 306184237)))))) (n 54525991 (n 7 (s 1493172263 (l 1803550761)) (n 301989928 (l 1837105192) (s 331350058 (l 348127276)))) (n 8 (s 352321577 (l 381681707)) (n 4194345 (l 402653226) (s 4194347 (s 4194349 (l 4194351)))))))))
def t66 : Tab := (n 4194341 (n 5 (n 209715237 (n 5 (n 3191902757 (n 5 (s 856293 (l 1147943)) (n 15368173542 (l 1200614) (l 19704840232))) (n 6 (l 21168652327) (n 4290773031 (l 27179089960) (s 5200937001 (l 6014631979))))) (n 922746918 (n 4345298982 (s 21580036582 (l 27808235560)) (n 7 (l 29087498279) (s 5611978792 (l 6643777578)))) (n 7 (s 5666504743 (l 7054819369)) (n 1157627944 (l 7109345320) (s 1325400106 (l 1447034924)))))) (n 6 (n 6 (n 6 (l 29691478055) (s 5804916775 (l 7247757353))) (n 1212153895 (l 7440695336) (s 1463812137 (l 1639972907)))) (n 264241191 (n 7 (l 7579107367) (s 1518338088 (l 1778384938))) (n 8 (l 1832910889) (s 293601321 (s 310378539 (l 318767149))))))) (n 62914598 (n 272629798 (n 1245708326 (n 5905580070 (l 30077700390) (l 7633633320)) (n 7 (l 7734296615) (s 1564475432 (l 1832910890)))) (n 7 (s 1598029863 (l 1933574185)) (n 327155752 (l 1967128616) (s 356515882 (l 373293100))))) (n 7 (n 335544359 (l 2013265960) (s 390070313 (l 419430443))) (n 67108904 (s 398458920 (l 452984874)) (n 9 (l 461373481) (s 4194346 (s 4194348 (l 4194350)))))))) (n 6 (n 6 (n 6 (n 6 (l 7893680167) (s 1644167207 (l 1992294441))) (n 348127271 (l 2071986216) (s 402653225 (l 432013355)))) (n 75497511 (n 7 (l 2118123559) (s 423624744 (l 478150698))) (n 8 (l 499122217) (s 79691817 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (s 436207655 (l 511705129)) (n 88080424 (l 524288040) (s 92274730 (l 4194348)))) (n 8 (s 100663337 (l 104857643)) (n 4194345 (l 113246250) (s 4194347 (s 4194349 (l 4194351))))))))
def t67 : Tab := (n 54525988 (n 155189284 (n 469770084 (n 1472225700 (n 4659951140 (n 14877459108 (s 48038206820 (s 75779719910 (l 1554472))) (n 5 (s 79697282981 (l 1757287)) (n 23324897510 (l 1839078) (s 29632757800 (l 34703671338))))) (n 5 (n 24776150949 (l 1930406) (s 33336857575 (l 40147877929))) (n 7025574438 (s 34926520038 (l 45210402856)) (n 7 (l 46603636967) (s 8896118824 (l 10519314474)))))) (n 5 (n 7386289125 (n 5 (l 2067045) (s 36293891622 (l 46762295336))) (n 6 (l 50022053351) (s 10263461927 (l 12071206953)))) (n 2185232422 (n 10561421990 (l 51389427814) (n 7 (l 1076647) (l 13438550056))) (n 7 (s 13958643751 (l 17049845801)) (s 2713714728 (s 3179282474 (l 3615490092))))))) (n 5 (n 2311098533 (n 5 (s 37392828261 (l 51859202663)) (n 10855032102 (l 53759241958) (n 7 (l 1120615) (l 13908312104)))) (n 6 (n 6 (l 1163879) (s 15007219751 (l 18098421801))) (n 3007316007 (l 19197329448) (s 3649044521 (l 4194304043))))) (n 675282982 (n 3250585638 (n 15301062118 (l 1207078) (l 19667091496)) (n 7 (s 20464009255 (l 24914165801)) (s 3942645800 (s 4664066090 (l 5251268652))))) (n 7 (n 4185915431 (l 26180845608) (s 4957667369 (l 5721030699))) (n 826277928 (s 5200937000 (l 6014631978)) (n 9 (l 6257901609) (s 939524138 (s 1019215916 (l 1061158958))))))))) (n 5 (n 738197541 (n 5 (n 11190585637 (l 55298592998) (n 6 (l 1200871) (s 15447621671 (l 18756927529)))) (n 3342860326 (n 16051854758 (l 1247654) (l 20296237096)) (n 7 (s 21453864999 (l 25769803817)) (s 4089446440 (s 4852809770 (l 5477761068)))))) (n 6 (n 6 (s 21894266919 (l 26428309545)) (n 4424990759 (l 28026339368) (s 5293211689 (l 6136266795)))) (n 918552615 (n 7 (l 28466741287) (s 5628756008 (l 6576668714))) (n 8 (l 6912213033) (s 1086324777 (s 1207959595 (l 1287651373))))))) (n 213909542 (n 981467174 (n 4517265446 (s 22376967206 (l 28655484968)) (n 7 (l 30052188199) (s 5775556648 (l 6765412394)))) (n 7 (s 5867831335 (l 7247757353)) (n 1178599464 (l 7340032040) (s 1354760234 (l 1476395052))))) (n 7 (n 1241514023 (l 7486832680) (s 1447034921 (l 1623195691))) (n 247463976 (s 1509949480 (l 1715470378)) (n 9 (l 1778384937) (s 264241194 (s 272629804 (l 4194350))))))))) (n 5 (n 218103845 (n 5 (n 3439384869 (n 5 (s 57114760933 (l 1248295)) (n 16530015462 (l 1286502) (l 20942159912))) (n 6 (s 22758293543 (l 27330084905)) (n 4567597095 (l 29146218536) (s 5498732585 (l 6392119339))))) (n 1015021606 (n 4869586982 (s 23236809574 (l 29792141352)) (n 7 (l 30983323687) (s 5976883240 (l 7038042154)))) (n 7 (s 6278873127 (l 7516192809)) (n 1228931112 (l 7818182696) (s 1413480490 (l 1543503916)))))) (n 6 (n 6 (n 6 (l 31666995239) (s 6421479463 (l 7721713705))) (n 1325400103 (l 8166309928) (s 1556086825 (l 1749024811)))) (n 281018407 (n 7 (l 8308916263) (s 1652555816 (l 1891631146))) (n 8 (l 1988100137) (s 314572841 (s 331350059 (l 339738669))))))) (n 67108902 (n 285212710 (n 1358954534 (n 6568280102 (l 32313339878) (l 8367636520)) (n 7 (l 8514437159) (s 1702887464 (l 1950351402)))) (n 7 (s 1736441895 (l 2097152041)) (n 348127272 (l 2130706472) (s 381681706 (l 398458924))))) (n 7 (n 352321575 (l 2181038120) (s 415236137 (l 448790571))) (n 71303208 (s 419430440 (l 482345002)) (n 9 (l 486539305) (s 4194346 (s 4194348 (l 4194350)))))))))
def t68 : Tab := (n 5 (n 71303205 (n 5 (n 1031798821 (n 5 (n 16978816165 (l 1344038) (s 23446159399 (l 28257026089))) (n 5016387622 (s 24113434214 (l 30761025576)) (n 7 (l 32254197799) (s 6186598440 (l 7319060522))))) (n 6 (n 6 (l 32942063655) (s 6635388967 (l 8006926377))) (n 1375731751 (l 8455716904) (s 1623195689 (l 1824522283))))) (n 297795622 (n 1392508966 (n 6782189606 (l 33601103974) (l 8665432104)) (n 7 (l 8812232743) (s 1769996328 (l 2034237482)))) (n 7 (s 1786773543 (l 2181038121)) (n 364904488 (l 2197815336) (s 398458922 (l 415236140)))))) (n 6 (n 6 (n 6 (s 9026142247 (l 11190403113)) (s 1837105191 (s 2248146985 (l 2529165355)))) (n 381681703 (l 2315255848) (n 8 (l 2810183721) (s 448790569 (s 482345003 (l 499122221)))))) (n 83886119 (n 7 (l 2365587495) (s 465567784 (l 532676650))) (n 8 (s 549453865 (l 616562731)) (n 88080425 (l 633339946) (s 4194347 (s 4194349 (l 4194351)))))))) (n 4194342 (n 88080422 (n 394264614 (n 1870659622 (n 9160359974 (l 604710) (l 11848908840)) (s 2382364712 (l 2826960938))) (n 7 (s 2415919143 (l 2961178665)) (n 482345000 (l 2994733096) (s 549453866 (l 583008300))))) (n 7 (s 494927911 (s 583008297 (l 650117163))) (n 100663336 (s 595591208 (l 683671594)) (n 9 (l 696254505) (s 104857642 (s 4194348 (l 4194350))))))) (n 7 (n 104857639 (l 612368424) (n 8 (l 729808937) (s 117440553 (s 121634859 (l 4194349))))) (n 4194344 (n 121634856 (l 746586152) (s 134217770 (l 138412076))) (n 9 (s 138412073 (l 150994987)) (n 4194346 (l 155189290) (s 4194348 (s 4194350 (l 4194352)))))))))
def t69 : Tab := (n 5 (n 25165861 (n 5 (n 306184229 (n 5 (n 5066802853 (n 5 (l 1407717) (s 24780348262 (l 31746687016))) (n 6 (l 34531704871) (s 6853492775 (l 8304721961)))) (n 1426063398 (n 7319060518 (l 35199156710) (l 8971616296)) (n 7 (l 9437184039) (s 1841299496 (l 2122317866))))) (n 6 (n 6 (s 9655287847 (l 11605639209)) (s 1891631143 (s 2340421673 (l 2638217259)))) (n 398458919 (l 2390753320) (n 8 (l 2906652713) (s 469762089 (s 503316523 (l 520093741))))))) (n 92274726 (n 406847526 (n 1925185574 (n 9776922662 (l 782758) (l 12595494952)) (s 2462056488 (l 2944401450))) (n 7 (s 2495610919 (l 3066036265)) (n 503316520 (l 3099590696) (s 574619690 (l 608174124))))) (n 7 (s 511705127 (s 608174121 (l 679477291))) (n 104857640 (s 616562728 (l 713031722)) (n 9 (l 721420329) (s 109051946 (s 4194348 (l 4194350)))))))) (n 6 (n 6 (n 6 (n 6 (s 12931039271 (l 16265510953)) (s 2550136871 (s 3158310953 (l 3674210347)))) (n 528482343 (l 3246391336) (n 8 (l 3976200233) (s 629145641 (s 700448811 (l 734003245)))))) (n 113246247 (s 654311464 (l 754974762)) (n 8 (s 780140585 (l 880803883)) (n 125829161 (l 905969706) (s 130023467 (s 4194349 (l 4194351))))))) (n 4194343 (n 7 (s 671088679 (l 801112105)) (n 134217768 (l 817889320) (s 146800682 (l 150994988)))) (n 8 (n 8 (l 985661481) (s 155189289 (s 167772203 (l 171966509)))) (n 4194345 (s 176160810 (l 188743724)) (n 10 (l 197132331) (s 4194347 (s 4194349 (s 4194351 (l 4194353)))))))))) (n 6 (n 29360166 (n 117440550 (n 541065254 (n 2596274214 (l 16932405288) (s 3326083112 (l 4005560362))) (n 7 (s 3372220455 (l 4173332521)) (n 675282984 (l 4219469864) (s 780140586 (l 851443756))))) (n 7 (s 687865895 (s 826277929 (l 931135531))) (n 138412072 (s 838860840 (l 977272874)) (n 9 (l 989855785) (s 150994986 (s 155189292 (l 4194350))))))) (n 7 (n 142606375 (l 859832360) (n 8 (l 1035993129) (s 163577897 (s 176160811 (l 180355117))))) (n 4194344 (n 167772200 (l 1056964648) (s 188743722 (l 201326636))) (n 9 (s 192938025 (l 213909547)) (n 4194346 (l 218103850) (s 4194348 (s 4194350 (l 4194352)))))))) (n 7 (n 33554471 (s 171966504 (l 192938026)) (n 8 (s 201326633 (l 222298155)) (n 4194345 (l 230686762) (s 4194347 (s 4194349 (l 4194351)))))) (n 8 (n 37748776 (s 205520936 (l 234881066)) (n 9 (l 239075369) (s 4194346 (s 4194348 (l 4194350))))) (n 9 (s 41943081 (s 4194347 (l 4194349))) (n 10 (s 46137386 (l 4194348)) (c 11 (l 50331691))))))))
def T : Tab := (n 1 (n 4194401 (n 1 (n 4194337 (n 1 (n 4194337 (n 1 t0 t1) (n 2 t2 t3)) (n 4194338 (n 4194338 t4 t5) (n 3 t6 t7))) (n 2 (n 2 (n 2 t8 t9) (n 4194403 t10 t11)) (n 4194403 (n 3 t12 t13) t14))) (n 4194402 (n 4194402 (n 4194402 (n 4194402 t15 t16) (n 3 t17 t18)) (n 3 (n 12583139 t19 t20) t21)) (n 3 (n 12582947 (n 3 t22 t23) t24) (n 4194340 t25 t26)))) (n 2 (n 2 (n 2 (n 2 (n 2 t27 t28) (n 12583203 t29 t30)) (n 12583139 (n 3 t31 t32) t33)) (n 12582947 (n 3 (n 33554979 t34 t35) t36) t37)) (n 4194339 (n 3 (n 25165859 t38 t39) t40) t41))) (n 2 (n 12582946 (n 8388834 (n 8388898 (n 8388962 (n 8389026 t42 t43) (n 3 t44 t45)) (n 3 (n 41943843 t46 t47) t48)) (n 3 (n 33554979 (n 3 t49 t50) t51) (n 20971556 t52 t53))) (n 3 (n 25165859 (n 3 (n 88081955 t54 t55) t56) t57) (n 4194340 t58 t59))) (n 3 (n 16777251 (n 3 (n 58721315 (n 3 t60 t61) t62) (n 37748772 t63 t64)) (n 4 t65 t66)) (n 4 (n 20971556 t67 t68) t69))))
def O : List (List Nat × Nat) := [([3,3,3,3,3,3,3,3,3,3,4], 6020), ([3,3,3,3,3,3,3,3,4], 1200), ([3,3,3,3,3,3,3,3,4,4,4], 11760), ([3,3,3,3,3,3,3,3,6], 1728), ([3,3,3,3,3,3,3,4,4,5], 6552), ([3,3,3,3,3,3,3,4,5], 2016), ([3,3,3,3,3,3,3,5], 640), ([3,3,3,3,3,3,4], 231), ([3,3,3,3,3,3,4,4], 720), ([3,3,3,3,3,3,4,4,4], 2223), ([3,3,3,3,3,3,4,4,4,4,4], 21952), ([3,3,3,3,3,3,5,5], 1080), ([3,3,3,3,3,4,4,4,5], 3765), ([3,3,3,3,3,4,4,5], 1215), ([3,3,3,3,3,4,4,7], 1568), ([3,3,3,3,3,4,5,6], 1782), ([3,3,3,3,4,4,4,4], 1280), ([3,3,3,3,4,4,4,4,4], 4032), ([3,3,3,3,4,4,4,4,6], 6000), ([3,3,3,3,4,4,5,5], 2025), ([3,3,3,3,4,4,6], 585), ([3,3,3,4,4,4,4,4,5], 6776), ([3,3,3,4,4,4,4,5], 2112), ([3,3,3,4,4,4,4,7], 2800), ([3,3,3,4,4,4,5], 657), ([3,3,3,4,4,4,5,6], 3096), ([3,3,3,4,4,5,6], 960), ([3,3,4,4,4,4], 225), ([3,3,4,4,4,4,4,4,4,4], 22720), ([3,3,4,4,4,4,4,6], 3256), ([3,3,4,4,4,4,5,5], 3480), ([3,3,4,4,4,4,6], 1024), ([3,3,4,4,4,5,5,6], 5088), ([3,4,4,4,4,5,6], 1648)]
def U : List Nat := [1,1,2,3,5,8,16,24,45,81,135,231,432,720,1280,2306,4106,7346,13173,22720]
def tops19 : List (List Nat) := [[3,3,4,4,4,4,4,4,4,4]]
def tops20 : List (List Nat) := [[4,4,4,4,4,4,4,4,4,4], [3,3,3,3,4,4,4,4,4,4,4]]
def F := chkE T O
def k0 : t0.allR F [1,1,1,1,1,1,1] 0 46 = true := by decide +kernel
def k1 : t0.allR F [1,1,1,1,1,1,1] 46 49 = true := by decide +kernel
def k2 : t0.allR F [1,1,1,1,1,1,1] 95 46 = true := by decide +kernel
def k3 : t0.allFrom F [1,1,1,1,1,1,1] 141 = true := by decide +kernel
def k4 : t1.allR F [1,1,1,1,1,1] 0 46 = true := by decide +kernel
def k5 : t1.allR F [1,1,1,1,1,1] 46 50 = true := by decide +kernel
def k6 : t1.allR F [1,1,1,1,1,1] 96 52 = true := by decide +kernel
def k7 : t1.allFrom F [1,1,1,1,1,1] 148 = true := by decide +kernel
def k8 : t2.allR F [2,1,1,1,1,1] 0 46 = true := by decide +kernel
def k9 : t2.allR F [2,1,1,1,1,1] 46 46 = true := by decide +kernel
def k10 : t2.allR F [2,1,1,1,1,1] 92 49 = true := by decide +kernel
def k11 : t2.allFrom F [2,1,1,1,1,1] 141 = true := by decide +kernel
def k12 : t3.allR F [1,1,1,1,1] 0 51 = true := by decide +kernel
def k13 : t3.allR F [1,1,1,1,1] 51 60 = true := by decide +kernel
def k14 : t3.allFrom F [1,1,1,1,1] 111 = true := by decide +kernel
def k15 : t4.allR F [2,2,1,1,1,1] 0 46 = true := by decide +kernel
def k16 : t4.allR F [2,2,1,1,1,1] 46 50 = true := by decide +kernel
def k17 : t4.allR F [2,2,1,1,1,1] 96 46 = true := by decide +kernel
def k18 : t4.allR F [2,2,1,1,1,1] 142 53 = true := by decide +kernel
def k19 : t4.allFrom F [2,2,1,1,1,1] 195 = true := by decide +kernel
def k20 : t5.allR F [2,1,1,1,1] 0 47 = true := by decide +kernel
def k21 : t5.allR F [2,1,1,1,1] 47 53 = true := by decide +kernel
def k22 : t5.allFrom F [2,1,1,1,1] 100 = true := by decide +kernel
def k23 : t6.allR F [3,1,1,1,1] 0 51 = true := by decide +kernel
def k24 : t6.allR F [3,1,1,1,1] 51 60 = true := by decide +kernel
def k25 : t6.allR F [3,1,1,1,1] 111 60 = true := by decide +kernel
def k26 : t6.allFrom F [3,1,1,1,1] 171 = true := by decide +kernel
def k27 : t7.allR F [1,1,1,1] 0 74 = true := by decide +kernel
def k28 : t7.allFrom F [1,1,1,1] 74 = true := by decide +kernel
def k29 : t8.allR F [2,2,2,1,1,1] 0 46 = true := by decide +kernel
def k30 : t8.allR F [2,2,2,1,1,1] 46 46 = true := by decide +kernel
def k31 : t8.allR F [2,2,2,1,1,1] 92 49 = true := by decide +kernel
def k32 : t8.allFrom F [2,2,2,1,1,1] 141 = true := by decide +kernel
def k33 : t9.allR F [2,2,1,1,1] 0 45 = true := by decide +kernel
def k34 : t9.allR F [2,2,1,1,1] 45 48 = true := by decide +kernel
def k35 : t9.allR F [2,2,1,1,1] 93 57 = true := by decide +kernel
def k36 : t9.allFrom F [2,2,1,1,1] 150 = true := by decide +kernel
def k37 : t10.allR F [3,2,1,1,1] 0 47 = true := by decide +kernel
def k38 : t10.allR F [3,2,1,1,1] 47 51 = true := by decide +kernel
def k39 : t10.allR F [3,2,1,1,1] 98 54 = true := by decide +kernel
def k40 : t10.allFrom F [3,2,1,1,1] 152 = true := by decide +kernel
def k41 : t11.allR F [2,1,1,1] 0 62 = true := by decide +kernel
def k42 : t11.allFrom F [2,1,1,1] 62 = true := by decide +kernel
def k43 : t12.allR F [3,3,1,1,1] 0 51 = true := by decide +kernel
def k44 : t12.allR F [3,3,1,1,1] 51 60 = true := by decide +kernel
def k45 : t12.allR F [3,3,1,1,1] 111 60 = true := by decide +kernel
def k46 : t12.allFrom F [3,3,1,1,1] 171 = true := by decide +kernel
def k47 : t13.allR F [3,1,1,1] 0 60 = true := by decide +kernel
def k48 : t13.allFrom F [3,1,1,1] 60 = true := by decide +kernel
def k49 : t14.allR F [1,1,1] 0 72 = true := by decide +kernel
def k50 : t14.allFrom F [1,1,1] 72 = true := by decide +kernel
def k51 : t15.allR F [2,2,2,2,1,1] 0 46 = true := by decide +kernel
def k52 : t15.allR F [2,2,2,2,1,1] 46 50 = true := by decide +kernel
def k53 : t15.allR F [2,2,2,2,1,1] 96 46 = true := by decide +kernel
def k54 : t15.allR F [2,2,2,2,1,1] 142 53 = true := by decide +kernel
def k55 : t15.allFrom F [2,2,2,2,1,1] 195 = true := by decide +kernel
def k56 : t16.allR F [2,2,2,1,1] 0 47 = true := by decide +kernel
def k57 : t16.allR F [2,2,2,1,1] 47 53 = true := by decide +kernel
def k58 : t16.allFrom F [2,2,2,1,1] 100 = true := by decide +kernel
def k59 : t17.allR F [3,2,2,1,1] 0 45 = true := by decide +kernel
def k60 : t17.allR F [3,2,2,1,1] 45 48 = true := by decide +kernel
def k61 : t17.allR F [3,2,2,1,1] 93 49 = true := by decide +kernel
def k62 : t17.allFrom F [3,2,2,1,1] 142 = true := by decide +kernel
def k63 : t18.allR F [2,2,1,1] 0 60 = true := by decide +kernel
def k64 : t18.allFrom F [2,2,1,1] 60 = true := by decide +kernel
def k65 : t19.allR F [3,3,2,1,1] 0 47 = true := by decide +kernel
def k66 : t19.allR F [3,3,2,1,1] 47 51 = true := by decide +kernel
def k67 : t19.allR F [3,3,2,1,1] 98 54 = true := by decide +kernel
def k68 : t19.allFrom F [3,3,2,1,1] 152 = true := by decide +kernel
def k69 : t20.allR F [3,2,1,1] 0 49 = true := by decide +kernel
def k70 : t20.allFrom F [3,2,1,1] 49 = true := by decide +kernel
def k71 : t21.allR F [2,1,1] 0 64 = true := by decide +kernel
def k72 : t21.allR F [2,1,1] 64 81 = true := by decide +kernel
def k73 : t21.allFrom F [2,1,1] 145 = true := by decide +kernel
def k74 : t22.allR F [3,3,3,1,1] 0 51 = true := by decide +kernel
def k75 : t22.allR F [3,3,3,1,1] 51 60 = true := by decide +kernel
def k76 : t22.allR F [3,3,3,1,1] 111 60 = true := by decide +kernel
def k77 : t22.allFrom F [3,3,3,1,1] 171 = true := by decide +kernel
def k78 : t23.allR F [3,3,1,1] 0 60 = true := by decide +kernel
def k79 : t23.allFrom F [3,3,1,1] 60 = true := by decide +kernel
def k80 : t24.allR F [3,1,1] 0 60 = true := by decide +kernel
def k81 : t24.allR F [3,1,1] 60 73 = true := by decide +kernel
def k82 : t24.allFrom F [3,1,1] 133 = true := by decide +kernel
def k83 : t25.allR F [4,1,1] 0 80 = true := by decide +kernel
def k84 : t25.allFrom F [4,1,1] 80 = true := by decide +kernel
def k85 : t26.allFrom F [1,1] 0 = true := by decide +kernel
def k86 : t27.allR F [2,2,2,2,2,1] 0 46 = true := by decide +kernel
def k87 : t27.allR F [2,2,2,2,2,1] 46 46 = true := by decide +kernel
def k88 : t27.allR F [2,2,2,2,2,1] 92 49 = true := by decide +kernel
def k89 : t27.allFrom F [2,2,2,2,2,1] 141 = true := by decide +kernel
def k90 : t28.allR F [2,2,2,2,1] 0 45 = true := by decide +kernel
def k91 : t28.allR F [2,2,2,2,1] 45 48 = true := by decide +kernel
def k92 : t28.allR F [2,2,2,2,1] 93 57 = true := by decide +kernel
def k93 : t28.allFrom F [2,2,2,2,1] 150 = true := by decide +kernel
def k94 : t29.allR F [3,2,2,2,1] 0 47 = true := by decide +kernel
def k95 : t29.allR F [3,2,2,2,1] 47 51 = true := by decide +kernel
def k96 : t29.allR F [3,2,2,2,1] 98 54 = true := by decide +kernel
def k97 : t29.allFrom F [3,2,2,2,1] 152 = true := by decide +kernel
def k98 : t30.allR F [2,2,2,1] 0 62 = true := by decide +kernel
def k99 : t30.allFrom F [2,2,2,1] 62 = true := by decide +kernel
def k100 : t31.allR F [3,3,2,2,1] 0 45 = true := by decide +kernel
def k101 : t31.allR F [3,3,2,2,1] 45 48 = true := by decide +kernel
def k102 : t31.allR F [3,3,2,2,1] 93 49 = true := by decide +kernel
def k103 : t31.allFrom F [3,3,2,2,1] 142 = true := by decide +kernel
def k104 : t32.allR F [3,2,2,1] 0 49 = true := by decide +kernel
def k105 : t32.allR F [3,2,2,1] 49 57 = true := by decide +kernel
def k106 : t32.allFrom F [3,2,2,1] 106 = true := by decide +kernel
def k107 : t33.allR F [2,2,1] 0 60 = true := by decide +kernel
def k108 : t33.allR F [2,2,1] 60 73 = true := by decide +kernel
def k109 : t33.allFrom F [2,2,1] 133 = true := by decide +kernel
def k110 : t34.allR F [3,3,3,2,1] 0 47 = true := by decide +kernel
def k111 : t34.allR F [3,3,3,2,1] 47 51 = true := by decide +kernel
def k112 : t34.allR F [3,3,3,2,1] 98 54 = true := by decide +kernel
def k113 : t34.allFrom F [3,3,3,2,1] 152 = true := by decide +kernel
def k114 : t35.allR F [3,3,2,1] 0 49 = true := by decide +kernel
def k115 : t35.allFrom F [3,3,2,1] 49 = true := by decide +kernel
def k116 : t36.allR F [3,2,1] 0 54 = true := by decide +kernel
def k117 : t36.allR F [3,2,1] 54 57 = true := by decide +kernel
def k118 : t36.allFrom F [3,2,1] 111 = true := by decide +kernel
def k119 : t37.allR F [2,1] 0 67 = true := by decide +kernel
def k120 : t37.allR F [2,1] 67 73 = true := by decide +kernel
def k121 : t37.allFrom F [2,1] 140 = true := by decide +kernel
def k122 : t38.allR F [3,3,3,1] 0 57 = true := by decide +kernel
def k123 : t38.allR F [3,3,3,1] 57 67 = true := by decide +kernel
def k124 : t38.allR F [3,3,3,1] 124 67 = true := by decide +kernel
def k125 : t38.allFrom F [3,3,3,1] 191 = true := by decide +kernel
def k126 : t39.allR F [3,3,1] 0 67 = true := by decide +kernel
def k127 : t39.allFrom F [3,3,1] 67 = true := by decide +kernel
def k128 : t40.allR F [3,1] 0 73 = true := by decide +kernel
def k129 : t40.allR F [3,1] 73 83 = true := by decide +kernel
def k130 : t40.allFrom F [3,1] 156 = true := by decide +kernel
def k131 : t41.allR F [1] 0 92 = true := by decide +kernel
def k132 : t41.allR F [1] 92 122 = true := by decide +kernel
def k133 : t41.allFrom F [1] 214 = true := by decide +kernel
def k134 : t42.allR F [2,2,2,2,2,2] 0 12 = true := by decide +kernel
def k135 : t42.allR F [2,2,2,2,2,2] 12 12 = true := by decide +kernel
def k136 : t42.allR F [2,2,2,2,2,2] 24 11 = true := by decide +kernel
def k137 : t42.allR F [2,2,2,2,2,2] 35 15 = true := by decide +kernel
def k138 : t42.allR F [2,2,2,2,2,2] 50 13 = true := by decide +kernel
def k139 : t42.allR F [2,2,2,2,2,2] 63 16 = true := by decide +kernel
def k140 : t42.allR F [2,2,2,2,2,2] 79 18 = true := by decide +kernel
def k141 : t42.allR F [2,2,2,2,2,2] 97 15 = true := by decide +kernel
def k142 : t42.allR F [2,2,2,2,2,2] 112 13 = true := by decide +kernel
def k143 : t42.allR F [2,2,2,2,2,2] 125 16 = true := by decide +kernel
def k144 : t42.allR F [2,2,2,2,2,2] 141 20 = true := by decide +kernel
def k145 : t42.allR F [2,2,2,2,2,2] 161 19 = true := by decide +kernel
def k146 : t42.allR F [2,2,2,2,2,2] 180 24 = true := by decide +kernel
def k147 : t42.allFrom F [2,2,2,2,2,2] 204 = true := by decide +kernel
def k148 : t43.allR F [2,2,2,2,2] 0 13 = true := by decide +kernel
def k149 : t43.allR F [2,2,2,2,2] 13 16 = true := by decide +kernel
def k150 : t43.allR F [2,2,2,2,2] 29 20 = true := by decide +kernel
def k151 : t43.allR F [2,2,2,2,2] 49 21 = true := by decide +kernel
def k152 : t43.allR F [2,2,2,2,2] 70 26 = true := by decide +kernel
def k153 : t43.allR F [2,2,2,2,2] 96 27 = true := by decide +kernel
def k154 : t43.allFrom F [2,2,2,2,2] 123 = true := by decide +kernel
def k155 : t44.allR F [3,2,2,2,2] 0 12 = true := by decide +kernel
def k156 : t44.allR F [3,2,2,2,2] 12 14 = true := by decide +kernel
def k157 : t44.allR F [3,2,2,2,2] 26 16 = true := by decide +kernel
def k158 : t44.allR F [3,2,2,2,2] 42 21 = true := by decide +kernel
def k159 : t44.allR F [3,2,2,2,2] 63 17 = true := by decide +kernel
def k160 : t44.allR F [3,2,2,2,2] 80 24 = true := by decide +kernel
def k161 : t44.allR F [3,2,2,2,2] 104 22 = true := by decide +kernel
def k162 : t44.allR F [3,2,2,2,2] 126 26 = true := by decide +kernel
def k163 : t44.allFrom F [3,2,2,2,2] 152 = true := by decide +kernel
def k164 : t45.allR F [2,2,2,2] 0 24 = true := by decide +kernel
def k165 : t45.allR F [2,2,2,2] 24 32 = true := by decide +kernel
def k166 : t45.allR F [2,2,2,2] 56 40 = true := by decide +kernel
def k167 : t45.allFrom F [2,2,2,2] 96 = true := by decide +kernel
def k168 : t46.allR F [3,3,2,2,2] 0 13 = true := by decide +kernel
def k169 : t46.allR F [3,3,2,2,2] 13 16 = true := by decide +kernel
def k170 : t46.allR F [3,3,2,2,2] 29 20 = true := by decide +kernel
def k171 : t46.allR F [3,3,2,2,2] 49 21 = true := by decide +kernel
def k172 : t46.allR F [3,3,2,2,2] 70 26 = true := by decide +kernel
def k173 : t46.allR F [3,3,2,2,2] 96 24 = true := by decide +kernel
def k174 : t46.allR F [3,3,2,2,2] 120 34 = true := by decide +kernel
def k175 : t46.allFrom F [3,3,2,2,2] 154 = true := by decide +kernel
def k176 : t47.allR F [3,2,2,2] 0 26 = true := by decide +kernel
def k177 : t47.allR F [3,2,2,2] 26 33 = true := by decide +kernel
def k178 : t47.allFrom F [3,2,2,2] 59 = true := by decide +kernel
def k179 : t48.allR F [2,2,2] 0 31 = true := by decide +kernel
def k180 : t48.allR F [2,2,2] 31 40 = true := by decide +kernel
def k181 : t48.allR F [2,2,2] 71 57 = true := by decide +kernel
def k182 : t48.allFrom F [2,2,2] 128 = true := by decide +kernel
def k183 : t49.allR F [3,3,3,2,2] 0 12 = true := by decide +kernel
def k184 : t49.allR F [3,3,3,2,2] 12 14 = true := by decide +kernel
def k185 : t49.allR F [3,3,3,2,2] 26 16 = true := by decide +kernel
def k186 : t49.allR F [3,3,3,2,2] 42 21 = true := by decide +kernel
def k187 : t49.allR F [3,3,3,2,2] 63 17 = true := by decide +kernel
def k188 : t49.allR F [3,3,3,2,2] 80 24 = true := by decide +kernel
def k189 : t49.allR F [3,3,3,2,2] 104 22 = true := by decide +kernel
def k190 : t49.allR F [3,3,3,2,2] 126 26 = true := by decide +kernel
def k191 : t49.allFrom F [3,3,3,2,2] 152 = true := by decide +kernel
def k192 : t50.allR F [3,3,2,2] 0 23 = true := by decide +kernel
def k193 : t50.allR F [3,3,2,2] 23 29 = true := by decide +kernel
def k194 : t50.allR F [3,3,2,2] 52 34 = true := by decide +kernel
def k195 : t50.allFrom F [3,3,2,2] 86 = true := by decide +kernel
def k196 : t51.allR F [3,2,2] 0 26 = true := by decide +kernel
def k197 : t51.allR F [3,2,2] 26 32 = true := by decide +kernel
def k198 : t51.allR F [3,2,2] 58 40 = true := by decide +kernel
def k199 : t51.allR F [3,2,2] 98 56 = true := by decide +kernel
def k200 : t51.allFrom F [3,2,2] 154 = true := by decide +kernel
def k201 : t52.allR F [4,2,2] 0 32 = true := by decide +kernel
def k202 : t52.allR F [4,2,2] 32 41 = true := by decide +kernel
def k203 : t52.allR F [4,2,2] 73 54 = true := by decide +kernel
def k204 : t52.allFrom F [4,2,2] 127 = true := by decide +kernel
def k205 : t53.allR F [2,2] 0 68 = true := by decide +kernel
def k206 : t53.allFrom F [2,2] 68 = true := by decide +kernel
def k207 : t54.allR F [3,3,3,3,2] 0 13 = true := by decide +kernel
def k208 : t54.allR F [3,3,3,3,2] 13 16 = true := by decide +kernel
def k209 : t54.allR F [3,3,3,3,2] 29 20 = true := by decide +kernel
def k210 : t54.allR F [3,3,3,3,2] 49 21 = true := by decide +kernel
def k211 : t54.allR F [3,3,3,3,2] 70 26 = true := by decide +kernel
def k212 : t54.allR F [3,3,3,3,2] 96 24 = true := by decide +kernel
def k213 : t54.allR F [3,3,3,3,2] 120 34 = true := by decide +kernel
def k214 : t54.allFrom F [3,3,3,3,2] 154 = true := by decide +kernel
def k215 : t55.allR F [3,3,3,2] 0 26 = true := by decide +kernel
def k216 : t55.allR F [3,3,3,2] 26 33 = true := by decide +kernel
def k217 : t55.allFrom F [3,3,3,2] 59 = true := by decide +kernel
def k218 : t56.allR F [3,3,2] 0 29 = true := by decide +kernel
def k219 : t56.allR F [3,3,2] 29 33 = true := by decide +kernel
def k220 : t56.allR F [3,3,2] 62 46 = true := by decide +kernel
def k221 : t56.allFrom F [3,3,2] 108 = true := by decide +kernel
def k222 : t57.allR F [3,2] 0 30 = true := by decide +kernel
def k223 : t57.allR F [3,2] 30 43 = true := by decide +kernel
def k224 : t57.allR F [3,2] 73 54 = true := by decide +kernel
def k225 : t57.allR F [3,2] 127 65 = true := by decide +kernel
def k226 : t57.allFrom F [3,2] 192 = true := by decide +kernel
def k227 : t58.allR F [4,2] 0 40 = true := by decide +kernel
def k228 : t58.allR F [4,2] 40 56 = true := by decide +kernel
def k229 : t58.allR F [4,2] 96 71 = true := by decide +kernel
def k230 : t58.allFrom F [4,2] 167 = true := by decide +kernel
def k231 : t59.allFrom F [2] 0 = true := by decide +kernel
def k232 : t60.allR F [3,3,3,3,3] 0 4 = true := by decide +kernel
def k233 : t60.allR F [3,3,3,3,3] 4 2 = true := by decide +kernel
def k234 : t60.allR F [3,3,3,3,3] 6 3 = true := by decide +kernel
def k235 : t60.allR F [3,3,3,3,3] 9 3 = true := by decide +kernel
def k236 : t60.allR F [3,3,3,3,3] 12 4 = true := by decide +kernel
def k237 : t60.allR F [3,3,3,3,3] 16 4 = true := by decide +kernel
def k238 : t60.allR F [3,3,3,3,3] 20 6 = true := by decide +kernel
def k239 : t60.allR F [3,3,3,3,3] 26 4 = true := by decide +kernel
def k240 : t60.allR F [3,3,3,3,3] 30 4 = true := by decide +kernel
def k241 : t60.allR F [3,3,3,3,3] 34 5 = true := by decide +kernel
def k242 : t60.allR F [3,3,3,3,3] 39 7 = true := by decide +kernel
def k243 : t60.allR F [3,3,3,3,3] 46 6 = true := by decide +kernel
def k244 : t60.allR F [3,3,3,3,3] 52 6 = true := by decide +kernel
def k245 : t60.allR F [3,3,3,3,3] 58 8 = true := by decide +kernel
def k246 : t60.allR F [3,3,3,3,3] 66 8 = true := by decide +kernel
def k247 : t60.allR F [3,3,3,3,3] 74 13 = true := by decide +kernel
def k248 : t60.allR F [3,3,3,3,3] 87 5 = true := by decide +kernel
def k249 : t60.allR F [3,3,3,3,3] 92 7 = true := by decide +kernel
def k250 : t60.allR F [3,3,3,3,3] 99 8 = true := by decide +kernel
def k251 : t60.allR F [3,3,3,3,3] 107 12 = true := by decide +kernel
def k252 : t60.allR F [3,3,3,3,3] 119 10 = true := by decide +kernel
def k253 : t60.allR F [3,3,3,3,3] 129 17 = true := by decide +kernel
def k254 : t60.allR F [3,3,3,3,3] 146 7 = true := by decide +kernel
def k255 : t60.allR F [3,3,3,3,3] 153 8 = true := by decide +kernel
def k256 : t60.allR F [3,3,3,3,3] 161 11 = true := by decide +kernel
def k257 : t60.allR F [3,3,3,3,3] 172 12 = true := by decide +kernel
def k258 : t60.allR F [3,3,3,3,3] 184 16 = true := by decide +kernel
def k259 : t60.allR F [3,3,3,3,3] 200 18 = true := by decide +kernel
def k260 : t60.allFrom F [3,3,3,3,3] 218 = true := by decide +kernel
def k261 : t61.allR F [3,3,3,3] 0 11 = true := by decide +kernel
def k262 : t61.allR F [3,3,3,3] 11 10 = true := by decide +kernel
def k263 : t61.allR F [3,3,3,3] 21 13 = true := by decide +kernel
def k264 : t61.allR F [3,3,3,3] 34 16 = true := by decide +kernel
def k265 : t61.allR F [3,3,3,3] 50 19 = true := by decide +kernel
def k266 : t61.allR F [3,3,3,3] 69 25 = true := by decide +kernel
def k267 : t61.allR F [3,3,3,3] 94 30 = true := by decide +kernel
def k268 : t61.allFrom F [3,3,3,3] 124 = true := by decide +kernel
def k269 : t62.allR F [3,3,3] 0 9 = true := by decide +kernel
def k270 : t62.allR F [3,3,3] 9 13 = true := by decide +kernel
def k271 : t62.allR F [3,3,3] 22 18 = true := by decide +kernel
def k272 : t62.allR F [3,3,3] 40 25 = true := by decide +kernel
def k273 : t62.allR F [3,3,3] 65 24 = true := by decide +kernel
def k274 : t62.allR F [3,3,3] 89 35 = true := by decide +kernel
def k275 : t62.allFrom F [3,3,3] 124 = true := by decide +kernel
def k276 : t63.allR F [4,3,3] 0 13 = true := by decide +kernel
def k277 : t63.allR F [4,3,3] 13 14 = true := by decide +kernel
def k278 : t63.allR F [4,3,3] 27 19 = true := by decide +kernel
def k279 : t63.allR F [4,3,3] 46 27 = true := by decide +kernel
def k280 : t63.allR F [4,3,3] 73 38 = true := by decide +kernel
def k281 : t63.allR F [4,3,3] 111 46 = true := by decide +kernel
def k282 : t63.allFrom F [4,3,3] 157 = true := by decide +kernel
def k283 : t64.allR F [3,3] 0 48 = true := by decide +kernel
def k284 : t64.allFrom F [3,3] 48 = true := by decide +kernel
def k285 : t65.allR F [4,3] 0 13 = true := by decide +kernel
def k286 : t65.allR F [4,3] 13 22 = true := by decide +kernel
def k287 : t65.allR F [4,3] 35 34 = true := by decide +kernel
def k288 : t65.allR F [4,3] 69 43 = true := by decide +kernel
def k289 : t65.allR F [4,3] 112 54 = true := by decide +kernel
def k290 : t65.allFrom F [4,3] 166 = true := by decide +kernel
def k291 : t66.allFrom F [3] 0 = true := by decide +kernel
def k292 : t67.allR F [4,4] 0 16 = true := by decide +kernel
def k293 : t67.allR F [4,4] 16 28 = true := by decide +kernel
def k294 : t67.allR F [4,4] 44 52 = true := by decide +kernel
def k295 : t67.allFrom F [4,4] 96 = true := by decide +kernel
def k296 : t68.allFrom F [4] 0 = true := by decide +kernel
def k297 : t69.allFrom F [] 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_ok : Tab.all (chkE T O) T = true :=
  all_top (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k0 (all_step k1 (all_step k2 k3))) (all_step k4 (all_step k5 (all_step k6 k7)))) (all_n rfl (all_step k8 (all_step k9 (all_step k10 k11))) (all_step k12 (all_step k13 k14)))) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k15 (all_step k16 (all_step k17 (all_step k18 k19)))) (all_step k20 (all_step k21 k22))) (all_n rfl (all_step k23 (all_step k24 (all_step k25 k26))) (all_step k27 k28)))) (all_n rfl (all_n rfl (all_n rfl (all_step k29 (all_step k30 (all_step k31 k32))) (all_step k33 (all_step k34 (all_step k35 k36)))) (all_n (by decide +kernel) (all_step k37 (all_step k38 (all_step k39 k40))) (all_step k41 k42))) (all_n (by decide +kernel) (all_n rfl (all_step k43 (all_step k44 (all_step k45 k46))) (all_step k47 k48)) (all_step k49 k50)))) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k51 (all_step k52 (all_step k53 (all_step k54 k55)))) (all_step k56 (all_step k57 k58))) (all_n rfl (all_step k59 (all_step k60 (all_step k61 k62))) (all_step k63 k64))) (all_n rfl (all_n (by decide +kernel) (all_step k65 (all_step k66 (all_step k67 k68))) (all_step k69 k70)) (all_step k71 (all_step k72 k73)))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k74 (all_step k75 (all_step k76 k77))) (all_step k78 k79)) (all_step k80 (all_step k81 k82))) (all_n (by decide +kernel) (all_step k83 k84) k85)))) (all_n rfl (all_n rfl (all_n rfl (all_n rfl (all_n rfl (all_step k86 (all_step k87 (all_step k88 k89))) (all_step k90 (all_step k91 (all_step k92 k93)))) (all_n (by decide +kernel) (all_step k94 (all_step k95 (all_step k96 k97))) (all_step k98 k99))) (all_n (by decide +kernel) (all_n rfl (all_step k100 (all_step k101 (all_step k102 k103))) (all_step k104 (all_step k105 k106))) (all_step k107 (all_step k108 k109)))) (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_step k110 (all_step k111 (all_step k112 k113))) (all_step k114 k115)) (all_step k116 (all_step k117 k118))) (all_step k119 (all_step k120 k121)))) (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_step k122 (all_step k123 (all_step k124 k125))) (all_step k126 k127)) (all_step k128 (all_step k129 k130))) (all_step k131 (all_step k132 k133))))) (all_n rfl (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k134 (all_step k135 (all_step k136 (all_step k137 (all_step k138 (all_step k139 (all_step k140 (all_step k141 (all_step k142 (all_step k143 (all_step k144 (all_step k145 (all_step k146 k147))))))))))))) (all_step k148 (all_step k149 (all_step k150 (all_step k151 (all_step k152 (all_step k153 k154))))))) (all_n rfl (all_step k155 (all_step k156 (all_step k157 (all_step k158 (all_step k159 (all_step k160 (all_step k161 (all_step k162 k163)))))))) (all_step k164 (all_step k165 (all_step k166 k167))))) (all_n rfl (all_n (by decide +kernel) (all_step k168 (all_step k169 (all_step k170 (all_step k171 (all_step k172 (all_step k173 (all_step k174 k175))))))) (all_step k176 (all_step k177 k178))) (all_step k179 (all_step k180 (all_step k181 k182))))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k183 (all_step k184 (all_step k185 (all_step k186 (all_step k187 (all_step k188 (all_step k189 (all_step k190 k191)))))))) (all_step k192 (all_step k193 (all_step k194 k195)))) (all_step k196 (all_step k197 (all_step k198 (all_step k199 k200))))) (all_n (by decide +kernel) (all_step k201 (all_step k202 (all_step k203 k204))) (all_step k205 k206)))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_step k207 (all_step k208 (all_step k209 (all_step k210 (all_step k211 (all_step k212 (all_step k213 k214))))))) (all_step k215 (all_step k216 k217))) (all_step k218 (all_step k219 (all_step k220 k221)))) (all_step k222 (all_step k223 (all_step k224 (all_step k225 k226))))) (all_n (by decide +kernel) (all_step k227 (all_step k228 (all_step k229 k230))) k231))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k232 (all_step k233 (all_step k234 (all_step k235 (all_step k236 (all_step k237 (all_step k238 (all_step k239 (all_step k240 (all_step k241 (all_step k242 (all_step k243 (all_step k244 (all_step k245 (all_step k246 (all_step k247 (all_step k248 (all_step k249 (all_step k250 (all_step k251 (all_step k252 (all_step k253 (all_step k254 (all_step k255 (all_step k256 (all_step k257 (all_step k258 (all_step k259 k260)))))))))))))))))))))))))))) (all_step k261 (all_step k262 (all_step k263 (all_step k264 (all_step k265 (all_step k266 (all_step k267 k268)))))))) (all_step k269 (all_step k270 (all_step k271 (all_step k272 (all_step k273 (all_step k274 k275))))))) (all_n (by decide +kernel) (all_step k276 (all_step k277 (all_step k278 (all_step k279 (all_step k280 (all_step k281 k282)))))) (all_step k283 k284))) (all_n rfl (all_step k285 (all_step k286 (all_step k287 (all_step k288 (all_step k289 k290))))) k291)) (all_n rfl (all_n (by decide +kernel) (all_step k292 (all_step k293 (all_step k294 k295))) k296) k297))))
def u_ok : uOK U = true := by decide +kernel
def coarse0 : coarseOK T 0 1 = true := by decide +kernel
def coarse1 : coarseOK T 1 1 = true := by decide +kernel
def coarse2 : coarseOK T 2 2 = true := by decide +kernel
def coarse3 : coarseOK T 3 3 = true := by decide +kernel
def coarse4 : coarseOK T 4 5 = true := by decide +kernel
def coarse5 : coarseOK T 5 8 = true := by decide +kernel
def coarse6 : coarseOK T 6 16 = true := by decide +kernel
def coarse7 : coarseOK T 7 24 = true := by decide +kernel
def coarse8 : coarseOK T 8 45 = true := by decide +kernel
def coarse9 : coarseOK T 9 81 = true := by decide +kernel
def coarse10 : coarseOK T 10 135 = true := by decide +kernel
def coarse11 : coarseOK T 11 231 = true := by decide +kernel
def coarse12 : coarseOK T 12 432 = true := by decide +kernel
def coarse13 : coarseOK T 13 720 = true := by decide +kernel
def coarse14 : coarseOK T 14 1280 = true := by decide +kernel
def coarse15 : coarseOK T 15 2306 = true := by decide +kernel
def coarse16 : coarseOK T 16 4106 = true := by decide +kernel
def coarse17 : coarseOK T 17 7346 = true := by decide +kernel
def coarse18 : coarseOK T 18 13173 = true := by decide +kernel
def coarse19 : coarseOK T 19 22720 = true := by decide +kernel
def top_ok19 : topOK T 19 22233 tops19 = true := by decide +kernel
def top_ok20 : topOK T 20 39918 tops20 = true := by decide +kernel
end A340708F.DP.Gen

namespace A340708F
open Finset OMA.S_oeis_a340708
namespace Final
open DP

def LS : List (ℕ × ℕ) := [(44444333333, 21952)] ++ [(43333333333, 6020), (433333333, 1200), (44433333333, 11760), (633333333, 1728), (5443333333, 6552), (543333333, 2016), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (55333333, 1080), (544433333, 3765), (54433333, 1215), (74433333, 1568), (65433333, 1782), (44443333, 1280), (444443333, 4032), (644443333, 6000), (55443333, 2025), (6443333, 585), (544444333, 6776), (54444333, 2112), (74444333, 2800), (5444333, 657), (65444333, 3096), (6544333, 960), (444433, 225), (4444444433, 22720), (64444433, 3256), (55444433, 3480), (6444433, 1024), (65544433, 5088), (6544443, 1648)]

theorem o_nil {V : Type} [Fintype V] [DecidableEq V] :
    ∀ e ∈ ([] : List (List ℕ × ℕ)), ∀ n, SB V n ↑e.1 e.2 :=
  fun _ h => absurd h List.not_mem_nil

theorem o_cons {V : Type} [Fintype V] [DecidableEq V] {d : List ℕ} {s : ℕ} {l : List (List ℕ × ℕ)}
    (h : ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → Simple w A → g ∈ A →
      degs w A = (d : Multiset ℕ) → tau w A g ≤ (s : ℤ))
    (ht : ∀ e ∈ l, ∀ n, SB V n ↑e.1 e.2) : ∀ e ∈ (d, s) :: l, ∀ n, SB V n ↑e.1 e.2 := by
  intro e he n
  rcases List.mem_cons.mp he with h1 | h1
  · rw [h1]
    intro w A g hw hs hg _ hd
    exact h w A g hw hs hg hd
  · exact ht e h1 n

theorem oracle_ok {V : Type} [Fintype V] [DecidableEq V] (hS : SBH LS) :
    ∀ e ∈ DP.Gen.O, ∀ n, SB V n ↑e.1 e.2 :=
  o_cons (d := [3,3,3,3,3,3,3,3,3,3,4]) (s := 6020)
    (hS.get (n := 43333333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,3,4]) (s := 1200)
    (hS.get (n := 433333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,3,4,4,4]) (s := 11760)
    (hS.get (n := 44433333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,3,6]) (s := 1728)
    (hS.get (n := 633333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,4,4,5]) (s := 6552)
    (hS.get (n := 5443333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,4,5]) (s := 2016)
    (hS.get (n := 543333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,5]) (s := 640)
    (hS.get (n := 53333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4]) (s := 231)
    (hS.get (n := 4333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4,4]) (s := 720)
    (hS.get (n := 44333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4,4,4]) (s := 2223)
    (hS.get (n := 444333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4,4,4,4,4]) (s := 21952)
    (hS.get (n := 44444333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,5,5]) (s := 1080)
    (hS.get (n := 55333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,4,4,4,5]) (s := 3765)
    (hS.get (n := 544433333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,4,4,5]) (s := 1215)
    (hS.get (n := 54433333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,4,4,7]) (s := 1568)
    (hS.get (n := 74433333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,4,5,6]) (s := 1782)
    (hS.get (n := 65433333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,4,4]) (s := 1280)
    (hS.get (n := 44443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,4,4,4]) (s := 4032)
    (hS.get (n := 444443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,4,4,6]) (s := 6000)
    (hS.get (n := 644443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,5,5]) (s := 2025)
    (hS.get (n := 55443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,6]) (s := 585)
    (hS.get (n := 6443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,4,4,4,5]) (s := 6776)
    (hS.get (n := 544444333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,4,4,5]) (s := 2112)
    (hS.get (n := 54444333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,4,4,7]) (s := 2800)
    (hS.get (n := 74444333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,4,5]) (s := 657)
    (hS.get (n := 5444333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,4,5,6]) (s := 3096)
    (hS.get (n := 65444333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,5,6]) (s := 960)
    (hS.get (n := 6544333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,4,4,4,4]) (s := 225)
    (hS.get (n := 444433) (by decide) (by norm_num)) (
  o_cons (d := [3,3,4,4,4,4,4,4,4,4]) (s := 22720)
    (hS.get (n := 4444444433) (by decide) (by norm_num)) (
  o_cons (d := [3,3,4,4,4,4,4,6]) (s := 3256)
    (hS.get (n := 64444433) (by decide) (by norm_num)) (
  o_cons (d := [3,3,4,4,4,4,5,5]) (s := 3480)
    (hS.get (n := 55444433) (by decide) (by norm_num)) (
  o_cons (d := [3,3,4,4,4,4,6]) (s := 1024)
    (hS.get (n := 6444433) (by decide) (by norm_num)) (
  o_cons (d := [3,3,4,4,4,5,5,6]) (s := 5088)
    (hS.get (n := 65544433) (by decide) (by norm_num)) (
  o_cons (d := [3,4,4,4,4,5,6]) (s := 1648)
    (hS.get (n := 6544443) (by decide) (by norm_num)) (
  o_nil))))))))))))))))))))))))))))))))))

theorem good_all {V : Type} [Fintype V] [DecidableEq V] (hS : SBH LS) (n : ℕ) :
    Good V DP.Gen.T n :=
  good DP.Gen.all_ok (oracle_ok hS) n

theorem coarse_all : ∀ m, m < DP.Gen.U.length → coarseOK DP.Gen.T m (DP.Gen.U.getD m 0) = true
  | 0, _ => DP.Gen.coarse0
  | 1, _ => DP.Gen.coarse1
  | 2, _ => DP.Gen.coarse2
  | 3, _ => DP.Gen.coarse3
  | 4, _ => DP.Gen.coarse4
  | 5, _ => DP.Gen.coarse5
  | 6, _ => DP.Gen.coarse6
  | 7, _ => DP.Gen.coarse7
  | 8, _ => DP.Gen.coarse8
  | 9, _ => DP.Gen.coarse9
  | 10, _ => DP.Gen.coarse10
  | 11, _ => DP.Gen.coarse11
  | 12, _ => DP.Gen.coarse12
  | 13, _ => DP.Gen.coarse13
  | 14, _ => DP.Gen.coarse14
  | 15, _ => DP.Gen.coarse15
  | 16, _ => DP.Gen.coarse16
  | 17, _ => DP.Gen.coarse17
  | 18, _ => DP.Gen.coarse18
  | 19, _ => DP.Gen.coarse19
  | m + 20, h => by
    have h' : m + 20 < 20 := h
    omega

theorem ub {V : Type} [Fintype V] [DecidableEq V] (hS : SBH LS) (m : ℕ) (hm : m < 20) :
    UB V (fun k => DP.Gen.U.getD k 0) m :=
  ub_all (good_all hS) DP.Gen.u_ok coarse_all (by decide) m hm

theorem upper19 {LD : List (ℕ × ℕ)} (hS : SBH LS) (hD : DENH LD)
    (hm : ∀ p ∈ [(4444444433, 22233)], p ∈ LD) : ∀ d ∈ Denominators 19, d ≤ 22233 := by
  intro d hd
  obtain ⟨r, hr, rfl⟩ := hd
  obtain ⟨w, A, s, t, hw, hs, ht, hst, hc, hds, hres⟩ := bridge (by decide : 0 < 19) hr
  have h1 : UB (Vertex 19) (fun k => DP.Gen.U.getD k 0) (17 + 1) := ub hS (17 + 1) (by decide)
  have h0 : UB (Vertex 19) (fun k => DP.Gen.U.getD k 0) 17 := ub hS 17 (by decide)
  rcases top (m := 17) (t := 22233) (tops := DP.Gen.tops19) (good_all hS) h1 h0 (by decide)
    (by decide) DP.Gen.top_ok19 (by decide) hw ht hds with h | ⟨hsimple, dl, hdm, hdd⟩
  · exact den_le_of_tau_le hw hs ht hst hc hres (le_of_lt h)
  · have hdm' : dl ∈ [[3, 3, 4, 4, 4, 4, 4, 4, 4, 4]] := hdm
    rcases List.mem_cons.mp hdm' with h' | hdm'
    · subst h'
      exact hD.get hw hsimple hs ht hst hc hres (n := 4444444433) (T := 22233)
        (hm _ (by decide)) (by norm_num) hdd
    exact absurd hdm' List.not_mem_nil

theorem upper20 {LD : List (ℕ × ℕ)} (hS : SBH LS) (hD : DENH LD)
    (hm : ∀ p ∈ [(4444444444, 39918), (44444443333, 39918)], p ∈ LD) : ∀ d ∈ Denominators 20, d ≤ 39918 := by
  intro d hd
  obtain ⟨r, hr, rfl⟩ := hd
  obtain ⟨w, A, s, t, hw, hs, ht, hst, hc, hds, hres⟩ := bridge (by decide : 0 < 20) hr
  have h1 : UB (Vertex 20) (fun k => DP.Gen.U.getD k 0) (18 + 1) := ub hS (18 + 1) (by decide)
  have h0 : UB (Vertex 20) (fun k => DP.Gen.U.getD k 0) 18 := ub hS 18 (by decide)
  rcases top (m := 18) (t := 39918) (tops := DP.Gen.tops20) (good_all hS) h1 h0 (by decide)
    (by decide) DP.Gen.top_ok20 (by decide) hw ht hds with h | ⟨hsimple, dl, hdm, hdd⟩
  · exact den_le_of_tau_le hw hs ht hst hc hres (le_of_lt h)
  · have hdm' : dl ∈ [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4]] := hdm
    rcases List.mem_cons.mp hdm' with h' | hdm'
    · subst h'
      exact hD.get hw hsimple hs ht hst hc hres (n := 4444444444) (T := 39918)
        (hm _ (by decide)) (by norm_num) hdd
    rcases List.mem_cons.mp hdm' with h' | hdm'
    · subst h'
      exact hD.get hw hsimple hs ht hst hc hres (n := 44444443333) (T := 39918)
        (hm _ (by decide)) (by norm_num) hdd
    exact absurd hdm' List.not_mem_nil


theorem link (hS : SBH LS) (hD : DENH [(4444444433, 22233), (4444444444, 39918), (44444443333, 39918)]) :
    (∀ d ∈ Denominators 19, d ≤ 22233) ∧ (∀ d ∈ Denominators 20, d ≤ 39918) :=
  ⟨upper19 hS hD (by decide), upper20 hS hD (by decide)⟩

end Final
end A340708F

theorem OMA.solution : OMA.R_oeis_a340708_R2.H4 := A340708F.Final.link
