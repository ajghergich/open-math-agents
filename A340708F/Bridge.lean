/-
Bridge from the catalog's circuit definition to multigraphs:
a resistance of an admissible network is a resistance of a connected multigraph with `n` edges,
its reduced denominator divides the tree count, and an integer potential pins it down exactly.
-/
import A340708F.Statement
import A340708F.DC
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace A340708F

open Matrix Finset OMA.S_oeis_a340708

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `r` is the voltage difference of a unit current from `s` to `t` in the graph `(w, A)`. -/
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

/-- An integer potential `y` with `L y = D (e_s - e_t)` away from `t` determines the resistance. -/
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

/-- The reduced denominator of a resistance divides the tree count. -/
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
    -- right side: restrict the row sum to `S`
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
    -- left side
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

/-- For a connected graph the reduced denominator is at most the tree count. -/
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

/-! ### From the catalog's networks to graphs -/

section Circuit

variable {n : ℕ}

/-- Number of resistors between `a` and `b`. -/
def wOf (R : Resistors n) : Vertex n → Vertex n → ℕ :=
  fun a b => (Finset.univ.filter (fun e : Fin n => R e = (a, b) ∨ R e = (b, a))).card

/-- Vertices that carry a resistor. -/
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

/-- Sums over neighbours, counted with multiplicity, are sums over incident resistors. -/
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

/-- Every admissible network is a connected multigraph with `n` edges. -/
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
  -- adjacency along every terminal path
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
  -- terminals carry a resistor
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
  have hsymm : Symmetric (Adj (wOf R) (AOf R)) := by
    intro a b hab
    exact ⟨hab.2.1, hab.1, Ne.symm hab.2.2.1, by rw [hw b a]; exact hab.2.2.2⟩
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
      (Relation.ReflTransGen.symmetric hsymm (hfrom a ha)) (hfrom b hb)
  refine ⟨wOf R, AOf R, s, t, hw, hsA, htA, hst, hconn, dsum_wOf R hloop, volt, hr, ?_⟩
  intro x _
  rw [← hkcl x]
  have := sum_wOf R hloop x (fun c => volt x - volt c)
  rw [this]

end Circuit

end A340708F
