/-
The coarse bound `U m` for all graphs with at most `m` edges, and the top-level reduction:
a graph with `m + 2` edges has tree count below the threshold unless it is a simple graph whose
degree list is one of the listed top classes.

A vertex of degree 0, 1 or 2 and a multiple edge are removed by deletion–contraction; what is
left is a simple graph of minimum degree at least 3, whose sorted degree list is one of the lists
enumerated by `parts`.
-/
import A340708F.DPSound

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

/-- Every graph with at most `m` edges has tree count at most `U m`. -/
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

/-- A vertex of degree one: the tree count equals that of the graph with the vertex contracted. -/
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

/-- Deletion–contraction at an edge `y u` where `y` has degree two or the edge is multiple. -/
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

/-- Either the two smaller bounds apply, or the graph is simple with minimum degree at least 3. -/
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

/-- The sorted degree list of a graph with all degrees at least 3 is enumerated by `parts`. -/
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

/-- The coarse bounds hold for all graphs. -/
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

/-- Top level: with `m + 2` edges the tree count is below `t`, or the graph is simple and its
degree list is one of `tops`. -/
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
