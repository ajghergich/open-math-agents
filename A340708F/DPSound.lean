/-
Soundness of the degree-sequence recursion.

`Good V T n`: every bound the checker reads from the table `T` holds for all graphs on the ambient
vertex type `V` whose size (vertices + degree sum) is at most `n`.  If every table entry passes
`chkE` and the enumerated classes obey their recorded bounds, then `Good V T n` holds for all `n`.

The simple-graph rule deletes and contracts the edges at one vertex in turn (the "star" lemma);
the multigraph rule deletes and contracts one edge of a multiple edge.
-/
import A340708F.DPDefs
import A340708F.DC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

/-! ### List-level facts about the checker -/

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

theorem find_spec (f : List ℕ → ℕ → ℕ → Bool → Bool) : ∀ (T : Tab) (x : ℕ) (q : List ℕ)
    (sp : ℕ × ℕ), T.find x q = some sp → T.all f = true → ∃ o, f q sp.1 sp.2 o = true
  | Tab.leaf, _, _, _, h, _ => by
    have h' : (none : Option (ℕ × ℕ)) = some _ := h
    cases h'
  | Tab.node l k d s p o r, x, q, sp, h, ha => by
    have ha' : (l.all f && f d s p o && r.all f) = true := ha
    rw [Bool.and_eq_true, Bool.and_eq_true] at ha'
    obtain ⟨⟨hl, hf⟩, hr⟩ := ha'
    have h' : (bif Nat.blt x k then l.find x q else bif Nat.blt k x then r.find x q
        else bif beqL d q then some (s, p) else none) = some sp := h
    cases h1 : Nat.blt x k with
    | true =>
      rw [h1] at h'
      exact find_spec f l x q sp h' hl
    | false =>
      rw [h1] at h'
      cases h2 : Nat.blt k x with
      | true =>
        rw [h2] at h'
        exact find_spec f r x q sp h' hr
      | false =>
        rw [h2] at h'
        cases h3 : beqL d q with
        | false =>
          rw [h3] at h'
          have h'' : (none : Option (ℕ × ℕ)) = some sp := h'
          cases h''
        | true =>
          rw [h3] at h'
          have hdq := beqL_eq d q h3
          subst hdq
          have hsp : (s, p) = sp := Option.some.inj h'
          subst hsp
          exact ⟨o, hf⟩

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

/-! ### Graph facts -/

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

/-! ### Semantic bounds -/

/-- Every graph on `V` of size at most `n` with degree multiset `ds` has tree count `≤ b`. -/
def MB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A → A.card + dsum w A ≤ n →
    degs w A = ds → tau w A g ≤ (b : ℤ)

/-- The same for simple graphs. -/
def SB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → Simple w A → g ∈ A →
    A.card + dsum w A ≤ n → degs w A = ds → tau w A g ≤ (b : ℤ)

/-- Every bound read from the table holds for graphs of size at most `n`. -/
def Good (V : Type*) [Fintype V] [DecidableEq V] (T : Tab) (n : ℕ) : Prop :=
  ∀ (d : List ℕ) (b : ℕ), (getM T d = some b → MB V n ↑d b) ∧ (getS T d = some b → SB V n ↑d b)

/-- Bounds for the pieces of the star decomposition; `O` are the degrees of the other vertices. -/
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

/-- Deleting and contracting the edges at `y` one after another. -/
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

/-! ### The two rules -/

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

/-! ### All table bounds hold -/

theorem entry_sound {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) {n : ℕ} (hG : Good V T n) {a b' : ℕ} {l : List ℕ}
    {sp : ℕ × ℕ} (hf : T.find (key (a :: b' :: l)) (a :: b' :: l) = some sp) (ha : a ≠ 0) :
    SB V (n + 1) ↑(a :: b' :: l) sp.1 ∧
    (sp.2 ≠ 0 → ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → ¬ Simple w A → g ∈ A →
      A.card + dsum w A ≤ n + 1 → degs w A = ↑(a :: b' :: l) →
      tau w A g ≤ ((Nat.pred sp.2 : ℕ) : ℤ)) := by
  obtain ⟨o, hchk⟩ := find_spec (chkE T O) T _ _ sp hf hT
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
          else pickM (T.find (key (a :: b' :: l)) (a :: b' :: l))) = some b := h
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
        cases hf : T.find (key (a :: b' :: l)) (a :: b' :: l) with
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
          else pickS (T.find (key (a :: b' :: l)) (a :: b' :: l))) = some b := h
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
          cases hf : T.find (key (a :: b' :: l)) (a :: b' :: l) with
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

/-- If every entry of the table passes its check and the enumerated classes obey their recorded
bounds, every bound read from the table is true. -/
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
