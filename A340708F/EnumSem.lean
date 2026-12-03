/-
Semantic layer of the certified search: codes are labelled simple graphs.
If every code is closed, every simple graph with the class's degree multiset has a labelling whose
code passes the leaf check; the leaf check bounds the tree count; an exceptional code with pair
certificates bounds every resistance denominator.
-/
import A340708F.EnumSound
import A340708F.Elim
import A340708F.DC
import A340708F.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

/-- `e` labels the vertices of `A` by `0..v-1` with the class's degree vector. -/
structure Lab (C : Cls) (w : V → V → ℕ) (A : Finset V) (e : ℕ → V) : Prop where
  inj : ∀ i, i < C.v → ∀ j, j < C.v → e i = e j → i = j
  mem : ∀ x, x ∈ A ↔ ∃ i, i < C.v ∧ e i = x
  deg : ∀ i, i < C.v → deg w A (e i) = C.degs.getD i 0

/-- `c` is the code of the graph under the labelling `e`. -/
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

/-! ### Building codes -/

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

/-! ### Relabelling -/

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

/-- If all codes are closed, some labelling of the graph has a code passing the leaf check. -/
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

/-! ### The leaf check -/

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

/-! ### From degree multisets to labellings -/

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

/-- Main statement for one class: every simple graph with the class's degrees has tree count at
most `B` or is, under some labelling, one of the exceptional codes. -/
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

/-! ### Terminal-pair certificates -/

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

/-- A checked pair certificate bounds the reduced denominator between the two labelled vertices. -/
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
  -- index of a vertex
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

/-- All terminal pairs of an exceptional code. -/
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
