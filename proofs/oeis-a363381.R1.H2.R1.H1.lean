import OMAReductions.R_oeis_a363381_R1_H2_R1

/-!
If a tile reaches opposite edges of an odd square, the tile is a straight bar.
The tiling definitions are from the catalog statement submitted by trnorga.
This file adapts AJ Ghergich's full-span proof from the math-is-hard repository,
results/young-full-span, to the catalog definitions and the H1 step.
-/

namespace OMA.YoungOddSpan
open OMA.S_oeis_a363381

-- Encode the long and short coordinates of each board copy.
def ax (a : Bool) (c : Cell) : ℤ := if a then c.2 else c.1
def signed (b : Bool) (z : ℤ) : ℤ := if b then -z else z
def sign (b : Bool) : ℤ := if b then -1 else 1
theorem signed_mul (b : Bool) (z : ℤ) : signed b z = sign b * z := by
  cases b <;> simp [signed, sign]

def WSum (n : ℕ) (w : Cell → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w (i, j)

structure Layout (n : ℕ) (P : Finset Cell) (a : Bool) where
  dest : Fin n → Bool
  rev : Fin n → Bool
  neg : Fin n → Bool
  shift : Fin n → ℤ
  img : Fin n → Cell → Cell
  long_at (j : Fin n) (c : Cell) : ax (dest j) (img j c) =
    if rev j then (n : ℤ) - 1 - ax a c else ax a c
  short_at (j : Fin n) (c : Cell) : ax (!(dest j)) (img j c) =
    signed (neg j) (ax (!a) c) + shift j
  total (w : Cell → ℤ) : (∑ j, ∑ c ∈ P, w (img j c)) = WSum n w

def SpansAxis (n : ℕ) (P : Finset Cell) (a : Bool) : Prop :=
  (∃ c ∈ P, ax a c = 0) ∧ (∃ d ∈ P, ax a d = (n : ℤ) - 1)

theorem board_ax_bound {n : ℕ} {c : Cell} (hc : c ∈ board n) (a : Bool) :
    0 ≤ ax a c ∧ ax a c < (n : ℤ) := by
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have := Finset.mem_range.mp hi
  have := Finset.mem_range.mp hj
  cases a <;> dsimp [ax] <;> omega

private def axisNeg (m : Motion) (a : Bool) := if a then m.negy else m.negx

private theorem image_axis (m : Motion) (v c : Cell) (a : Bool) :
    ax (a.xor m.swap) (m.move c + v) =
    signed (axisNeg m (a.xor m.swap)) (ax a c) + ax (a.xor m.swap) v := by
  rcases m with ⟨s, x, y⟩
  cases a <;> cases s <;> rfl

private theorem image_inj (m : Motion) (v : Cell) :
    Function.Injective (fun c => m.move c + v) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h' := add_right_cancel h
  rcases m with ⟨s,x,y⟩
  cases s <;> cases x <;> cases y <;> simp_all [Motion.move]

theorem makeLayout {n : ℕ} {P : Finset Cell} (a : Bool) (span : SpansAxis n P a)
    (pat : IsPattern n P) : Nonempty (Layout n P a) := by
  obtain ⟨_, _, m, v, inside, disjoint, cover⟩ := pat
  let dst (j : Fin n) := a.xor (m j).swap
  let rev (j : Fin n) := axisNeg (m j) (dst j)
  let neg (j : Fin n) := axisNeg (m j) (!(dst j))
  let t (j : Fin n) := ax (!(dst j)) (v j)
  let f (j : Fin n) (c : Cell) := (m j).move c + v j
  have lin (j : Fin n) (c : Cell) :
      ax (dst j) (f j c) = signed (rev j) (ax a c) + ax (dst j) (v j) :=
    image_axis _ _ _ _
  have offset (j : Fin n) :
      ax (dst j) (v j) = if rev j then (n : ℤ)-1 else 0 := by
    obtain ⟨⟨c,hc,h0⟩, ⟨d,hd,hn⟩⟩ := span
    have bound (u : Cell) (hu : u ∈ P) := board_ax_bound
      (inside j (Finset.mem_image_of_mem (fun c => (m j).move c + v j) hu)) (dst j)
    have h1 := bound c hc
    have h2 := bound d hd
    change 0 ≤ ax (dst j) (f j c) ∧ _ at h1
    change 0 ≤ ax (dst j) (f j d) ∧ _ at h2
    rw [lin, h0] at h1
    rw [lin, hn] at h2
    cases h : rev j <;> simp [signed, h] at * <;> omega
  refine ⟨⟨dst,rev,neg,t,f,?_,?_,?_⟩⟩
  · intro j c
    rw [lin, offset]
    cases rev j <;> simp [signed]
    omega
  · intro j c
    have h : (!a).xor (m j).swap = !(dst j) := by
      change (!a).xor (m j).swap = !(a.xor (m j).swap)
      cases a <;> cases (m j).swap <;> rfl
    simpa only [h] using image_axis (m j) (v j) c (!a)
  · intro weight
    have sumBoard : (∑ c ∈ board n, weight c) = WSum n weight := by
      unfold board WSum
      rw [Finset.sum_image]
      · exact Finset.sum_product _ _ (fun x : ℕ × ℕ => weight (x.1, x.2))
      rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      exact Prod.ext (Int.ofNat_inj.mp h1) (Int.ofNat_inj.mp h2)
    rw [← sumBoard, ← Finset.sum_product']
    apply Finset.sum_bij (fun p _ => f p.1 p.2)
    · intro p hp
      exact inside p.1 (Finset.mem_image_of_mem _ (Finset.mem_product.mp hp).2)
    · rintro ⟨j,c⟩ hp ⟨k,d⟩ hq heq
      have hc := (Finset.mem_product.mp hp).2
      have hd := (Finset.mem_product.mp hq).2
      by_cases hjk : j = k
      · subst k
        exact Prod.ext rfl (image_inj (m j) (v j) heq)
      · have hj : f j c ∈ copy P (m j) (v j) := Finset.mem_image_of_mem _ hc
        have hk : f k d ∈ copy P (m k) (v k) := Finset.mem_image_of_mem _ hd
        have hcommon := Finset.mem_inter.mpr ⟨heq ▸ hj, hk⟩
        rw [disjoint j k hjk] at hcommon
        exact False.elim (Finset.notMem_empty _ hcommon)
    · intro x hx
      obtain ⟨j,hj⟩ := cover x hx
      obtain ⟨c,hc,heq⟩ := Finset.mem_image.mp hj
      exact ⟨(j,c), Finset.mem_product.mpr ⟨Finset.mem_univ j,hc⟩,heq⟩
    · intros
      rfl

-- Evaluate alternating row, column, and checkerboard weights.
def eps (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

theorem eps_cases (z : ℤ) : eps z = 1 ∨ eps z = -1 := by
  unfold eps
  split <;> simp

theorem eps_add (x y : ℤ) : eps (x+y) = eps x * eps y := by
  unfold eps
  split <;> split <;> split <;> omega

theorem eps_signed (b : Bool) (x : ℤ) : eps (signed b x) = eps x := by
  cases b <;> simp [signed, eps]

theorem eps_reflected (n k : ℕ) (hn : n = 2*k+1) (x : ℤ) :
    eps ((n : ℤ)-1-x) = eps x := by
  unfold eps
  split <;> split <;> omega

theorem eps_interval (k : ℕ) :
    (∑ i ∈ Finset.range (2*k+1), eps (i : ℤ)) = 1 := by
  induction k with
  | zero => simp [eps]
  | succ k ih =>
    rw [show 2*(k+1)+1 = ((2*k+1)+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [eps]
    split <;> split <;> omega

theorem sign_sum {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    -(s.card : ℤ) ≤ ∑ x ∈ s, f x ∧ (∑ x ∈ s, f x) ≤ (s.card : ℤ) ∧
    (∑ x ∈ s, f x) % 2 = (s.card : ℤ) % 2 ∧
    ((∑ x ∈ s, f x) = (s.card : ℤ) → ∀ x ∈ s, f x = 1) ∧
    ((∑ x ∈ s, f x) = -(s.card : ℤ) → ∀ x ∈ s, f x = -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ⟨hlo,hhi,hpar,hpos,hneg⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have ca := hf a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    push_cast
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro ht x hx
      obtain rfl | hx := Finset.mem_insert.mp hx
      · omega
      · exact hpos (by omega) x hx
    · intro ht x hx
      obtain rfl | hx := Finset.mem_insert.mp hx
      · omega
      · exact hneg (by omega) x hx

theorem sign_scale {N X Y : ℤ} (hn : 0 < N) (hlo : -N ≤ Y) (hhi : Y ≤ N)
    (hne : Y ≠ 0) (h : N*X = Y) : X = 1 ∨ X = -1 := by
  have h1 : X < 2 := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ X-2 by omega)]
  have h2 : -2 < X := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ -2-X by omega)]
  by_cases hx : X = 0
  · simp [hx] at h
    omega
  · omega

theorem stripeBoard (n k : ℕ) (hn : n = 2*k+1) (a : Bool) :
    WSum n (fun c => eps (ax a c)) = (n : ℤ) := by
  have h := hn ▸ eps_interval k
  cases a
  · simp [WSum, ax, ← Finset.mul_sum, h]
  · simp [WSum, ax, h]

theorem twoStripeBoard (n k : ℕ) (hn : n = 2*k+1) :
    WSum n (fun c => eps c.1 + eps c.2) = 2*(n : ℤ) := by
  have h₁ := stripeBoard n k hn false
  have h₂ := stripeBoard n k hn true
  simp only [WSum, ax, Bool.false_eq_true, if_false, if_true] at h₁ h₂
  unfold WSum
  simp only [Finset.sum_add_distrib]
  omega

theorem checkerBoard (n k : ℕ) (hn : n = 2*k+1) :
    WSum n (fun c => eps c.1 * eps c.2) = 1 := by
  have h : (∑ i ∈ Finset.range n, eps (i : ℤ)) = 1 := hn ▸ eps_interval k
  simp [WSum, ← Finset.mul_sum, h]

-- The parity counts force every copy to span along the same board axis.
private theorem extreme {N F G D : ℤ} (hN : 0 < N) (glo : -N ≤ G) (ghi : G ≤ N)
    (gne : G ≠ 0) (hD : D = 1 ∨ D = -1) (he : N*F + G*D = 2*N) :
    (F = 1 ∨ F = 3) ∧ (G = N ∨ G = -N) := by
  rcases hD with rfl | rfl <;> simp at he
  · have hx := sign_scale (X := 2-F) hN glo ghi gne (by nlinarith only [he])
    rcases hx with h | h
    · have hf : F = 1 := by omega
      rw [hf] at he
      exact ⟨Or.inl hf, Or.inl (by nlinarith only [he])⟩
    · have hf : F = 3 := by omega
      rw [hf] at he
      exact ⟨Or.inr hf, Or.inr (by nlinarith only [he])⟩
  · have hx := sign_scale (X := 2-F) (Y := -G) hN (by omega) (by omega) (by omega)
      (by nlinarith only [he])
    rcases hx with h | h
    · have hf : F = 1 := by omega
      rw [hf] at he
      exact ⟨Or.inl hf, Or.inr (by nlinarith only [he])⟩
    · have hf : F = 3 := by omega
      rw [hf] at he
      exact ⟨Or.inr hf, Or.inl (by nlinarith only [he])⟩

theorem aligned {n k : ℕ} {P : Finset Cell} {a : Bool} (hn : n = 2*k+1)
    (card : P.card = n) (t : Layout n P a) : ∃ b, ∀ j, t.dest j = b := by
  classical
  let L (c : Cell) := eps (ax a c)
  let S (c : Cell) := eps (ax (!a) c)
  let T (j : Fin n) := eps (t.shift j)
  let F := ∑ c ∈ P, L c
  let G := ∑ c ∈ P, S c
  let C := ∑ c ∈ P, L c * S c
  let D := ∑ j, T j
  have hN : 0 < (n : ℤ) := by omega
  have longSig (j) (c) : eps (ax (t.dest j) (t.img j c)) = L c := by
    rw [t.long_at]
    cases t.rev j <;> simp [L,eps_reflected n k hn]
  have shortSig (j) (c) : eps (ax (!(t.dest j)) (t.img j c)) = S c * T j := by
    rw [t.short_at, eps_add, eps_signed]
  have swplus (b : Bool) (c : Cell) : eps c.1 + eps c.2 = eps (ax b c) + eps (ax (!b) c) := by
    cases b <;> simp [ax, add_comm]
  have swmul (b : Bool) (c : Cell) : eps c.1 * eps c.2 = eps (ax b c) * eps (ax (!b) c) := by
    cases b <;> simp [ax, mul_comm]
  have plus (j) (c) : eps (t.img j c).1 + eps (t.img j c).2 = L c + S c * T j := by
    rw [swplus (t.dest j), longSig, shortSig]
  have mul (j) (c) : eps (t.img j c).1 * eps (t.img j c).2 = (L c * S c) * T j := by
    rw [swmul (t.dest j), longSig, shortSig, mul_assoc]
  have stripe := (t.total (fun c => eps c.1 + eps c.2)).trans (twoStripeBoard n k hn)
  have checker := (t.total (fun c => eps c.1 * eps c.2)).trans (checkerBoard n k hn)
  simp_rw [plus] at stripe
  simp_rw [mul] at checker
  have he : (n : ℤ)*F + G*D = 2*n := by
    simpa [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, F,G,D] using stripe
  have hm : C*D = 1 := by
    simpa [← Finset.sum_mul, ← Finset.mul_sum, C,D] using checker
  have hD : D = 1 ∨ D = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm C D ▸ hm)
  have hC : C = 1 ∨ C = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hm
  obtain ⟨glo,ghi,gpar,gpos,gneg⟩ := sign_sum P S (fun c _ => eps_cases _)
  rw [card] at glo ghi gpar gpos gneg
  change -(n : ℤ) ≤ G at glo
  change G ≤ (n : ℤ) at ghi
  change G % 2 = (n : ℤ)%2 at gpar
  have gne : G ≠ 0 := by omega
  obtain ⟨fval,gExtreme⟩ := extreme hN glo ghi gne hD he
  obtain ⟨s,hs,hall,hG⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (∀ c ∈ P, S c = s) ∧ G = n*s := by
    obtain hp | hm := gExtreme
    · exact ⟨1, Or.inl rfl, gpos hp, by simpa using hp⟩
    · exact ⟨-1, Or.inr rfl, gneg hm, by simpa using hm⟩
  have hCF : C = F*s := by
    dsimp [C,F]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun c hc => by rw [hall c hc])
  have hF : F = 1 := by
    rcases hs with hs | hs <;> rw [hs] at hCF <;> simp at hCF <;> omega
  let Hset := Finset.univ.filter (fun j => t.dest j = false)
  let H := Hset.card
  let V := ∑ j, if t.dest j then s*T j else 0
  have ind : (∑ j, if t.dest j then (0:ℤ) else 1) = (H:ℤ) := by
    simp [H,Hset, Finset.sum_ite]
  have row (j) : (∑ c ∈ P, eps (t.img j c).1) =
      (if t.dest j then 0 else 1) + (n : ℤ)*(if t.dest j then s*T j else 0) := by
    cases hd : t.dest j
    · have h (c : Cell) : eps (t.img j c).1 = L c := by simpa [hd,ax] using longSig j c
      simpa [h, F] using hF
    · have h (c : Cell) : eps (t.img j c).1 = S c * T j := by simpa [hd,ax] using shortSig j c
      simp [h, ← Finset.sum_mul, ← mul_assoc]
      exact Or.inl hG
  have one := (t.total (fun c => eps (ax false c))).trans (stripeBoard n k hn false)
  change (∑ j, ∑ c ∈ P, eps (t.img j c).1) = (n : ℤ) at one
  simp_rw [row] at one
  rw [Finset.sum_add_distrib, ind, ← Finset.mul_sum] at one
  change (H : ℤ) + n*V = n at one
  have hle : H ≤ n := by
    simpa [H,Hset] using Finset.card_le_card (Finset.filter_subset (fun j => t.dest j = false) Finset.univ)
  by_cases h0 : H = 0
  · refine ⟨true, fun j => ?_⟩
    cases hh : t.dest j
    · have hmem : j ∈ Hset := by simp [Hset,hh]
      have := Finset.card_pos.mpr ⟨j,hmem⟩
      change 0 < H at this
      omega
    · rfl
  · have hx := sign_scale (N := (n:ℤ)) (X := 1-V) (Y := (H:ℤ)) hN
      (by omega) (by omega) (by omega) (by nlinarith only [one])
    have heq : H = n := by
      rcases hx with hh | hh <;> have hv : V = 0 ∨ V = 2 := by omega
      all_goals rcases hv with h | h <;> rw [h] at one <;> omega
    have hu : Hset = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by change _ ≤ H; simpa using heq.ge)
    refine ⟨false, fun j => ?_⟩
    have hmem : j ∈ Hset := hu ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2

-- Counts in reflected columns force exactly one cell per prototype column.
theorem board_sep (n : ℕ) (b : Bool) (u v : ℤ → ℤ) :
    WSum n (fun c => u (ax b c) * v (ax (!b) c)) =
    (∑ i ∈ Finset.range n, u i) * (∑ i ∈ Finset.range n, v i) := by
  cases b <;> simp [WSum,ax, ← Finset.mul_sum, ← Finset.sum_mul, mul_comm]

theorem board_slice (n : ℕ) (b : Bool) (x : ℤ) (hx : 0 ≤ x ∧ x < (n : ℤ)) (w : ℤ → ℤ) :
    WSum n (fun c => if ax b c = x then w (ax (!b) c) else 0) =
      ∑ i ∈ Finset.range n, w i := by
  have hi : x.toNat ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.1
  have single : (∑ i ∈ Finset.range n, if (i : ℤ) = x then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem x.toNat hi]
    · simp [cast]
    · intro j _ hj
      have ne : (j : ℤ) ≠ x := by omega
      simp [ne]
  have sep := board_sep n b (fun z => if z = x then (1:ℤ) else 0) w
  simpa [ite_mul, single] using sep

def fiber (P : Finset Cell) (a : Bool) (x : ℤ) := P.filter (fun c => ax a c = x)

theorem booleanSignNonzero {n k : ℕ} (hn : n = 2*k+1) (rev : Fin n → Bool) :
    (∑ j, sign (rev j)) ≠ 0 := by
  have h (j : Fin n) : sign (rev j) = 1 ∨ sign (rev j) = -1 := by
    cases rev j <;> simp [sign]
  have hp := (sign_sum Finset.univ (fun j => sign (rev j)) (fun j _ => h j)).2.2.1
  simp only [Finset.card_univ, Fintype.card_fin] at hp
  omega

private theorem oddMix {n k : ℕ} (hn : n = 2*k+1) (rev : Fin n → Bool) (A B : ℤ)
    (h₁ : (∑ j, if rev j then B else A) = n)
    (h₂ : (∑ j, if rev j then A else B) = n) : A = 1 := by
  have point (j : Fin n) : (if rev j then B else A) - (if rev j then A else B) =
      sign (rev j) * (A-B) := by cases rev j <;> simp [sign]
  have diff : (∑ j, sign (rev j)) * (A-B) = 0 := by
    rw [Finset.sum_mul]
    simp_rw [← point]
    rw [Finset.sum_sub_distrib,h₁,h₂,sub_self]
  have eq := (mul_eq_zero.mp diff).resolve_left (booleanSignNonzero hn rev)
  have hab : A = B := by omega
  simp [← hab] at h₁
  exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) (show (n:ℤ)*A = n*1 by simpa using h₁)

theorem fiberCard {n k : ℕ} {P : Finset Cell} {a b : Bool} (hn : n = 2*k+1)
    (t : Layout n P a) (same : ∀ j, t.dest j = b)
    (x : ℤ) (hx : 0 ≤ x ∧ x < (n:ℤ)) : (fiber P a x).card = 1 := by
  let A (z : ℤ) : ℤ := (fiber P a z).card
  have count (z : ℤ) (hz : 0 ≤ z ∧ z < (n:ℤ)) :
      (∑ j, if t.rev j then A ((n:ℤ)-1-z) else A z) = (n:ℤ) := by
    have row (j) :
        (∑ c ∈ P, if ax b (t.img j c) = z then (1:ℤ) else 0) =
        if t.rev j then A ((n:ℤ)-1-z) else A z := by
      rw [← same j]
      simp_rw [t.long_at]
      cases h : t.rev j
      · simp [A, fiber]
      · have eq (c : Cell) : (n:ℤ)-1-ax a c = z ↔ ax a c = (n:ℤ)-1-z := by omega
        simp [A, fiber, eq]
    have sumRule := t.total (fun c => if ax b c = z then (1:ℤ) else 0)
    simp_rw [row] at sumRule
    exact sumRule.trans (by simpa using board_slice n b z hz (fun _ => (1:ℤ)))
  have h₂ := count ((n:ℤ)-1-x) (by omega)
  rw [show (n:ℤ)-1-((n:ℤ)-1-x) = x by omega] at h₂
  have h := oddMix hn t.rev (A x) (A ((n:ℤ)-1-x)) (count x hx) h₂
  change ((fiber P a x).card : ℤ) = 1 at h
  omega

noncomputable def pick (P : Finset Cell) (a : Bool) (x : ℤ) : Cell :=
  if h : (fiber P a x).Nonempty then h.choose else (0,0)

theorem fiber_pick {P : Finset Cell} {a : Bool} {x : ℤ} (hc : (fiber P a x).card = 1) :
    fiber P a x = {pick P a x} := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have h : (fiber P a x).Nonempty := hz ▸ Finset.singleton_nonempty z
  have hp : pick P a x = z := by
    unfold pick
    rw [dif_pos h]
    exact Finset.mem_singleton.mp (hz.le h.choose_spec)
  rw [hp,hz]

-- First and second row moments force all prototype heights to agree.
noncomputable def heightAt (P : Finset Cell) (a : Bool) (x : ℤ) := ax (!a) (pick P a x)

theorem columnMoment {n k : ℕ} {P : Finset Cell} {a b : Bool} (hn : n = 2*k+1)
    (t : Layout n P a) (same : ∀ j, t.dest j = b) (x : ℤ) (hx : 0 ≤ x ∧ x < (n : ℤ))
    (w : ℤ → ℤ) :
    (∑ j, w (signed (t.neg j) (heightAt P a (if t.rev j then (n:ℤ)-1-x else x)) + t.shift j)) =
      ∑ i ∈ Finset.range n, w i := by
  let weight (c : Cell) := if ax b c = x then w (ax (!b) c) else 0
  have inner (j : Fin n) : (∑ c ∈ P, weight (t.img j c)) =
      w (signed (t.neg j) (heightAt P a (if t.rev j then (n:ℤ)-1-x else x)) + t.shift j) := by
    let r := if t.rev j then (n:ℤ)-1-x else x
    have hr : 0 ≤ r ∧ r < (n:ℤ) := by dsimp [r]; split <;> omega
    have point (c) : weight (t.img j c) =
        if ax a c = r then w (signed (t.neg j) (ax (!a) c) + t.shift j) else 0 := by
      unfold weight
      rw [← same j,t.long_at,t.short_at]
      have h : (if t.rev j then (n:ℤ)-1-ax a c else ax a c) = x ↔ ax a c = r := by
        dsimp [r]
        cases t.rev j <;> simp
        omega
      simp only [h]
    simp_rw [point]
    rw [← Finset.sum_filter]
    change (∑ c ∈ fiber P a r, _) = _
    rw [fiber_pick (fiberCard hn t same r hr),Finset.sum_singleton]
    rfl
  have eq := (t.total weight).trans (board_slice n b x hx w)
  simpa only [inner] using eq

private theorem pairedRows {n k : ℕ} (hn : n = 2*k+1) (rev neg : Fin n → Bool)
    (sh : Fin n → ℤ) (A B O : ℤ)
    (e₁ : ∀ w : ℤ → ℤ, (∑ j, w (signed (neg j) (if rev j then B else A) + sh j)) =
      ∑ j, w (signed (neg j) O + sh j))
    (e₂ : ∀ w : ℤ → ℤ, (∑ j, w (signed (neg j) (if rev j then A else B) + sh j)) =
      ∑ j, w (signed (neg j) O + sh j)) : A = O := by
  let X (j : Fin n) := signed (neg j) (if rev j then B else A) + sh j
  let Y (j : Fin n) := signed (neg j) (if rev j then A else B) + sh j
  let Z (j : Fin n) := signed (neg j) O + sh j
  have moment (w : ℤ → ℤ) :
      (∑ j, (w (X j) + w (Y j) - 2*w (Z j))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change ((∑ j, w (X j)) + (∑ j, w (Y j))) - 2*(∑ j, w (Z j)) = 0
    have eX : (∑ j, w (X j)) = ∑ j, w (Z j) := e₁ w
    have eY : (∑ j, w (Y j)) = ∑ j, w (Z j) := e₂ w
    rw [eX,eY]
    ring
  have first (j) : X j + Y j - 2*Z j = sign (neg j)*(A+B-2*O) := by
    cases h : rev j <;> simp [X,Y,Z,h,signed_mul] <;> ring
  have eq : (∑ j, sign (neg j))*(A+B-2*O) = 0 := by
    have h := moment id
    change (∑ j, (X j + Y j - 2*Z j)) = 0 at h
    simp_rw [first] at h
    rwa [← Finset.sum_mul] at h
  have esum := (mul_eq_zero.mp eq).resolve_left (booleanSignNonzero hn neg)
  have hB : B = 2*O-A := by omega
  have second (j) : (X j)^2 + (Y j)^2 - 2*(Z j)^2 = 2*(A-O)^2 := by
    cases h : rev j <;> cases s : neg j <;> simp [X,Y,Z,h,s,signed,hB] <;> ring
  have e := moment (fun u => u^2)
  change (∑ j, ((X j)^2 + (Y j)^2 - 2*(Z j)^2)) = 0 at e
  simp_rw [second] at e
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  have ep := (mul_eq_zero.mp e).resolve_left (by omega)
  have sq : (A-O)^2 = 0 := by omega
  have : A-O = 0 := by simpa using sq
  omega

theorem heightConstant {n k : ℕ} {P : Finset Cell} {a b : Bool} (hn : n = 2*k+1)
    (t : Layout n P a) (same : ∀ j, t.dest j = b) (x : ℤ) (hx : 0 ≤ x ∧ x < (n:ℤ)) :
    heightAt P a x = heightAt P a k := by
  let r := (n:ℤ)-1-x
  have hr : 0 ≤ r ∧ r < (n:ℤ) := by dsimp [r]; omega
  have mid : 0 ≤ (k:ℤ) ∧ (k:ℤ) < (n:ℤ) := by omega
  have reflMid : (n:ℤ)-1-k = k := by omega
  have reflR : (n:ℤ)-1-r = x := by dsimp [r]; omega
  have center (w : ℤ → ℤ) := columnMoment hn t same k mid w
  simp only [reflMid,ite_self] at center
  apply pairedRows hn t.rev t.neg t.shift _ (heightAt P a r)
  · intro w
    have h := (columnMoment hn t same x hx w).trans (center w).symm
    simpa only [apply_ite] using h
  · intro w
    have h := (columnMoment hn t same r hr w).trans (center w).symm
    simpa only [reflR,apply_ite] using h

def horizontalBar (n : ℕ) : Finset Cell :=
  (Finset.range n).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))

private theorem bar_of_level {n : ℕ} {P : Finset Cell} (pat : IsPattern n P) (a : Bool)
    (row : ℤ) (level : ∀ c ∈ P, ax (!a) c = row) : Congruent (horizontalBar n) P := by
  let m : Motion := ⟨a,false,false⟩
  let v : Cell := if a then (row,0) else (0,row)
  refine ⟨m,v,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro c hc
    let x := ax a c
    have hx : 0 ≤ x ∧ x < (n:ℤ) := board_ax_bound (pat.2.1 hc) a
    have hb : (x,0) ∈ horizontalBar n := Finset.mem_image.mpr
      ⟨x.toNat, Finset.mem_range.mpr (by omega), Prod.ext (Int.toNat_of_nonneg hx.1) rfl⟩
    refine Finset.mem_image.mpr ⟨(x,0),hb,?_⟩
    have hshort := level c hc
    rcases c with ⟨r,s⟩
    cases a <;> simpa [m,v,x,ax,Motion.move,Prod.mk_add_mk] using hshort.symm
  · calc
      (copy (horizontalBar n) m v).card ≤ (horizontalBar n).card := Finset.card_image_le
      _ ≤ n := by simpa [horizontalBar] using
        (Finset.card_image_le (s := Finset.range n) (f := fun i : ℕ => ((i : ℤ), (0 : ℤ))))
      _ = P.card := pat.1.symm

end OMA.YoungOddSpan

open OMA.YoungOddSpan OMA.S_oeis_a363381

theorem OMA.solution : OMA.R_oeis_a363381_R1_H2_R1.H1 := by
  intro n ⟨k,hodd⟩ P pat span
  have hn : n = 2*k+1 := by omega
  obtain ⟨a,ha⟩ : ∃ a, SpansAxis n P a := by
    rcases span with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨t⟩ := makeLayout a ha pat
  obtain ⟨b,same⟩ := aligned hn pat.1 t
  apply bar_of_level pat a (heightAt P a k)
  intro c hc
  let x := ax a c
  have hx : 0 ≤ x ∧ x < (n:ℤ) := board_ax_bound (pat.2.1 hc) a
  have hf := fiber_pick (fiberCard hn t same x hx)
  have hm : c ∈ fiber P a x := Finset.mem_filter.mpr ⟨hc,rfl⟩
  have hp : c = pick P a x := Finset.mem_singleton.mp (hf.le hm)
  calc
    ax (!a) c = heightAt P a x := congrArg (ax (!a)) hp
    _ = heightAt P a k := heightConstant hn t same x hx
