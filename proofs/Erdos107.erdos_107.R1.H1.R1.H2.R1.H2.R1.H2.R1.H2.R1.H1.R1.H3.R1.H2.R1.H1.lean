import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new,
-- and KEY, the offset of the clause store's keys, is 2048 (above this certificate's
-- clause count) instead of 262144, so each store lookup walks fewer trie levels.

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,false),(1931,false)],[(567,true)],[(2476,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 2048

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x430b9659874a042e42e840bd0b20bf07b2880b10032a596010a1b874309042bc29d0ca010af0b00b20096522042c032a54a0109875280402ea5541875b43b06e1d44241ba52109041c00372a401402c803b2a141071ec87309043721da01202bb29f6d2c10fedc9804329d4a01edafb8b069d76d2c10eda7680400fdca98043729da01dcfeb8a0729fad2c13400670eca768043b294a01481861d76d2c1ca5db4b05468a97dcb4a065fb2d281a75cb4b0400000fc100fecb504369d460127fad0c241da7eb4b040fecb40907f2d0c241daecb8a07b7f2e2810feda980400fedb880403b6e10197edb4a043b61da0134036d0cc1875dc4b04dfed430904b00edc4507721d52410edca98040372a1410003726141065dc8730907b6d0c241fdb4309043b21da017fb3f6e2810feca9804095a874a065aa1d28100ca95204372a56010eca958042590ca01556b764309040190c0c10edc95807b6dcc241ba9630907276dda810c9631804009743280595d0ca81ba9740905485d02c109652180431948601ba9654904032a58810dca968043b2a5a010fca9680772bae2c1caedb8a043b725a01c97db4b07fb6d0241cafed8a043fb71a01ed87309071b61d681 0x1007430305885cc2c1651730b05949cc2c1643730b04261d02011670ba0986218044f402e1d141dba974907aea5d241ba86209041fc02d0c14154372a1a010eca868042a40372e901ba875490402a1d141dcb4309042c6ea10c24113d0984328044f65972d2c1232636d2c1965db4b0458c3f725a010e7dcfebaa043fb65a010e8d98eb4b0400fd0fe0f32fb3f6ea810f40fec96807263b52c1009db8754907b6e1ce41b87d43b076e10c24100db845041f83fb6ea010eb5d1061ca8ed4b044a84bc4b0039330a0fa12d07c12b1290d96528043a594a01601f40365d90100e9764041deea1d4e41cb8753907ae1d4e410770690a807a0a3ec87539041ec02c49cceb843090400e10e200dca83046003903976d0c4241123e9fdb8a043983fc3fa5da010b20fb06b0f93c0a97db4b072a36d2c10710a8432806e10c4241dc8430907ee10c241103ec1ba597212c106f0f1071521730b041bc1b400f9c96db4b04325d4a010c965180549d0c6810ed0ec0eda968071976d2c10670f602a5ed0ec1a9b432a04865cc2810ca9218040ba87309072e1cc241db8730907ae1cc241fb8730906ea5cc241873b40b0432a1da010da876804325cc6010d97318043a5cc601) (cond (Nat.blt j 3) 0x1077508a4365486017c18018437299601286fc6d5432e1948241fcb730906dcf0c2c11bbfedc309047803b619601874dc3b0619370ec11ee0986428041c81c001b4ecb730904372dda01edcb309069932cec109e706a45f87985d05c85cc00da6428065769928106806a00607e1c82436994a010dcb868076bae1a811a11ab006d46d86e46f087652109041e426194a01ba6543906e1950e410ca6528072b6e1a81007aedd948241ba65209054990c281ba964390440edb768047bbf6dcc2411b11b0006eea76dda81cadb76a043f299601cafeb8a07fadcc241245dc4ec3fb71601daeb76a046d8325906010c9642806e99042412f176992810c54218040135743b6996010eda958069936cec1ba952090432990a010c9521805d908424195ca64a0425508601006bc3e1965cca81654973b04b1af1b0b874109052619430a046c06c4025d04011a90ca9418042fc6d0494d0bea94db3b04064c1a51a60e65218046983bd9725d2810bb65edb4a0432a586011a41a5eb8743905865cc281619740a046961d2cc2c11a61aac97db3b07fb6cc241008550c2810aab875439043a805c2daea1d0e410e82838429c5d807654309042550ca010a54328042c001d0c041 (cond (Nat.blt j 4) 0x6a1f6cec1c87db3b04e95c874a04f0003b72941edca7390403b72d4122cedcb43907b6a1ce41297127098741804261d0a011e5ba7410905085cc2c10096512046b03ab276a1a8195ca74a0437254601004908ecc2701340965208044d44dc4e44d84f3b726124113c13922213a00a0fd0fc0fe0ff006210504018c8041006520104019480c11aa006521604980261942010fb1a323dba865490421d0ca012641b71241201211221381ae1251261281291271ba12b12a17912c26812d13412f12e2711301f61311321f91330185d0c281ba974390402dd0c410ee1aa1ab00a876405800db43504036e0c413889094868868c6906957dca83090440710c3a1952a0ec1072073074007148002c996a0ca811a90cba658041a80208ec8e8923c23f2602620e02672662691800ed0e01c8e825d486012381ee1d48241239db87439042d88ec8f02e48f82e82f098c988997b61d0e410040e80bb0a65218048cd96a1d2812340b323623900021cc0c1170171172185d482371a71b222123407e1c8c9b2302419c1a01a4a4c7a08ec6fbfb60c2410edb86805324b34c3d095a864a041f828000a816c16d16e16f17000b7303041fc5e002ea594167727ae2c12301a01ab1fa 0x4698cac991c619420a04cb4381ced0c2811780e3edb4209043aa1d6d0ac100bf85d83989b8717826f007641104207c69c2f71a613f27c0782f9105944e8018181e0770ca6418054590c28116a64a832a044d859c5889e8700ba8bb9400db73504b149e059459c213913816916616b2e816d02dd950e41b76510904694284b955009c8bbf2761da81b76410904c88261906010fed868061936cec1003258ca0113500c964406a5b6cec113e0c94218044d652a0ca810eda94807176a528126712c00191d96ccac10c5b4af898c4a8498b8049c4b4bcc4e0bd44c31761d28100480bb4484ac4ac001771fd65107f0a038823106e0bb0ca95180466f2b61da81081a4ac01ac4d400ac874db3b043d5c865b32b0400a3647680228659832a05965d0a8100a9831061d2ccac1ca8db3b05400198319482012b82211341362b90a11381392bf13a13b481f61d6ccac1005845945905a45c10edd02811622af2222b02a600b8747045ac68801f7dba873907aea1ce411ee00a873306a1ed0ec11600986518041905a45a8032a188100ca864045a432994601243b721a01084cc5a4a9418d716a16b16d16c1742b116e00e1f2407d0a9d11bc0fa07ea65b32b076cc84241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4023623022622c2eb3ac3a53a93a70001d84041ba97109044cc014841410975208043c01d952332b90ed0f513b084bce88bace90884e9c03c8832e1d0e413a53203a2545d451630f900ca833041b3ecc84241dc8fb3b041a4bd4000a6512041b850cc9ccc46f469c03adcd410ba060006905f02e4032dcd41065001f82bdc22406432d0eda51804032d0d41321a5dcb4a0400f70f82bc0fa0fb1e40afa95b74b04cf9d06cc2c1cb7410906a1f2cec1173705c829c013d2ab2ac2ae2af1622b33732ee0dca92804cf0dbc0372a4812a516136c36a367283c44e4ce41c8ce0590cf4365506011bc16c1bab742109071d0842412ff1692f51740dcb74806196dd2c116100cb73304befb71cc24116286dc74a04000b874304ab900a12fd2cbe3b6a0c24195a832a0448d0138152161182990ca0106100eb435051da6eb4b0400640743facc84241dae876a061d3acec100b93b73ee2c12ec2affcb7439061d32cec1138cb32109041b000ad0ac06ba95b32b044a8365482010cb9caf46d44d05a84b2dd370ec112c004c110a20da6518041b84e802ee22fdca873904bb819c3ec9ac9b09b49b8480bc43acbd0a0b90a65208041d0cac025950c100a654305972a5281 (cond (Nat.blt j 7) 0x12b133316727f16c17617a16e17c00dc864059729d2810dc65180400720a500ec8227a33513333c1e613216712f12e005d4ce45e04b021772613bc0e516416516716616800cb0cb86f0eec5949ec88888006cebc3b72e6012401cc418132932b32c32d32e1e00693303313ae3b13b41069c23351b90f21621262293e100980cdc98898c23361781e01f800fa83848f8fb4fb89c06c4fa4a00f8ccd801d0c081009754604029d504132200bf1123a0cca4a844d0a8c9baea1d02412a370cd0f85b3e22a52a42a62a72ae3eb2a800b944b82e09a06a8f88f842f0f8c2e8f90f98f9cfa833bd69b0c97518044b0fa84f05fc00087431045ebee1d0e411a8009741404f90733afedb43904bcaa576d2c10f80097510054650c281519740a04cb08c88ec5f803e33e2c65d84b07613acec11a007c3e3120009a4bf898cecc8e800832682fd2623b223900bc0bc4bc8bccbd0bd4bd8bdcbe06a4be4be8becee0ca0ed46a0eccec46f08f88fc980bf402e930eb0bfc9a49abeea5d2411cbd49b09bc9c3b729d241edcfbab0773b6ea8118bfae9d4424110af09b8dcceac9bc9ca5b29d68127027427227527333b003d88c145d0c2811713a8098751804ea7ae1d4a413aa3ad 0x133bedc974904000521030485504281079011ac9f88a88ac3c4ef0bbc2c89991d4f94fc10fd1c8995c2681edd8842410076211048590c2812fdb8721090498256a1ca8126226c4213f713426e42626626926700bfd21a21b009742180463ff3f513226c0f1424b74c43b0499499bfb710e4186dc42a049890870c2c100fe3b2dd0e412661e51ce26f2a51a300eb74507fadd0e41eb4210904f8a1b2d0a810dc8658040a6cb42a069b2cca81421b30b048f801260ff1251213b1123dc8eb3b04fba9b20ca810fe0da62180401f81ae0b71220b80b91213ad006e4df4884dfc7e108509592e40a01bb2a5096421804ffd0850883f2a56012efedca839050d86ca5aa0ca81feb873906e1fa0ec100eb87504bf432588601eb76549072bf6e281283298860114d764e32b06e9b8cac1dc9e76b04bb450003fa0d411f72bfa2c13fa0fdc958040dcae76b048f5d978cac1db7fe3b07f8c8424100ce8cf07c07c9084dc4df0fac7d0fa02c8aa09b4a9c48c9ac2cc2d08947f47f0fe8ec8ea02d42902dc7dbf71cc2413b00b81f800cdc3bc2b0684fa439c9ac2a44c82a82ac7f47f80074006210104019440410065103046ac6b093f12241a91b01b118533a16a16b)) (cond (Nat.blt j 9) 0x13ebfed8739043fb25601c9ea86a0727b61a81a87ed3b061974cac1ed321090400734f31392b3ba98439041c49ec9f11811881a50ec99899feea1ce414332673a627d3ab36733d098421805b2741671682752783e525ca96b32b069d2ccac1a84b32b0432a196010e6389ee576a1281230c9db86a043b9e3b6d9eb86a0438001b31701b006fa87eb3b041bf717ad2c12e185ca32a061b28ca810dc9658040372140196ca32a043fb616010d962180761facec195d874a0512b9d9ec86a0767a9da8195ca32a0721facec1ea7fb3b042f10d773faa281005c10f0ddaa1accac11a71a013da74cb3b0729facec1ca7fb3b0767b2a2811118bb7f2a28187dcb3a051bc04690fed9580769facec195da74a04020fb06905842d88d8372a460147d17b095410806a6d0868113b1e43402dd09c12f2dc84241721b30b04ab0ab403ed07500598cc0facfb1800ad5290019485014a423b4a53ee0f2edc654905295298ce80148404100dc96004cfc88d0b8da8a3e61f23bf1f432b22447c22e34261c8601a87b32b0459858c03ae0d41dcaeb3b0765fad2c12730d97218043725da0197ca32a04006947eedca849065ea0ca810692f63a147137732f217430a04cf4325c8601 (cond (Nat.blt j 10) 0x13ef00aac0361ccc10a214be888ccf4a95d976cec1068ed7fb3b055d727b5da812a442956907456d0a01400a92b45732a1fedb73904f42b322430009621204fac5a12d55995a15a85a56801ec507decafb8b05192e1ff4ec1ba9d32b04a001eda16e1fb4ec107d864d32b0450cb8648040c9eb86a04ec2e1b4cac1eb7fd3b07f4c84241012b0d84a914c94d404e63ad00fedc4054d538445370c9541804fd8eec032595012702f05604a82a353e014d84dc1ad5c8d0752a02c03ae0c4100ed837041b9d974cac1ba9d76b050e10d04ec653b0761605391683f42ebdb7e32b04fe0ea84c6192dcac1d86e32b0717619281004d0fbccb9280ccc9d8bf89b801e507cc9eb76a049d8e84e90eb002b62221bf2a307a149989ac047f2aa4782ac3eb2e23f03ac3a2067688a0ad48846f9d972cec12f72b5ca7db3b0403ee0d410edc76804036a6141113b12c0ddc2989bce0740fc96580727fb628103b67ee2c10ed96580475252bb2ae00a7425069d36cec100dc87106e9c842414ab0ad1a1f68ca81013bf2576d2c12a64f2152a32769da81edafb3b043f65b68ca81001db69fecec1c9eda8a07b3f6a2811800693d13be483de572a12812614f522b4cfc7f6e1ce413f4 0x14e65283af5b836c17d173172016cd3cd85ef16d5f046c5f1009654504ba57c57cd7d17dc900db83504cd97d45e425fa4d495584eb00154e88c0cb55a96a548d19c8650c281528a9d832a06a76cca81609b805e4537094b14b54c17cd7c8052022d4f0300362a97b32b04cc4cb4b191917b54983a12e0ec13f97851f92c92cc5172167173b87d32b0725fb52c1078ed4fd3b0404b54ad4a501198ed91913e489802d0c0c110dec88c5e4865d028153c1a74fb4f5a9db42a0405b81695e616a017a179d3cd7a8e9d7a56dd3d11d12c52b568c6d05a36d3f8ec113c1e0d87e32b0405b53743755261fc3a3dc8743904bec036ea1415a05233ad2f940d094c92b0b8872f75af3322f0014cd08052f62d5c8bd05ac6be9b6cca81a6d832a048e3b63ecec100cb4bacbe45ac646313b6dd0e411f64363ef1791aaa6db42a0403e95b6fdb7439055e55e003a22e843200bb0fe0ba8adcfe9684ff0ff4ff801a113f1601613e4008742504fbc01d90841005e82d8bc0c8c032d0987438040261d1014ef3614f109653280568cde81ac9e8b9959d29d5c9a0d5c55cd5e45090d45e85d82c8bb0bfc03734e560d8cacc042f3f42aa3f223a32a4e45d3fcaa0fb29b6dd2813bf)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x425944201143f41b2a0acc6c1765b31b06572a0a8166b6680003b6e9015f000da8710403729dc1172dc7421904c16a16ccac133d3a60eca858058ed9916a86b74b045f0eb05f85b54dc5bc5c45c05cc5c8400900db32307fb4c824116f1329fb4ec15333f296ca74a045a98e05ac9018c18d9488bd483d8dc036e1d41255a8a2005b96384ae3ee3332f3fdb320904ccafdb7a04c0fca86807a7f2a28162aba86439043fa59601ecfdb7a058ba5bb1d281011a96a4fc53dcec11b6996dd2c146a742b31b076dd086414e4372bb6de81c9edb7a04f803b254a0100fad8bea1ee92c14f2462065210804fa2e9d486415654edba843190402d0c4c1dcb4319053c0700db43107fb6cc641fed43190663b6d2814f752efdb43190434f43b64f54ec00e8c3c0f9534ec62f27d3b5527310a06e90c4241fb43109043690ca01edafb4b04000321030400c84141b83210906e4c84241ba3210906e1cc42410ca93280401d8c441654731b0469cf80261486011215b922cdcb8739041c0ad92b4753b3663694a04b65f24265f55f64723ad5f74b35f85fe1853723b40eda868052e92e12dd9409e42fc3bc3965f68ca810ed976804036d17417317e4d2d11dd2d51c12f405fd (cond (Nat.blt j 13) 0x118f6ea5375aa4250128aa6dd0a81097420804df199d0e8f9c010c80016b56af3e5313f50c80b8742190496e56e46e95a4095420804280ff81f93e81f32e1cc641fcb731905481aa9499ac13ca1cf6c6c14f3fedb109053ce1cec42c1642730b04062d2ce891ac184c0750624f00770640793bf58dfff2cc8241617edfcbaa05968032e1d410f886ed74a0564a20ae0fe8658042b9af3a3f2de8196e874a04000cba81058ad0d87c9695892ea1cc641437438636642731b04029d8d814e448cd99c003fb71416e566457e0dca85805b8bfb29ce414770a307622c4764344f06b20643208046c195cc42815706ba06496dcb4a0426144201566063369a85b31b051841beccb042c1fcb3109072dd08641fedc10907a7f2e281edfcb7a05d0b706c107896ed74a0406742e70a053c4374385fc007421106e9d086415fcba8721905294261c820100987240401cc8001098210804b427174ca6db3b04ae21b29d2810edc65805081094496c874a059e41a90c59f10965721ca81533392dcc4b9013a864be1a30c6432807fb69ce41c6da74a040153983b259601a96b74b041a01a41d5cc9edb8a04000c97640418d949cc6c10852108042548420100521020402550901 0x4032cc8c1a74dc3b07b70c82410149121670e753500cb315056854cdd96c42c14b500cb10306ccb706c10e4010a43ed89829048ddac4843fc021cc4c10a400c731304031cc541fed831905684e7315a70645730bf57500c7103055d5909c42c101689481766a66b614a6197712c1619ad9b074f64f7150850b17f95f41bc1f41c81c45e81c0b999771d281654dc3b05d070c2c156b004d82d8a163571183f51d45e57eaa1f70ec1739010aee1f712c119d95e6f413d00c4313044fffb70c641722723724b43dc1b061d770ec10b06b751300f9cd57157738400cb313042b3b70c42416f95626ff00c862b31b055943b618a0142c6f6011945c80372cd8100dcb8605ad9f56d4eb6ac0096524058d2a6d94a814f20962108058d165e73ea4138053bc47a427b87431905bd4150c42016ee4240a053c762b31b04073129b80bfcb43190456a6527430a044bed0f042c17c1f5ba61cf706c16ee018ba1d76cec16e66ec017b81ad6e6a1f2d2c167f129627431a072d0c424101507c0f4074fb7421905bdfb67edec13bc4a50ed952807fb2cc641133279daecb7a040654db3b054db2d950e410ed6528054bbb7f2da81fcb87390406fb4ba00974260425c84201087)) (cond (Nat.blt j 15) 0x15fc1a316b1e57675e01a5db87219045f12a85b5fb18fdfa5fac5bf6e190e4100ecba40432e1960108fa8a91e946c0becbfcbf402a7caeb86a04be598db876e990e410188c78f7219524100cb8660432d94a0130b2f200db873056e4bc9ce56f403b6a1c173d63862173e00dca6705ee99eb61950e41db654390771950e41caed86a043b194a017b3ecfdb6a0405b87ed5f84a17b767329ecc057d73367c1dec03b2a4a017e876a6fe7e573e5720a90ab0b81bd6e911eb9eb7721cc641dc87539046f5ccc06b1db8731905cc46ec07e66af6b17306f4db84319046d5ba5ad005785792264200a55a77a673a3080d6bdf908bd7bdea1f84299e9cbaff6cc42410a30a6009890806c457270a05b10a2a62b31b042903b698a015f7a65db4b057ac07b84af6ed3fd01c99e9d4a5d06817bc874b31b046a807af56e1fc3f657d4f877c7306ff093b052255fe23a5f003fb6cca41fdb321905eddde9dec047f4e81372211351a5300fedca8905ce83b1188372a520177c7afbadca9a05b96ea5086417ab06c56900dcb3204032dcc4100cb43107fb71ce4136155e89584e242c18c1bccfa42b5bb1c8c2b9c94412e12cb7652190402dcc4c1385e9d5be476011ce569d0a81 (cond (Nat.blt j 16) 0x165a742a047d5add4990c6816b801ed56c05d4023a312b189589b1d36cec162715ece5971d2c1654983b045c52a84bc186f1300c9742805f8dba89b02c0189ed807b17b412a63b7b512c098cc18326786f26a356d005b929c4b1691f8418205a27e3fed8439059d8cda997612c16730ca7428042a44a8ca899d8a9cc681017dc183a7ad07b6f6ba9741904c7ae25ea8aed7b048d8d04944c874a300b431505d9deddda0329cca0131da1ee5eedee9ee149d0428123600b4103069cf6c6c116801dad0ca81599d59a80060dc1838060f9376b0d7d1d6d0ca8140e3c073e07e73f7b1100009752205e85d9c18330d1ddcf1cedcf5da3ee10c6417ae0036d0ca01768fedb41904a873b41b0403dbf4acc88bb6cc86410a826616812f872b31b04b63a1fa293a81b8182520182b060b018321dd4acc6c173ec9db75a047ec3254ca01760a95b43b054a5cc68177501dd5cddddc182d46901dbca803a17e43a83dc3b47d9986996d0ec16350169d7bc7a98d12f18d407fc5391a6659872a0469ddad3bd8f1fb99a9fd1df1fdd189991fb4031fe8406095fa5fbc24ae7eb06c12801aa869d4946958dc68dbfdb731905f95f98073b70bf4d1b85e51381a12fe5a05a17655e9 0x4a9deb10d0c0663fa0032a5420100a98570418b04b100965020595cc8281498c07ed8c58edda47f0994ea0eac3f6a160100da8520598daf9500da95204fe48b5842c25bf88062b9c8436590a0127e0da86580599367aa1a814b9fea873904fb9e803faa56014aa66a7ae1a815f7008dc9c053ef4aa6ac017b95c5da74a07176dd2813f1eb7421907facc8241dafeb7a0407f3062e451b84f117672e5ee326dcafb8b0418b36ed4ad6ef5b86f26e606214ec5d742a04ed74eb3b040061e0187c143148420122f2af187062bc18246eb5b45e35ba6ee0c5420806ea58c6415c000c54240441e2eb8731907b61cc641062a56f5b9406a36e717ae190e410629db85ff1b8d6b3176cca813bffeb32190406b23b16ec7f947eeba64390418a3765470006d83bc183e4b1572060fddfca9c3aa1da010705a15e3c86db3b057dc02a60cc100c876004d8cf061d18cce7e4299981866061a855f606194186d061a4300eda8505fd0de865a21b46bc01b81b85b8896b3379b764219059d9b8d6902b4072117f1fe57c1fc6ae6b21fa0ca6328049e7ee1cc6417ef6bc6be6e01a3426310a0468698f6c6c117f005e52c84dd6bcb9dfb16b6a761da817ed6bc6b93610ed))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x4223c1fa3aa0e77386c0063fc18fe0648c8f1cdda2620e1261597619062a9dd018b4060018d8d8cecc3fb5da01061063c418b0063fd79418b106399b6b52a048adcae57fe569cca81063eeea550e415bd2690543208041f09d49a5484985cb4decb321904fcd6f9f9c372a12012edba842190418fb0984208048079062db67fae281dcfeb7a043fb1da010fd965807b1d0824196dc74a04046b47046d0367b2e2811fa46f47100a905e8b32423a22a07b6f70619018ec063ac18b3063c08a7b2dcc6417212dc8c622e0ad22dedcb1090698f2c6c1873cb1b043698ca01061c9cf0187c2006f9720864cb3b05ce9c906b8652190418794ba016d47fd5dddfc18621bd77536d1fc060ec7f418aa4b4149f49ec5c6e99486410a96f86ed00dcb3305be5781bec186c736061dbfadcc641017845c3b2cc824143900d0dde5dbd8bc1834063d4186a5fa3a83bc06200fca9404067267323d23eed74219043060c418b90c9542805de09d4e917cc9cc18e3271061981a018f1018ec182822663c66623c2272703b30feda88048f1ba89c41848f89cd6e41955e59d194be14186472b5d0e9ac9feb8a05a3b50fda8680725b5d2c12a9062e0045af018b72d39403725481 (cond (Nat.blt j 19) 0x4186a0639818aa368369367edb431905a060dcdbc1839722060e0183a060ec183d060f0183efeb43190406f8062f001d50801062f5bfc18e076706384436c09b8599c18666e75de90ce8ce4073e064f5e8dff75d950e417a142d7a306190186000aa86bdcf0193b7a17fb7a27a0000194c901065a16b9c9d1dc48818b876275cada4dbc8f7a53818b1062c832f21e83721ad0e9064941972edb73190418e67ad7a80658c192267c7b00f50e50e90fb6a50e400bc8388bd039819370a9064e54e82ac197500ed8350403b6cc411439403ae1cc12a400ed87705d9deafb5d952410e54230e8060e8183600196a7a400edb860403b6e0417a40e467c4700e022927f2a57637a70e523b6190e41221c5d862a0406af6b027b635060d09f0b9418301357607a40a52e762f322064b91c1a811c94fc1f018274af532473001930dba964904192b2bf060c89e4c9801d0c4c1edb3109046017e8991f91c90889ee8ec8187f063cc19601303aa062d5df19cd1a03f6dda01776064c5df8032589017710c92108043b0190c42010ae17bc5da92a06a4acc6c10018f5062d019235e91a9063a8182812966c6ad62372c2bb2b933926f23f0b01b0061e418e85dcdfb72cc641 0x10796aa062841d8192f1c1936067bc19f514fc08ac59eea5cc6411bd1670668819ef0c9732804183d0658c19f42b12b00678c6ac19f1075edb410904193a064e019f51ad7310001d4c4c11c07ba06795184aa432594a012aa3681019be2b7061ec18b8062d02070063b419ec063b8193e5c19e900786196d0ec17f47f501ea8aa01860065e419e6430064ec19b86e82aa2a90a60032a58a010ca96480419bf00ca9640419e1009654105fb819e6ed86549040361d8010ab1419291a81b5b875219076ea5ce41063c018ac3ac09dc818377a2223066f489019e307d06794ec9c8404418eb4818da06380ec418e17202818ed066f019e202ea548641dba95490429faea5524100975260418a62b527ae1d52415a3b87e43b04182f064803fae9a01061d818e3061d7ae10c641061c018b8061cb2a3f92c167f90c42411aa0653108040066bdfa41924066d518018760dd909c5dd09c81bc7d86818a5d06814910019a20d743280403b5d1411c1d0c420109731080418bc4725fad2c1c95eb4b0418b40c9520804dec0065ed83109045d46ed431090726350ec1c6d432a058a60c6810c026d062b831884201063a71b61ca81ed875390406e56e6060d0ac5ba1ffc1835)) (cond (Nat.blt j 21) 0x418fb0bf0019ab068f018b4c65db3b04196277942a010d0adcda86ac1988881973065d019c365cca01181a33dca83190419a7068e040c1a271ef068d5fa8198197f065f47e07cb1b6dd68177500bc9da8bcdda1fac183d0019730bc065e019790019ea066a5af419f8068adaf819aa06589ff81a29066fded957f6067d41833062d41835060e807e67819e9066a1af019f7068a9af49f419a90638c19612ed7fd068a019be063f0ff1ed4bb018ff0f9652804bb4192000f97640497ab0b5083ad080d84689fcc19f2060c018b2060c8183700fb49acfb1ad1afcb060bc18b1060c7ad950e413215f6dcfeb6a076bb2da81066bc37194a01067afb1950e4100eca650406bd2ef0658ca0c19f8065acbc65ffb52810a03f7065b418f9063e819b13019a838d065d419ad065fc2a802e3061ed9f419b05ba1c384988b9437298a017fe77d865cb4b069972d2c10608f6bb21a81060ebb21d0e415b7065bc197900fc0af81966061f403fa3201711e8066a422bc2bd0609418267ff060840067b819610074312046d7b2d0c641065ec197d106dc19620da7528061d72d2c106680196807d065c801b50f3a73cb1b043d0369cca0106594197d065bffad042410018a8 (cond (Nat.blt j 22) 0x1061a01a67062941927062f5e880739064c0e8cdac19bf24db5bec1a2e638218e860629031a7ecb310904187c362017829972cec10da7428041f0af08d835e601cf018b773d33efeb3109040067d41a20067ac1a3d07d067a40065f5c065f36a3ad2c1019899902063bcc3636807f37f406b1be00b7317050d5bf41878063e97881acdac01d040c106b06cecb7109041b1972dd2810019274740dfbc19b33ba066d419b80a7060fc19b90fa7bb73f7e55327bf7f3061f037254a01061e5fcc18f501c9c18fe37100ba7470480b76390639bae195241b87eb4b0419b5068fc032e1881065e018fc0b7064ac1926065b83f721a017bf0dfc57b019290669e5b21d6817b47ef310f00066ec1a6c1c2f82dd10003aea1410dfe5fe9df818e81f97fc0668c1a64066e41a6a76906388197507c00c6524041a3e0e60a0180068dca1819b7069a03330065c4394196f0e206994036d0dc1001966063f663fb5281063f82f5fdc2fc19722230e2629731a041a3007b076068e40068f4197c063d9ea819a8065b10cfad0c42410ca43280772bad2c1002c42a82c0196c7f1cb4db3b043060a41a385b9065de5f2a1281063c108c19a2063d10b1efc18f5063dc18f8063e818f9 0x40000000f04000007c1000004f04000017c1000007f04000023c100000af0400002fc1098760804261d8601098762804261d8e01098764804261d96010098762040261d9010a98768043261da010d98768043a61da010f987680401d95041007632104261cca01654732b04000027c100cba9104032ea4c100876310432a5da010cb97680402ea6141ba975490402e1ccc100b8735040150c80100ba8770402e18c4100987560402e5cdc100ba7370425d4ca01ba765490529c1508420122b13a062d91d8183d0a000db63505eac3fb6ce010db6528041d82fd2b1b06891ce01a7306a99ce41a25064fc19bd061e41aa4068e94801831368065ecda8247e0af067d05a0197f0668019a1067c419e9068e02cc1a2f0b50b4067f01a34068984c4050194a060a0fcc1fc741500feba4043fadda011c3faa1a01cb7654905cc6a3b2de811807240dfb9fe16c8036a19011e3062997a818ac064a00)))))

theorem ok : empty (outer blk 23 700 24 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 700 24 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 2 3 7 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2476]
      cases h 9 10 12 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
