import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,true)],[(1147,true)],[(3021,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400a30a65218054008730107b6e0c241a54b83b06992e0ec106e060cba980905e0196a592810a964180419591cc8681cb732090721cc8241a54b73b04190198000a9764042c2ea595241b8732090425948601097321805949cc2c1ba9730904076432090401d0c841098643804400ba96506a5add2c10a100284406c07d07ba9dcb8a041ab2e1082410002ea1c412bb6e60241742980b0590a602c174299086012a9ae5d281a6b874a076e7a1ec1e8742090400db97680402e5d0c1b9732090540dba65804306c96b874a041800541b2eb21da81009743004372e96010db94380696dd0e810a5321805d94c82410a65318042a594e01965b74b04372e5a01cb95209072e5082410db9538054e5086810196a1d28165a974a06996dd2c1c87420906ea721ec10dcba680407002e1d0c1060fcb870904036e614196db84a06976e1281098743804d0db9658043b659601c74320906e5b1d2c1edfcb9a076bb2e6810feda5804000da9640436a596010da6538059661d281659743a061d0c8241002a590e01096421806a6e1da81b86420906e9908241edb870904372e1a010da643804036e1901a9db86a07b2e1c2410db6438043b6a5601cb64209076bb2da81 0x100a743004006a0043203042b401950d4112b0953218044a590c4e42c32ea54e41004d002a59581642a8d0a50a10a200a651204369946011280ae164129eda983907b6e60e41a98dc3b043b6946010db961807b70c8241a5db94a0586508281b94c32b0400ba541805b402bc2c3a1cc8241a98b73b06552dcec10a00dcb95806e721da8112c0e00e6732980b0696e5ce81004e82b0500b873306a56dcec10730a95418040cb7310904288261cc601654732b04197b6e1ce4109542080426194601009651204a865b74b0436a5460113401d9508241ba8420904255086010a5421805d96a12c1a95b74b0436e9da010a952180402e9d0c168014c80c10653218042e07181c81f84831d908241642730b06ea71dac10750b207306b06d5c1dc1e43ed90a1c2c100d1150fa075002a9969969d0e814c3d03d800bd292240261d0010ee07707818380ca61c281432870b042a4c8601a9b843a04007ba5b874a041e02981dda002d83b428c29c29402c6657321a042a5946010e83dd0a0c2c1ba98309040619681f41fc0529870a04184150c86010643218055261ce8158f102a882436e1da016c2bb2e1cc2410be0630bc001c82a802a59401cba98390595260ec1) (cond (Nat.blt j 3) 0x7b21c82410b81e40b90fdcba806d9320ac1964c82b0436d906010dc9658076fa1da81dc9fe8b07fa1d0a4100026194010096545048847887c078c58c1c8372e92011ba06c0acedc842906e57212c11c3f42950c60106f7402a6094106275952082c192a540a046fc1c14c6482c11b80002e95041521d0c4241e8743290436c69029296e5d281006942c86982d494fb6e0824107f643982b06e5320ac10a6431806992e0ac1a6db94a05459082810a601d06082c1743820b04025d0481619430a0436e50601cb943290400690db7438045fc68051a2653982b058ba98209050c6082c1013a54b72b050edb542907b6dc8241edb982904036e5401531720b045f8036e5d8100d975504025d4c810321d042415971d9db9ec8b048165245985c87539741a072e550a4117600e168654982b05100c874504c5508281485b3210c4241659843a0400dba618044f85d8036e988100a9612058690828161a740a0402a594810f2cba9829043a72e9cca410641a2619820a043a32ea50a4116f0bf0e22f21d0ca41ec8742907f21d02410a7431807b6ff22c1431980b043fb69a010da9438076a7b22c1003721da01161edc8209044f6e9320ac1743982b0436e90e01 (cond (Nat.blt j 4) 0x10064312071d0c42412ae17f95b843a050c61c2c1129edc870904b869b7212812ac0eda6580402a50fe0a5ec84209054e61ca81639872a04198294c8201238a5b963a06e9b212c126400032e1c412601bd262003f89c44fc5dd87654329079d950e411e60a4320804021cc8c1008732506ea60ca411e827f1ba226516320a053cb873290418c787b6e0ca410ad654b83b06552e0ec106e165089c43a8707107d2340258ee0ac11640a963180721cc424100763110401ff0e406206ba4b963a044848b58c6602c112106ab63c82b0658f20ac10db6318041ac1b01b48006bc1b89b86a47d79d9442410a4651720b0501d2306c196e1d28107c7c5071789c41809882ec188896db21d28196c874a041849e819419819ffa1c824100617e23e2230b7221780439872a059261ca8100a9644049a4c580cb872090469656e1d28117712b00dba52044ad6fc87209043a83988ec022e008742504680021c80c107d06c07000a964604b188c4f1ad260007641104c0a80a943180449250ee0ac10dcb9480400a5edb9549076e79dac12802e594010e01ec183847b8a2e96e592810632c988d38f40013159952e0ac1764310904372d9601233964b82b0488c6dc1f1906602c1 0x120261c8201641720b043cbb721ca410986418048d72190ca41236a9dc86a0400cafc3df2e10ca410f35c48196da00da08c9465082810d40f1583faa52dcac102ea1c82410f200b87230436a1da01276bb2e281008b1b237e764209048b48e08c0ba55120098431804a0dcb84804aca10edcac133c00da95207b2dc8241fcb720907b7f2ea81d9ecb8a043fb6560100aac38c261c86010be643872b072dc84241743a696e19281db8e76b06a76e12811f90da931805464c8281a93b72b04027c2fe2250002a5d8011fb1fd073004320004010c80811f3007420304021080c17654309047c87cc4d07d570f42f42b5124ba8742904b88af8a8fe1d082412b423417e0ed1210f417f3210f508a9cafcae49809f002bb2a900ba64704aaa90ee0ac1440372e5812a02b31ad0dc976804a832e7a1ec1619320a043fb2ea01b93c82b07b27e1ec10db93180470f20f90094312043690c601cb943090650f20ac10f7daec94a05200025d0c812e127b27f0f12a6009a09b89a43b0022327e2bc1f72737653109049881bde0a953180498842ab07e2a726c1fe149d03ac9d822b126526b2660e90069418869018e56dd0e811039402ad44a076341c8184af89940190c9411ec))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1226517320a04ab4aa801623b83bd3e90a96508042e594201519650a04da0da4fac019080c10fb6e1ca411a23f10742be2e52e20a42b86059800e03c38801cc84812e02e1873b72b04c88184c809d00272617320a04398cd802ea58c13603e4336361ba97329044d8eb0f880261cd813b0098321805b0da541804ae402950481c765429079d950a41144c86ec6a019cce01bc2d15261ca81654872b042d0a94b864b72b04050250c820112f08594aa4aac63bc1340001cc800120cd41936a79dac11310650eda41804bbd9521cec1b83c72b049f2a6e19681a4db83a042ac000da95404aa4025504810da941806a52dcec127726dcf082c127712312607078183fb708241361cf70ac100e0543208071d950e412a83392f4271ecb732907f2dcca41edb7329049bea76dda81a5db74a06ea1cca410fb0680694c8dd5a51b20b043b61da01fedb209061cf6cac1003bc19512f50096432042590c601431720b042f0031d914127932a201b41bc6cc9b87909c42d438c39696d90e811aa772da81a9dc76a06d931cac1edc72090401f3264554017127541846b8dccbba1b6dd2812610feda98043b619601edfcb8a040c764329079d90ca4113326b542550c6012fb262 (cond (Nat.blt j 7) 0x404343a746b1e84633b13ff2253fd2e858bbcbad180026338eacd94790ea1960c868142d0a6510804016b33c00284018840410064101040194404100651030426190201098650806a1add2c133200a876005188ce8cf01c0de8f810f81c4025950c14373f83381fa3f9287ec9dc998aa4cd8237616437b06516036e006c4ed8aa73b82b0453300714203e53e12e123023764b8836d946012370cff802e995c1063545d499cef4198fe1c13717316b23e16d16e00f9cffcfe4e80ef0040fecff8aa8dfca27e2b32b4fc874290436dd06012b42b52742b62b70e62b9004e5c36d3ae008432104c00a654304fd8fe4aa8aac9f8a805c452ae2af17327a3be7cefd465c82810a97438072ea5ca4100ad0fd08a8fc6e97212c10dba518054690828151a740a04abdd26082810002994081454699428198a650a049ac36e942012aa220edc83290488032fc22126f2a423d2633b823e2343e200b9741049c89aceec000ba543048dc89b6ba1da812b710c2ba0e322ab94c83b04a954650c28122f008f0e94a9488c00096433048908c08e8ad4033733acb9543904ef0cb45c8ab836994201741830b04021cc8413a10db951804fae5edd0681009741004025d44010b52a8 0x11b5643720b044c11d0247852006600c653721b0426194e0100a6532053b8fa13e53efb2e1ca41fcb87290436d94e01cb65429076bf2da814fc0fda5380468c5c3fb6dca4103b6dc8641ecb721907f2dc8641cb8721906ea1c864117b4ec1b13bb1b217d17c17e005dc6e06e4c9adcb042c11741f785db74a07fb1c8241d9ec76a0551ba12954a872a046ec4c824c84201246d36a3b1ec10fed858043fb64e010da86580763b1da8193d862a041f6ea1886414352c00eda858045b03b6a4e01a8db76a04a93a862a04416a16bcb86429072e18864142e100165862dc1b050b10d8842810099c5845d50a858d90dc86c1164fedc109061cb706c11300000c840011342751a34251a113c00f8810c842011af0903c18802c900a96540402ea55413a03f412212312400b7325044905f5951c86c1095410804010c400136d36e1231fd16a4a516b37413513712513612713412613f00b7203044f0000a954204d3b900ffea6e1d68154a873a04a00da149cc8681547321a04ea8015081010965108040150c1c1005310004015040013800f4ec8732907f21cca4113908eb11c0dfcbc11a08a9194bd001eb3373ee0ec4791390022261343ed4780032e1da0146c1fe464)) (cond (Nat.blt j 9) 0x1b84c72b06e1b1cac15722a10986218055e42a508601cb6210907b6fddac1ed9f76b06536d8a810ed94380405a0452ec7654905f495c51fc8accda976d928136b493daa6d90e812260086427061931cac10a93108054b98861c2c12362e3dc8fe7b07f9d95241fe7210904ce76db9cac153193b621a06e571d2c10dcb9380401b6e3b1ec1fedb87907b1c842415601fa325087dc9ad488ee4ae0aa802232622652640019d390cd08d8ca88e0994000c8723045f88bc3e81d01d41fd4c94d844e456e0655664e2382eb2e18ca41442618c6012801770fa9658053f595c84281a9fdb8a041ac53e553500ec8730403b21dc1ec74329054c14f54f050b11892e00c02a71c79d0a58c5c82c12292be1fea6db84a054a13854c00190c84106dcb96329065b6dce8152b52800150c4201098310804294c42010a75321419e9b6dd28196db74a052e148b2e590a4152402a7fb6281524a5d874a053ec6be976e0e81d87ec2b047bae0f086c1098430807b7084241fec2109040371c941dbfec7a069771d281ec743090404a052a522070001f41f829cff51fcfe86f02550c20100954340436550e014fe3f5162cba542904cec010c804100d965404032dc8c10710953108054 (cond (Nat.blt j 10) 0x12e63250a4079621cb8e76b0405a852e27762a3fb0b82e40b75a62eb0b401790d3e06280a800a943204b8828cc843812ccc9256e192815bc0fdba5806eb2592814e9bac864a076e3f9ec1dc9e76b041ebb23ddac10b00dc9438056db2539cac1dbfec9a0403b35a4063ba6c74b04cf16c4fb4da96d145572c1ecefbb6e50a410733295f03f0fecb8790470fda658076bfb2681da9fe8b0725ba12c1fe84319040da6e74b04cf4f0a002a7721281da9e74b041f4c00ce81a148c2b96a94edb8429057c828c2902c8295790ea69772d2810a5ba5c74b06d0f1cac15ea3bc3a15720b6421805032a3385a2a5b943a0696e10e81a5db43a053ce10f1cac1330073075fe74329076d39cac1db6e74b076e79d2c165b421a06976d8e815b03ad5b3b63c72b0528ccee56d086810a951080405a807d572196ecdc958d4d9086810a20aa2fb53c5c9f8ca51a4031c84c1301c4ca8e0b65b00ad0b4a5d843a07613b0ac1009c12ba6432904abd90edcac13750db864804372d92014b2e3ddac10d6a168193b6ff1da810c0447fc721090403f21d41edbfc7b07b67f22c194db72a04f007b94c72b04757d24d3001e652600da963048d569db316bc29948c983dd90ca41235237 0x16ba0fda95804dfd8b00259408100fdba405ab05d2ea58ca414cde9ac00372e10157e0dc865804d62536312424e84bbc1f8e8ea12dcac10f43780f60da84380437210e01371dafcb8a07b2fddac1cbfe76a049132c84e72b04036a235084f859c5b47d46ec6e0dacdb00ba8632907b218ca411e336910500980b97b2190a411e1367dafec8a07fb2dca410122b136222d1a71a81b2432720b044e0d5f43220d96438047947b836e18e0109631080443693a736bd9eb86a047b87ec2b040576cba6429043dff1d95241763c21b0500041681a18f086c100c947815c04e1884d80df84c8d8bfb21ca411280d963180767b21a8112532936400d80ab8ff4ed9d4ec62036232ea64b72b0436508601009421204036591010da921804b0aa0b50fa00fcb75076e3f1ec108be9594680cd4cdc05bc6661ae00da764076bae1a81665dafec7a07ae3f1ec1666136dafeb6a06d93b0ac1002d6ea71cac15ed071073218f8b97b6d90a412e700dcb66045a198c37190e01cb8fe7b05b0e3dafec6a071939cac100bac2b0caaa6e19281a9c864a04507e3613233cc9767b21281016b439cba4c949ccf8815084201326792c43b83bc2c83c038c2a035e71105f832962b5e20ab)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x405af5a86bd6bf4fb0c5c08d5c754e1f7300ff32de8721090404681403fb21414ff32a00da654043694c6016bc38cad16f56fa5ea010d8800ecb9507b2e5924100b9652053bb2fa1da815274f86aba6b743a05ad93d9e1ed4f40680634a2316420a0405e100dcb94050f93c548c72ff1251240001d90c411650087435055d9483e1d0ca414b86ab4ee1776ad2fe4266e84ed5bdb9643290727a1da814ba6620cbe5bac3fbb2fe1ec10fe0052681e04b64b7fedb829053f5ba5cc6082c137417937264b731a040008721307b6e08641643b82b06952e0ac14af13a1730e1cbf876a05b84f95affb6fe1ec116e16001ae0021d514143b26143e6632b709854380518aa16dd2c11e60dca958049a49d56cd56226686e6a9b874a057d19b69ae1ce8147d6bc16267847e0be66a0a6321805698552b5676b26b896b873a059c9589191b802476359dc0274fc87219046948cc6ac00daf59bd1d1ab8df01d03846ec96429052c80376137649873a04637926fec87219041c00372614122d4ae1a517f43c1a2ec963290436e592010ba00eb8bf11acebe52e1ca8143a872a042a59a94ff6e7f22c10af0b0c8fe76a042c42c85842cc2d42d000a56aa0da95080436a54e01 0x10175bc36072a0053101066294c28101cc5da57d5893fb6e624162172d36c72e76776400272f6fc5f70002e9d98176200ba761059ec2d1d994e9ae5df4ec1ac1dd4be1cddabcc80ea4ccdad8289dec1cd39c65fa3687625f95e55fd5fc5b576c77296b743a054d93f9cc9ccf9d94ca4108a949a0d26007d53700abf21c842415b616d017f83b21da0172957372b5671c1c15b43fa1da014a756a57c00e874505bfd7d1cac21ba27f5670a65c04b32614b5e843109058da5b210e8106f4f40b5074015a003a1d881565779449e88bd2bc563473f06f4ac37553c5ef0717260ae23d00431030420714f90d3dd6a97d8053f52a5f52335a94f8b6c843a04062f7284ad95b873a05d9c23ec2397606f107853800fa44235005310205d0e086c11ab3c70c056c4ab4e91569b6dfa0ac14f3346a656e0868195b731a055b41c8095b721a0658edcac11a44bc001c41cbb720864107313300542120401508501f87210905c86042c1fe8210907b6e0424131ca17f549a592e06c15fb6be17d226a6dcb4a051d81b6d0f20ac1953b82b05ca9bb05d45bb6d3a0ac196b421a045d58ed086810a96108045d0018c4081006410204da806b16b7721980b054d0025d0941) (cond (Nat.blt j 14) 0x17ae6b30dec442ea7b30b84240e17ab7c07e27e56767e46a77e101eb1ac5ebd965c86817b04217a8cb9732905b659731a05a844a000608c1e1ef5cf158c32588cffc02e608c17ed125019d1ef19cd8fd9d83e1e8c1b5e91fc8fa018067c1b81bc1c21d3086c12ee1ea537210a0721d50a4109875380406380a4019dde8d7b4fbd7b1e95786597212c15ed5f431dd8190842012bd0d9b83c1e95e99108285898ea93d41b18a586280162bb2335c18d8b9e2fd61969b065702a41882c02d57d5791d4fc017cdfa4fc9de418d7ecfc072b82c298298c82010065326054d8c86810aca6db93a042853ece89964c8681017b043a0005410204e8402ac197acfa9dc5b3f20d7a97c57c97cd7b8fa17dd9650c6813e837d00ab81f03d429698ee0ac1b97c82b04960063f5f80e17760eda5380460032102046c8aad8a8ba2ea6086415fd19df14e084281009853004058a9c298c42012e30a6530804d5f820b9ed97212c10dcb6380402e58c8163b721a04b639821a041b8707507a5ba5a9974c82b0538005a6dbec96a0569d6992f837258e01ec974290455b5edb97290407380db963805da9999ce18e5c8681639741a0538cdeaa5f70ac162f2a05b9b94c21b054e504281 (cond (Nat.blt j 15) 0x1060a96dc072507f060ac182e060c05bda8c183b00cb971072e7e1ec15a95ab5ad21a94182f65db94a0650f206c1151e95ac187d0fed658048c35bb252810d642180405be100659421a04183242b12a01cb19fc18667f7edf876a046983b590e0164db72a040007521304fa861027a53377e643a1255e60b06b876506e074010880150c5c1122002b19b827a24200a4424016f5f890d99997881a81c006e60a743280401d50cc100a743204029d0d0167b98a743a06a6dd0e8142f6eb15fc1f1627f77f8082903ccff02f82a9ac59e99f19ec00a80dce4295042016ab67967f6707eb0b50b77ec00199989e010b0182176406506090036e990142573cecba98905e8daccda9a9c8bc242f618ddb85ae1afda1ac42d2800dba5280436e94e0100a53210402a54c811c194c420153a421a054e608681539721a05ae9093b208424141ad406b12dad1ab5ad98b01e83fb2da0115ad3fb20824131a420a06e8f20ac1180319820a0599402a4c481bac843a0436e8c60101aa548da84c650828101ee8fe03fd8811ddaa9aa1a8403f87b76b67b520d3f50da97680407b72ee32b7fa7f84232fb6a60a415f76a67b266c2295fc5f01f4332457f53067004999ed895a950842 0x403bc46f00a5434057d400073210047f47f9ad9ae021f2063a9ae418bb734769772061f86b9af1af5af818f56e06e16e26e3007c9b003210604e318fdd99bc036950e010a5430805db9eb1af4789d0e042c11a9067062d8036d95014e86b7166061a4186f0db5438043fb68e01063b552e5ca811b70a32108050ce8f6d8a81b62c81b0404d0e059c6d818717a36ba062b81862061a06cd900973250407a0954b82b042a550e010a9540805d950c64162e546320a04290c42014307652109044f86b45ed6bc87b373c6ab1b61eb2418aa63ea4db63a043fb692010629c7a83b65520195db72a0400f46b677de873109058cd7b96a7b60842416ad6a41af735061857b8037208c16236a90a43218045061f1dc5dc018a176f953b72b043b69520177506188bad518c868163200182c060c9cc6602c1a4b973a04046a6a006185e84186269ca0c86811b65ff0e91b77e66f17be77e2791681696af12d17c16a721840b055f45a9c86082c1729678edc840907b7204241728062a99f8372a0a4060c018335ac060d56b45d1aa075b05b25b409a982ed6ddadd6e56e8e00dac50030618de98186677f7e7473061945cc1a14ea5ca8100182c060bc1831170060a4183c))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x694edcac154372e160123e5c3f6a52013373b023c3f6bf2d68167247eb53c72b0407654109053e55fd680182800521010569c1826060f1fb006334ba5680985418055f15f43f49d48d4036a15014f500541060517377656ae0943218042b0f56f00b87250402e0c841081831061c53a0007c5a94b0156a885abdaec76a04032dccc15b0fec73290598c0062c2a76e1681cb854290400eda9480578568ffb6cca415aa061e5fe15d9fe57a1aa17a819305e2864db3b05ff978006e34af071011f16cc18a45bb064a418b90649c063000876460418f06e400a876204186206498182200edb850418230a01a6538060e018fd4a077c0a965280418be00a654105ff01835062c818a956752f5c2e12850b4f89fb5594029505010e40dba4180534bc36498a510a0437e395b741a04191cc1ca007686e56ea15950c42410043214051bdae018fa3e13ec67e063add91de5e8818ae6f86ec09bc5bcc6a1bc86a9bc06ac0064906b806f872666f06e0ddddd85d89ae939818e9061955e6592dcec101df868818aa7bc4f66e80639e55320ec1b64c83b0446eb061fdba41c1906082c15b17ba67a416320a0406eae874109047adba1ac83fb256016e5060f3b2590e41 (cond (Nat.blt j 18) 0x6a7b1da8146901606d6ad0db53180402e14cc100db85404052c061e02e550601528a9b965a041c418af017c1fd418e65b70ed7727275297770639c19ab5ed16d0ab15dec3f71da01ba4c73b07b71cca41003663063c81937065d9fbd4ddcd9cddde9deddf1df7fa1cca4101d8deb82065d01869475725063cc18f00b201fb1ca5dccb88182a73300a65360568418610b0063b9dda59320ec1777776733778002e9dfc02950c81004310105da98a4182906253a063e81f82813b03061a5791fa58c5d98197f76b065f4192f76d065b9f9ddbaeb21d28172e72d76e77277177477372f014897b5cd578c042e73f060fc193800cba95041802c001c8414167306199952dcac1954b72b0418397645b80cac5dd82fa152dcac17624fc5418f263f4e45bd5e701bac18247c3a9ad17b02614c6011c196d4f0063d0183f6b40ec0ea235064b1bdc02a58d01cb6310904187f08196727336826a30434197b003a0ec9d9f6fb1da813f12684270be93b872a056fd7859ac197324a00196fa96b73b058d8258c86015b33c2a50420194b531a0466aa0da9548042fc18e95b65f8064843817e96e4ead0fa52d8c681664065b252e18e81631870b040060bd6d9fd598614edcac1 0x10fa95480419256b6a9fe76a04fedc7109052d12c2d8f1c6c1b83c71b06a76d8e81a9db83a052c5bf41a2594b621a0564ac0019f84be57b7bf065fc18ea16716617757e654710b05c9859ddd02a50c2011685771696f7063ed5ec29a98edcac1062f9fa402a58d8163c4a6104f8cb761c8424100b8721044f99f8063f76745efd77260644ab7bc0fdcb9804372552015a5721ca812965cfad1903fb2e601067a4500edc730424e61615396000679858458a5771ca814654630129ffb1c424163f46c66146d13db62c71b051bc19e295db62a044f006e84a2067c128656e18a810a54774a247c42d863c72b04d891dd1e51eb2db9cac1136066f84dc0066e1dbdce418317e40fdba4804197fbac965a06eb2196813337333e43e53340dc953804f9d1cf2579cac101ea418a73a56e1ca813d1e10ccb4764340619836e19601863b72b04212d43443312e12f02936dce81a4d863a050c14892bc01ff12706100cb98505b73000654330418680a312e6f806640d0ef0616b30fc06298189ccd8818c1e984066c94d418b76f906291c9c4c4197172872aa5c873a05ceddfc19c4191bc03b21d41068060f0fe04b805f4062e9df436e552011418b30ea954806e571cac1)) (cond (Nat.blt j 20) 0x106ab56d56d16d96dc1ab373b5baedfcb6a05976dd2810ed6538040ba97219040261c981647d5fd8ee86e46e802550c811e63ba008542704de4598d5bf0942108042608420124372e060113a06a8019fb00b821104494196e5b15b0b72c71b056c5d91789cb8031c40c172ffedb2190590dc42c172c864db2b0419f1016b459dcc03e5dc178859819f0063e1799ce978d6aa52a18a815bf01db0d0fb0fd6b9060fc4c5b8ddb91a13841a03946bc6b54c72b053bb6bb2d6814ee7254f04f1edfcb5a05536d8a811405244bf13bb8fc76a05c87b7ee16814bf0ed543805536dca81003a9dc06c5ef97a4250c42015e122a1b3761b872109043b801c840c11bd09852180578aa16dcac10ec0686aa6ba060c0ab0372a52010f8289cb9f76b072e79dac1b9c865a05dc50fc46ee6d6863c71b042b292e18e81064edce53003d04c4d2819267303018ec39588f57b4f3510a4b853a0407fe1c00f83b0066e6152dcec112d0f80da854804372152017213b23b33b43bc4e5c85e72b040342e6a56dcac1063f6a721968172e4284a10d952180418e1794dd0c4712600da94205c903fb65201d9ec85a055b53946853c72b0652e14e8101ae83f771c84241b85c72b0400e0 (cond (Nat.blt j 21) 0x10b7421804372dd201765b74b06a62dd2c100ba98507b6ea624100b75450403b72d010075427042610860100dcba606a62dd6c11e506ae90901ae636d1ea6bb0dba54804372952010678c36e99201069bc0195094172b72cf7654290419b512c1fe06106789cb1f008721505c63f2250a4210804183a1fd1fe166738065bc1a645fd068841ae5061cc187e1e1062c419a8ed87219065761d28141ee0a06aca92e58a81064a90a01968069d018710dcba380418b10c1a3c06ba8f062d83f690e01453a400696300087103048fa58b206c11fe062c418b33818b2dae875a0500eda438040062816a8197e0fdb958041ab73ff872c71b041898a76ffb2281064ec3a32e5886411f35f4a3d962a040334064d01aa33f5065e0006a8a8ee58a81063e8fe01938069925721d2810618018a11018a6fe8721904ea418a61e006290fcfb258864106ab58800a4db62a041ab65fe643810b047b48b007a43333a2134dbe875a04196d1ec065b9ffc1a791e6068b41a3337e1e80189dba89adbf06ec010c40810689d6c97ec1a620688c1aa85a66bf002a019f86e406a9c19aa6e5061b418a26e60f26e757315df9895dbdaf85b5ba09a419711773a11b95b15b2065e81aab 0x40000000f04000007c1000004f04000017c1000007f04000023c1000009f0400002bc1098761804261d8e01098764804261d96010098762040261d9010a98768042e61da010c98768043661da0100765410400001bc1)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1147 : CC8.value h 1147 = h 4 7 11 := CC8.value_turn h 4 7 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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
