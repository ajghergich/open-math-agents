import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,true)],[(1675,true)]]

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

def KEY : Nat := 262144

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1eb8f93b075bae1281002ec03729d810dca75804e0dc751805d6a0ca8139d6988681ca8e93b0435d886014b5fb29a810212ea4e81b84e93b06106e42c1edcba990773ae1e816429c371d9601063a84b93b05db2cca810ca84180596a106810a762180772ba62c10dca658069f6e1a81a6cb32a0429c36988601daeb86a0400765418042a5b985410905d864932b0436e15201752c93210907a4c84241648532a06e1724ec1b85e93b04372e1a01dceb86a0772fa4ec10dc641805932cca8164cb93a04c86e42c154006200b94350650ecc2c1dceb96a06e4c842410dc6518061964cac1076521806614842410db8528057001d950a0107006e07642180619254ec1421530b0654c842419865309041d94ca0100fedcb90907fb72e641a85b94b06146e42c1843b90b05c0ca85180590a8432807b72a1241da8e94b043f729e01fe943090772ffa6c1032e50c241eb9430907ee50c241943ba0b04372e5a01edcb30907b72e82410cba9880432ea1a01ba943090402ea15c165ca94a06e9484241dcaeb9b04372a1a01a85cb3b0436a14a01daeb98a043fb69e010eda52807fb72c241edcfb9b0697725281943cb0b04007654380401d951015432109041d90ca01 (cond (Nat.blt j 2) 0x1da8ec4b072a50c24117a0b1cba8539076ebb26c10dba86804000dcb8305498643090661d0c24117f0c7432804811d06edcbea9b04cea94309045a029c38400e20c76528043831f6e12813fae10c241003f03fc48480065216043943e80529f2e52810bb00dca7404012912d201d9482010fc0a7652804014840410fb0be0730fc12500010c4141215430a043dd9610ca810f5a932109043c838fe4c8424100a9435043b403a50d410e6dc5e94b043714860106f0aa131142a02ac38c2b039430fc0fd0e865cb32a04294076cb94a0439058800cb842805d72e128165db84a05d76e1281a5db84a05972e1281a5cb84a066108424100c752205124294182ea3e4ec1edcfbab05045beb321090403ae0d4107ad7eb86a041e835d9060176cb84a040122a8cb93a0596a0ca8106a07c068a6cb94a069f2e5a810a642180429d9060198764290400bf0e00ab0fed658043fb5d6010feda5804a0fdca58046daeb87a041c990a76328041baddba4ec106adcfeb7a0419c00da7658056a7cb86a040cadb86a041a0329906010ca8328046ba8e93b04076ba94a0592ea4e810f5006dc6e94b0773ae9a810c6431806992e4ec1001bc3f71960106fdcfebaa0435908601 0x1edfcbaa075fb21a8113902e9f25ac10710dba758045dc098764090661d90641236007654604190019500c10a64108043e41901f835d8ca011733402995041686f43e06ac6b03addb76c93b05d7818818c1904b81944d41f01981f819c098641090436d906011a29865409066195064198654390402195041c98654907a6195241321540b046f402194c41865943b0650c842410754328042950ca010c5432804284372e1e0100cb83304032e0d41cb321090418836e106010db84280402e610410bf0e00e30d7532804015084011a41a30b01711720b10b212300c9435061d724ec1cb8e93b072e3e4ec148b76db84a06ddb252c10ed7658044c43fb2de01edfcb7a07b23e4ec10ebdaec87a043c5876a832a059ba8c93b0400ba1eb17bb64c93b075fb2da810e4edbf93b07b7f2da8164db32a043b5906010018b6eba4ec1edba90904c86a42c1841a90b0592e8ca8176ba84a045b80085a01c819c4001c859ae1324ec113301bcb84309046e45d81bc5901a835d94a01164127a76b94b05db6e52811630dcba780403b6e541b85c94b06e17292c1b85c43b07b650c241ec9430907f250c24100dc941043fb26201edbfc9b0403729141fec4309045fc372a6201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x11ab0d7510804787b73e62c12bd1b00dc8328060c72c2c12b51fd75a831a046d00285f89e099001e81b322d0682a02321ad1f61acdcfeb6a045f037195201009a05b849802d9490126822b0e92692bc26c26d26f27123600b653105b236237238239edcb539047fc37194a012a565cb93a06a16e4ec126e26f0ca85280592a14a81521b90b04aa888437299201a6cb52a0489088c022723b2610fa0be00223b0f923c0bd23d2b026022b26122a263000194c9812384859489c59ae32a4e810b80eb2de0a17c5c480bf141c06a3fb72a641edbfcab049f72a3e4ec1001d87a1daea4e8176ba32a0439839c00b6dbfecaa06df2a1a811e20196e8ca8165ba93a04384380000dba85041989fc8bc8c07d48c889c7dc7e04dc8d07e403258d41865c93b047e02a02a40321d9412292282274436e996012580ad141bc29d952012c369952011e8276bb21a8126e400242950420113b087951005e05d07842a01905c42b8299db6cca810a300032e9941b65c93b0436d952010640754108044ccb4c2e9d960116d00cba7505c02996e4ec113e0dcba68041fc00a20a365db32a043b595201004a835d48601242c43fb2ea01a75b94b069dae4ec10740eda7580435d8c601 0x1189c88f41f0adc35d482012b775dc84a05d77192812b70a32e82b833d23dda6e94b04008bf41e0033a23fda8e93b05d76a128100513400541000460765108047bd9610c6812e82a01f500ce4bac9a4acc7d001a11ec0054200044b8cdcba402190c412b01a02b2004fc2a47c0b84ac4ac87c403a60d4100f96350403e60d4107a9865219042a083211b30ba8328045c82b02c83944a03987e021350a500ac07d49e3fb72ea410ab22d060d7ea86a04183aa3e4ec1060dcbfeab04000ba83704a1ad2ac06d24213a2c00d7654804035d95010f72690fe0e622a2730b52711f127026022b227cadb87a04329d96016a9daccac12300feba780401f12a8687c8af03c89add26c0049049449829449c000edcb104688a841897108849b8f26b00edc7504371d9201009b888cb07542080661950a410ae060b65e93b049ebb73e5ac12312f100fecb505b0feca780402a18d81221ca6e93b04898329952010ac006e46dc2c471fe1bf187807c078f5dba4ec122a0c763180489f1f6e1a810fdc7580402e21f21e21eb2a8007dc8ac8f08a401b81e01b90dca8480401b8fb32109049b86e003ee8d412a12302681b8231349cddb2e4e810bd98651090429d8c6010791eb) (cond (Nat.blt j 6) 0x4dd3ae3e52c11373b52fb3620ca65280432a10e012eea3a52c100dd802e504c11ebedcb41904e92614c8241325410a06ea50424106a0ca943804f80ef0188ef6a172d2c101f0662f813100f94f9801950d8164f9cdf2e54c8241432510b06ea544241eb951090432a54e013b30002610c41984321904c88d909f4cf4ab437190a013a6190864100dc74204b74cb93a0401d0c90103b72e5641edcb91906a0ae46c12036a10e010da842804bde10ae46c12a10742108043fb5d20174da82a0402f7a8b954a041d6550c86413ad0068a996e52c13642ba0da853804df83ca614c8641528310a04cf50c6e42c165cb43a04065cb94a04dcfae5042413740000c840c19832109066188424198631090436e0ca010db6218045b001084041004210304010c4041004310304c85042c1869430a05e00b864605a2f254ae8d8432253202266cc84b905a0dc4c8dc3262eb3282fd2ee32a2ef2b80bf2f30e10bd0cba648042f44a8cb03f0da8b980986520904397a6194a41f98652904898be8be0ba48a0bd4ae08a8accbbc2a1086012b52ed0af2b60b2163121088f44f0ab829cae0c98bc8010bc4c94299d72e52810a70dc752804aec9c01f8802132cca812b32b62b926e 0x127627727816843b842b90b0594614634772fa52c10aa303b44f850623e3843b91b04fc4150c4201301ba997252c106b07a001bd0e41f01c8443127765a843a043dbe50c864120788fb06f029800ac0ad06d3bdb85e94b058aa106813e90cba6280440ec0002a191813bc0a343312f3c70da6528043a2a0ee46c100caffa50424176a943a049a81bd09028c000da8640439036a0ca0100dca660438cf1b342065cb83a04036f3b60760ca84280432a14e010bd3af0bf628431a04fee90ee46c12602ffdcae94b041cd97290e813721ab00fc50fd1802a82d048023af36a070184010843729d2014224402e10d410a13a284b953a060cae46c143d3af00e953505d2a0ca81542a81fd50ae46c107642080436990a0100b85460699324ec164a853a052853b91b058aa0c681425310a060c6e42c10002150c4176a843a04fac32e14e0134ee543219041a10cae46c13e5dcbe54b07fa544241b8e954a076a3a56c137962a851a043698ca010dca628069b2d0e81004e81d8c82010610e824ff8ffd086550c8241b54321905b0cb954805b951b50b05b0ca954807b72d42413f03ec0673eda8cb54a0401ed1ee1ef2432e50e010ac0752b21f5160b65e94b07e50c8241))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x400fed878041f47d49f00194c841658532a041d4842010a5210804314842012ff26e0075324040294c90100c532404eed29b717a4ec10a15459018002a1d18146712e3b5ba4321904294800edca5047d42e92f07d9d7290e8138fdc31284623ea4632e976ca43a04042e1f522a364c7da86a0431d90a01013a437290e0100ca843072a3a52c1a8cb94a040329d04113cdc7e94b0439d0e1d72d0e817de00dc750043fb296012bb3e9ec8f94b04ac00054210804190842011390043213047b40150c9813e0648432a041d95020126d0c76548046ec29d0a10d07d0ecc4952ec4d44bc0369d0810a80aa1a20da8548044ad5208428100494342e07a0efeb84219044b84890990f84a909c48cdf803cdd5d6a10e810653f83e23e10a7650804ef2196442c13bc14ee003729401a5db93a049edb9109042bc03b6da7e93b0403ae11410e20a7320807ad0c824176cb43a06972d0e813f93af3b3003ccfd3613a4ec13f642e3f70f336e0fa0fe75a842a0697610a813e83aa3b23ac3b100cf401d94881007652404cf0cc8bd032d94a01076210804fe0eb46e002188441862941b0618a546c147c13b0a5edcb949043b90f03bc0372e54100ba94307b7250641061275 0x14f4a5c762a052b52a404fa4af0fda758055a83f373fa1a810a42f1275016956987f001d90d011aa1a71e51e3014ac48bae5086413a018707853a1a50fd0ff1202231b93795345a200954230478069c788026c52200cb930041e55e94ebfb72c641715cd72680650b82d498df21da50ec1879432a054d001d8c98117e0f60f80f9155ecdc86ca5072c2c1fb941090437250e01574007b86d802550c4117c3037254e01315c401a00a51e35340fe432951b0403e5914100f97450403e61141279edcf97b04abbb6be62c14b80dc843804aa210b2c6c146e16f4be32f0e106a23b2b71ec56c1e31ab172951cb0b07ee5442410dc95480559401ac1ad4ae4f04b14e94b22a342946a1ae0dc6438051b86b93ec4ac2806e402e54d4126d1b0a8cb95a04aadd2a14e812b01bf4fc012cd0c4aef72ba4ec100fba950403eea141445c43f002e10cc11244a5fb842190402e90dc1fb83219052f41d41dbee8c86414662620064326059328ca81fba8319049f93b03719020165ca93a05920c4281076531806614c4241f953109043beea3e56c1011eeea3e52c1fba8429047e021084201152d7ee508641165876942b07eea506410a50a7002a84d42ccf894b0ecddb2a5281) (cond (Nat.blt j 10) 0x174ca82a049d468c5a468832a1520117fa85b92b040219484100ca8ff84f15cc9d06fc02ec00e8434043a04ec1fc68818c9b56ec9b96f068402ea54c1271a42b91b0561f800eb43404b1252f95272fa0ca632804600e943104197f90c86410651bb00feb45055a86d89c16f08b09c449019d7e9d7290a812720f72292e800fd81f29ae50e815af07d1fa1a522d17262a951a07a61886415651b11b22315b13ee00600e943404fc41dd6ac29d94e010781f54f916d5b516f1705b7586980254c8c122800e953404f9c7ad7c08bc00094323057496cc3f721a015b04eddc8e94b053ce97210a8147f0ea2ba002a50ca015a94a2768432a040210c8815eaedc9439051e51e858579fa61d9241a76c94b054d8688ef56f468d6803290ca010d6996a3fa50c641166171014c4684cbd3b3a50c424123c1720032e4ca011eafe932190403fae5410feb878043fc34740c64328051ed1900e9432190419803a61141e8fe94a0523af236865e94b045846b08c15b450bc2b04be5252b11715771e70bf0feba6805d72e4e8136c0075326047882c0a8405a60e222013adafe98a054869b2e4e8100a6324042988420198762190454604ae0a76428049e8b9addba52c10a9 0x175a632a05d72e0e81da6e93b049990a8ed299724ec15bf33f5e11bf2f11e02f22ec00e911d7e61952415651b547c47d2e356356156657a57c66138380d32e33714029d94810f15ec98764390450a643280405ea57f5b45b55e275a642a055aa9b2e12816790d7642804037299015b72baecaf98b07193a4ec10fec6580401e84fa3283a2017f21d64cac14f83263a00002ea11c10ed00eb9300403ae4c8100e9831041a0ab48b8ab96d17c4e63e24ad4ad88bc7b843704611a21ef2ba0d8b81f58b15a7b7210e4156f07e4fc167337002ac60c41e2017e199cfc15b58a58ac2a96fe1da4cac10752301e05fd862931b066194c641fe93109048d000a484cb93a054d4290294298609984fa998d59d76232242c8a442b21a400d990dd0e85e118068e972e52810dc8428054f4801107f0a00a10a2eb832190423624361745ab17f1f70001d9508163a17863c36b417b4371d52015a80a61f45630a717c1362aa3272a22a10dc7408050dcfe98a055b403721981eba831907aea0c24137e748310a04df81d94c2010fe008530307a54c424100a853406ea3a56c103b72e4a41278245a58b05a98b8cf7a6190e4157a1e684b932a049e81b49ed7b83f71d201)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x12f714ce801d0c9813623376fa55086413350ca6428043a588838988000b70e6874910b0772bfa6c10b66220b7eba9109043718ca0142f63ca91a050d01d8c42011b41b50b92a40bb01aecb129104a826e74702256e95ed5a70bd67a6a92aa1a10b11a20b242c32c43232d67e3383613301a300fb12f53807f9398cb16bd7942c003721d810b062e32a5a50053ea4bb0685ac1fc4e332a9874219056a569c1ccdd0df4306a6e506d57163365a742a0400676651363260690ac5be3ff019c5b811a47f9b897996819cda88a8c5e8b945ec2331329505f04c4ce81b19dd0950ac032527e550864124c8d8dca63e42240067632967723cdcbec9b07b7248641787e19b0289aed1907e4ecdaf58b1784fb02c59b9acc369d520167c27d0a207400ec93304a8372fa56c1508c08c88ccc94b2fe98542190432d90a012a062fb64e93b04466c0cb5328041c52c002e14dc12a43ff6312a51f362737343d2a346b26003e54c86411d932d4e812f56303f4eb8f95b0401e72ff2f774a632a05d2994a8134990fc46663326532b91b0459dd32d4e81a6cb53a072a3a56c12ef5ea2fa0092603f726d64a832a05798d997a0be4be003733fa0a11a01a2a85c92b0469001d50981 0x12806a84716315ff6237613a453e6f26725363266706f01320a91390056a76305fe7603a30aa6714a266f4c03a96f700ba9130474625330e062427453b3a26226200a706e6391836a562e73e0e70a866f6116674a064ca83a04e80046b0c76328053e98ef73ae9e8163b34046966c46806226217d0bd01b9dcd89d10b93a518dce119fe6190e416e82fcdcae95b04826d0660076424041f550aa46c16652ac12c0dba548051f44918a14c681661a53b91b04dd193294e8100dccdf8dd8c0cdfd7f47291c8ba4e9db910d13951c49ebaf98b04037274dba3a05d328ca81a32b91b0405f710b8ce85af92fd972a0e81d7eba6a058c0000ba853051bc3d99fd8e41cc1d401350fadc8e93b05d32e0e8174c832a04b9400b4183ccda8523b6af6fe23c72042f0f46b166d08d919d8dbc585b883d83dcdac9e48fc9e03e09d83e43e802363c19d8c03dc02e9d9414684f86b312be953219044f83b84fcfe004204f15e22324f93605be0ab13d6be62f42c150ac580894280013b13c13d20ffd3c13cd7848c53e2ebfa628133e5bc2856fa13e5eaa76b84b071b6e128163f62bdcfba7a04007a6786271ff339dcfba6a0509109406a36f22306f44235b242c0e86a56611ac) (cond (Nat.blt j 14) 0x5e003955e58532eba62c1082ed0c41a01a4e9d1fcbfd0c8c8019c00b32dba481261395f70685f806743000032190c100c964304a9192084281864910b05000fedb504976f4d2fd2503fad92015703c88d400cb6430592884281baec98a057bbfb244241425ba2c91b05d36e8a81010a8480926c0dc8538072e3a56c10dba74804bb2e9f21ac13fe56b571ec8f95b04007f3c36e992010dd8108c3e436e14e012644210fa18b9d9e08e8fe80c65e93b054f83fb1920152fecbf98b04677c0eda748069d2e4ec10f65f0a6db93a06e9b24ec15f8440daec96a076bb2da810e552f00029d91c16ae3695340773f5cbaf98b072ea0864173018b8c43eb7713ec74db83a050e32e0c864133f017b875285ad5b233e53233c65db83a04074db93a05976e4e813e452e5aeedfc96a0548ff24c8641017c72f6e1a81edcba8904032e18810ff5730db8438055ccebc2951959cd1981b90d88a5ae8f24ec48c7e6190a412a23bb0c4210805bf11bcec80310c90132f2a64604fb4753b0dc4e93b051e00371d00113e12f07a092ac1812c4ee1bf58ccf802d88d4c8801306e56ee4a306264c87fae442413be4a86fb46b002b89f01d7e610864114447300c765204031d9501 0x42c92ea19324ec107d1a8015981ec0377686a1b7b718be8df9eec1ec698016d0076436052b401d9098143d4a11a53b559ed3261886413b710183c08de880777b71a20002a195815a40d8d1fbc047b47518b0744ab4a501fa4ff41982a769ba56c10674200ecba6805d9c037307017b0818357e642166c3fa3fe0b70a6011d92a11c03a3b254424110000fedc5041e062f5060c4aac3f51cd2950c4ea43951b4eb2e3255281cb9510907f25442410db954805a8c09864319066190ca41c986439043cdee82903f160db642804cfcfc03d001d9088116f37f0da742805df4780032e1541341d0c4201217f83cdee72d4c4241c95310904bb88bc0325954143b6fe56c164db53a043b590a016380ac6350ad01de06673edfc98a06176e4e810ed8548040076665106d17ccfa1dd1dd7f24c42416e666e0ed74280428c01e37abcb853090431c5010e1da918d0ec77a946cc953219045841ab2e3e56c112ea3256c10ecba78056c81b41b002a946606b27f0065765a40f15a50e80600730ff2594e41078181d80662bafc98a041e3b7ee9a815a400df49e41941984ed8d419c1bbfb6e464107101ef4657d56f37b166daec98a044e3b2594e410fda748041936bfb1a81)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x10fcba78043f2e9a01cb8e94b05a854e19fdabd3891c0369942013f56a4432910b056b1960842817ba12b3ba75da82a06a0b246c10018bc054320804f7256e97270fb6f069bad976a0e8146f00da84404991ece0ca442c10da4328075bb29281122ba4c93b0690b246c10dba42804000ecb950403b724410fb0eb4644792dafdbe4035d948167c865942b05ea19b5be96a480d643280435d0ca01762d6ec94a05fcff25086414f7ebfc98a054d7eb84a0404e94d3cc60084e8484e93c803259141d8ec94a069bb25281ba8c94b04d7c1b5df53e1d7610a810ea652804ded5b00061fdab1ba5db72528176da84a0486e97e5008432005cc90c5cb01827cba8319054a10c6814f3c94310904000b854505b972e108641c94321907253a4ec10af4e1061a1ef32e148641729065210804066b0e80a853280539c01d94d0127b6bd2f246f7be3e74a306194fa7b25042410a90018265b77f2cb9421905998bb4cfc182146c3e44a03e6cb941090403a57f90619c18685f15605fb5ad7b964186033261d0e41f987439061d254ec10076432050ac74aa7bc4b5105896c0032a14c10b67bf0731b30650750766220e20b93a24b5d7ec96a0589c6a83002947bc37f84bb 0x4ee4ef818ed3bb53856c4b04b2fc94109043b5eb436e50e01003852f19772528106a0700ed652805db403e25a9064996a818e772d062dc25744b90ac1e606e6f40019310b377b76077a77d00ed8740428c6d44d5d8429dcf804270fed988042f969818e3729062cdfa125dec261d0c6410087431071d3a4ec10076430043590c2010a64308052ac18705e325b9c029d8d4177300a743104598417116162165da84a055c9ffc026108410af07a060ec1ec1f002696f276906f7337287e60712ae842931b05ff01b4024c40c106e16d0018232a3283f69960113adafec7a049905e5bb4c0018f37f9061b1185eb9f4625e93f900a542406976e0a817e0b82c91b04297b724424146c063cd1a8295ebc00a10629477fb7a936b00da8740769fa52c10691310a7432807b25086415367221a8daecb7a0520018403b258c123707e6753018b01418f1065276062b9cedbfdcddcf5ed1bf84c6e9b252c17ea0d7650805ce1bfd9d50d09e84ed9690ca8165b69c014bd1d0684df93811ccc6ba3704ed673060ed194e143fb2da016a9b65c94b05ac05a836d94a016b02675b63e500ff44d59c9ab298b246c14767e35b475da62a04f88047a2d4a11b41805e8ddf2e3e52c1) (cond (Nat.blt j 18) 0x4cc59d002590c41006543704cdc1d50c20152d3332763fd063c8192f522063e4d9030668022f07e17f0061b818a57e21ea2257f6761768062ed0855cc7a001f41e453d6685720629018ba2a3005e088c4fc9643905ff46b0500ed864046a40086b9fac4061a407fa23264db93a0469807b90ecb65805ee43b5d4a010c895d91ee88a068d936e0e8101fa9cd5cf018af73e5671fe001bc5b47907e162e300ecb9107fae486411c192012810197b3207a90df9dcc9f957c4187e060b02a4183161f869b6e1281007f83e1ea819367a87bf7a6016e88b0032e1141122332d0c864106394401dc1e064abfb7252415ec7e21eb004813ea197252c17e00aeedbf94b047a17a4192665db43a04263c46b0dcd9cc078dcc800a674295ea40a75b92b052fdee43b004b0378061ad2c5d9dcec6e13cd0cb246c10a7edcf94b05db710e8177a7780003b724c14018ec0608403b2518100edc43046061a1fd8ba0ee01bc2e0fd43b69960108ba56983c13ac7e039ddc8281dcddd40a6db94a069b7252817b70b80018af3c3b6a1a0100eda7405bf9db45064f83710ca010e07a800c943705ec87aff250c6412f44be4b31642f5015f03987baa37252810e44ab434625070140733 0x75bb21281ecfa98a0401b21661ac7a26ab346d018a4064c818e02018bd43d062dd5fcf8578802a4c541943ca1b072a50c641062ca4d93b07b7284241061c402a440c1066b8b032e10c641b84ca3b056852e81877ca93219072a4c42413b53b6574001869066a0306187727a4ec13600e7170063d00062bc3610ca01062a019a3175852910b045f898ee0f246c166fa943109050c6a42c1063fc18330019a81a566b4765f326a56b56d56e103067cc0150c801067c1bd8063317d2a5060fc77e7067b806314722a41819ed7e47e6624060f8183f1a3ed94109055b8186c00dc946042ea50e01061932a50424106194063fa543219046dd89ae32952810a30619bb65442410ba95480403725581ca9510904037295410dca9680400659c5e252ea06814635f500a821105ed3b6e88641066f150ee8ac15fa00b9546046bc073e00cba81040372e981340cb93219076e7a4ec10e9320804192c06580dbdffd4b8dc14c14c72e4c42411c190c42011002e50d017ae435169065a179cf81e9c02e54d01066bc6917b803e1cb943190419b07fb00694ccc19605325773bc7a406590193e36a57e00595e89ac9e8de91e94cc13917c8ba869d7c4371d0a0116144182e1a3)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x10a0067e0285200f988fca7fc21be019fb068d419f765ba83a04182f3e77fa00cb76505bb41d018a90dcb74805b9003aa4cc172074ba93a060caa46c106d00bc02ea14e012e93ef062a1fd402f21c1a2c2296ef3e5a953219053e59d8bb4b98ba97b94ca442c1b8ca95a0418375ed2e06e417b5c6532a91b05b8992e94e816b626b00186b0608419ec062a419e86e13b95b0854910b05afcaf1d36e0a8117601dc818635a40e55f16b22673f733a5e64281c1932065a75faa5a8173dea9310906a13a4ec1065dd96ea12810639c372d96013af062800062b81a4eb819aa06394052b57e07506189a8401950c41658543a0418ffdbae94b0506a61f05eba94321904bdd3d02ea10e010f1b8ca94a047b068083ea32d4bb5b96615ba1a2155d41824064f03062f86f996ea52811e017753b72c00aac400ca913054e4772a205d40061b5ee5ee95a805702a87ff163064ddd76e0a8100186806594372dd601310caa46c165ba43a05d6e90e8116d4a2722531005ec1a351a90ba432804187700a843704d060e018f6061832a108641ea842190610aa46c1064a858818797fd068883faa1a01edba919055cc19b87a73bfaa44241fa9320904bcbea98a0610b286c17a5 0x41aa2064dc18f61ee0989dd8018617f57384c18a2077061c41d41aa6061b9da50fc1e9001cd041ef2e9067ebea4c42414458405b206bb98941931067e418fbfa9421904719781aa19940063ec1935062e7b7ea5e81069d418643401802ea10810dec13fc1ae9661067d019346a4fa9431904b003abf2a10e415a206ae00063a818f206b94aec1a76297edcd018357e972c061d82e995201101a7973c432481b40372a541ca8f95b041ab4001861fca653904197ea4c8641201cfb6fea6c1cbfa98a04da007201bb2b50ba642805a8c19e7fca643907f2a4c64100ca960043d84d55d2d9328ec106f141a6c062c4e068b8ffc1a66062b01b98ebea1082412bfedfa86a0593724e812b701cade32a060016a869403b64cc106b064c8a9caa10d5de0aa4dec1a62676dbae95b0418d7ac1a3f7a606185116a064b41925101a650608dca12f4af9b06580c9cac363b25681732e14824126b0b26fe066e872a76fd6f2011a018a7060b7617a4ec144181bf020af568064942c01a224650fe6240b14660018b00dbbcfcc6a99cc1a2267ab85ca3b042bd5983a006f87f96f074d852a064caa46c10ab932a21b05d3724e810e30eca96807fb288641932ca1b06e1728ac1) (cond (Nat.blt j 22) 0x1101b3a064c5dc6506e82c1ea9410905d9019bf01eb9dd85d2546e82c1ea9510905cec19bc001a7c06c8c18b95fb72e4e411a0341abd3c1a7d1c69019315b706bad58837194e015b87357ad06a91ab41b2b4ef6af6b006ca802e4c5417657a07ab00b951105d97b72d4641081b2f06498192876676976706c91eb807a573376d73876e06c8dcd81b22016ed30ee067bd68d6a835d90e01069f9cbf5fae5a8106c901a2906c8dd76e52817794a963b62806bfdfe41afe061d41afc06ca9e85da5cc9da8006c91fec1ae45ac06bdc1af8432cb1b0552c5d403ae4cc106ac773ae6281dceb97a056e41a6f5ba08b0c19e74b10019225a806af16a9c9d9fda85a88c014d96c50ca506c1209065c373ae52815e1edfb96a055d95f419ee0689dc8c1af5068f58c59d57f9fbc186b1f11597710e8106adc03b100ba933040114bee50c8641fb9321905de81af606be9dc5ce56c96c0016a5a306be418f07305a15a006bd5688000cb984040372e041065e50cd3885844f8197700ba8640419ffb6ea641061b4c16190c86417383aa0b50818f157706aac4915e5bd8196366e1e166f670671135019f02cf2a3e52c10b406b981869021a50ca81069dc90f9edcfa9b0447b8 0x46066841b3b4f406c8c1b7a141b61556e54ba53219042bc3f2a1a0147bcafb95a0405630668850019a472a0618018661a132a4e81a84cb3b041b7606ddc04ec7736e20dc854806ea4c424106dd6172a4e8106dcc1b7201f901af66b67efba93219064cae46c106289f95ae41925061d01aed07106dd1fb81b737e37ef74ca93a041b6e06dbc506bdc1b706bb12e6bc00b910306a0b2c6c1edcb1090407f1b95321905fbd8c4051506d85606198b4fb06ca0900b94370467ba6ac7e5061e9ef5ac8186c0649c18a50df8019fa4730fb061a03f018f600db740041b2a7e57ed4e3061943f840018ac7ba53b7b956a4a67e4061984a018640f9168063d18eea468163d4aa63e63f0fcea8f95b04036a67a069f43d819f5dcea96a041a2e7b3024cae86c106b9149c781b987528018c41b6d6a4069e2a53a4ec1067c373aa5e8106ac81a2a06bc250ee86c1942ba1b046d98f24c6e82c16e0522001c9ea40190c8410074321059f5a3c32ea5a0100ba984041b2dedcba19044850cae86c11419fb5ec6e80ff6e2069b16ed30c7643805d80186f1c1b3d121277060b18e58ed8f99c40371d481061bc1a3a060c4182fea8f94b040064e16f85c41af25e073d6b56b76b8))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1101bf606fd18bc1a23069841a6cedbfe9b07fa5952412396355b006df89841aa51f62ba068f81bb106980dcc03eb5e74bd06e913991b84060dcfb3fad90e4100eb960048d96958cd8c96b498c0726727063d01977066841b3f3fd03b6e4c641feb931904380a06fb4f8c1b7e241bb50f406f959b4340f6aa06f983ac413a06ae01aec3f006efc1af1060c5eb9c8c183c063c418340669c56b76b8b95310905a99a9403e876e06780197206bbc5722060e81b610ef19aa01be40e976dc93a041ab5066914841bbc7ab65dc93a054ec1b7ea63cb1b041860071064d9ed1a840060ad48c8e4fc43ae4cb2c6c106efc588022e23106cec8dc0568068bc206eb08c08d48c4006eed98c4208c000093215055ed5e9ce40931cb0b07ee4c42410679c1bb7361017cdde1cd40fb943190650f2c6c106ecccf4006ca29d7652c1069a4186706d881a6e0a75208043728337799a40067fcca018a206d801a6c06ac1ac82ea4cac42c172645c101baa00eda64041ab0a6dc84a05c99994000da87605ff81ab466306ad46a418b9ecfb98a040ba94319041a67ba94219047e9a80c72556700e894c0187306cf4d6e37744785357ef5ff72407f06bed5981aa706e881ba1 0x12b301c901c603b45e5777070fb261d9241678f98764904031d9141579068c01a31065841a32068cc9b01bf2068dc206aec1aa006ae88c0e1ac22e5f406988f88aa818e123f259e41a6b06aacdf07e81a6d06fa88a89940066f819a62a22a3557c0406f997d41aec06bb41aa57b4064881bab06a981a69cb84209041c3106a9c233006fe1fd8ee874763aa070bc006e881aa023c0629ca9d1d4e000250c801ed93219059e19e59e8406990207b2a4281a7d2cc06ab0d008e01aec06fcc1ae706a801aa2064c4ed5287b250c641003f5d9601365069f0e941a2077862d06ba41b2d0c006ddc1bfe066d04c8006fe41a3169b2a5309f8306abc7af6ebfa6c16710019b1065e49d49d88670671672181b325b233967d3312b6b84ec3b041a74ec93109040324c4c106a87fb0c4241001b79069d003f69d01064919dd1d0a33636e0003a58d412f900be88a0cc8036e1101a7db84a0436d0ca0106c981bf9069b41a6fcba91090610ea46c106990dc1187b24c8641d6ecb4a0419eeb43c91b041a2e46a00fb519049c1a7b141a2c32f0699818f32eeedfb97a07a619424106e97b7fa62810fe63b1c3e848019fa00b0f906df81be1067e40372e18100dcb76040372d981) (cond (Nat.blt j 26) 0x4bc01aec06bb8bd000709c68c1c41c6a06a882ac2b02b41be9063478626065a51e99d95b01c3306206890ba01bea51ee1ee418f10669a61d50a4106fdc18e87bc068a01977068c90e01bf063500ea93205b841c765e500fea9505b872ffa62810c1fd41c843d3dda5da01a2e3b34be06ba81a354fb068d12ec1a26dafcb6a0404e74b7065ddb981830068ed3e41a24061f03fa9d201068c69fb25681070bf254c8241001e4e00c9535050d88063bc1bf2070b01bee6320689d520c4281075310804eab5ff2da81ecb8319043f5d520175db83a0404e706fa95d12fd3852801a2d0018b35ab4685f8062c8183753b6e27e706ef81c6546a1c27f246c069913b01bfe06aed6dc183e06f98662a729070911fd1f40081a63069acb981881ab406a941b3206da41aa64e94ae06ae81a25068b01b7f6e5060dc18224ac6bc5fa6af001bfc4245b562162906f91abdac0453c63c46c4beb8ec95a0418003fb254106a88e800066d01be57a806b4a5000260c84106fc97e19d4ae818ec37f0da7528041bfccb83109041a60066c020698c1a3b06fd56b81bbd7a406f85285a00af41a23641ab1069e819f5bac932a0418320dcb6280402e98801001abf486c1a897e01bb7 0x1072d49e5ba4032dd08100193717e064d9b9dcc819610678ca941cc07b4073c1cd0182706fefaa50864106dcc6941bad070d8007191cb82ea4ca0106dc4a88cfcce81cedea94319041bf7003f81a41cb31aa072d45f85f46901c75073acce01b721a206ea800ee7e23bd0690fd00b94310402e4c4c100dba95041b65065072bc032e59011ededcb43907b72cc64100cb860043085681c39335001c691ba1bb13701e94190c8201073810d1995fdc1cbe06aa9be44c81ab506ad81aae502a7ae4c864100b9323047884abb65086410feb968046d06d7facc8641162070883da50b2c6c106de5ec01cab072b32bae628114c98eb4f94229dac343e06dbc1b6906da91070a01caf002981b2142a12306db81bb26f9843cb1b044126725a7dc84a042b802c3e6a1324ec1110983fc1bae67000ec932044881a41ca8181baf169772128100691db72128143343406eaf213acec1369072903fb21a0106407291bbc3d80066070dd8f58f01b3d06cf81af675ca94a04196006fec1ca212e50c4241eb93109043b86885f41c7f12432b00bdbae50c641071e41c7d071e8183d42c062ff2a10c641071ed4a10c281063fe50ec42c1a83cb1b044ac02ec2ef0bf070b41ca3)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x436e4ca0106eb05aca88db5bd81b3a065e4eb09e0c80012710182207f074f81875777071a41bf7070ca9421905d33300ea96204de9d33b26206db0aeddf42a83c8006ef1afc1a2272f625073b1fcc02ea5581060096841ab02686ee77b77c0018312a86ed77a77b0c197d532064841c65004320004cf0195837664cb8cdc1b682b70ee0a600186d066981a3b065f8187206ba130ba310804f00c986104833900a932304185337254a883faa5a013292e7085320807b728c64106d87fa8c864106680ccc39b617a8ec12a73e9001aa7070e8ad199436d902010dcb64804f1ba572b6ca93a06dfb25a81eca9109044a8acc1aa500032a18014e600ca9640449cca81c3206a995b81cbb114d000032100043070c01aa4195b1fb938d48c3e2dbb2568100c98f932a10b04cfedf2a5a8126e2f62ff072d41b3027f2b006e00a941a7f2a30feb74805fa01a7bb7ec86a05fa1bb3b3fa6281065cd9cc1a780019f16a4067fc193f060c40cbdb87a041b79067a16b0c0e22802d90c41072a44071e82064f0182e0c19fc067b804f0064e81c231a8100060b01965067e8193d060c81aa7068946001b79ea93219041a6d070816e93b4036d910106888193717d06589cd0193a 0x14e0064841cf856e7b20648c19242c1c29245e181bc2762742b4067ac98dee51d002e5044127606e8decc9dc1d3d068802075f81da02a200206dec3066ec1938001da37ff276075ec19f2001b7906dec19b9066e81a230ea9438043a41d79126feb41090419fa375a85eb4b04023e075ac27b126500abc2d82cc00759c1b7f1a8182ccf481a66074c0fc5eb0028c40c13a33332b0074ccef01fcdd018c1b7806e37d06eb8a90bd4e84dddce81cf506e8c03fa59016e53740fe6528041d2b65ec84a04025ea81b75b8c943a041d2e063e1e9ae3254e81181bf506fd83064b56cc1d6e46106db01d75066d15ad5a81bee0db9538040a8b953a06a2e50e8156652a066c019a8075c41b68015814981d700669c1b6700a842a4022e0dba968048b829003b6e94136a00a93130402a50441edba419049061910fcaecde81b6706698cd9df01b6232d323075b02881b790eb93280477ad7ae0c6bcee0db81bb113e13f00ca313045801bbf001f8d99733f3a706afea4319041b78b85ea4b043f41cf476ec94a04dc0d88d98d9406fc3b207a3673627a133b3a306488ca41bb4073c8dbcdb4d94d84d90000feda5041ab9fea931904aa873a0268fedca1906e4f286c1) (cond (Nat.blt j 30) 0x41d6e0f000ba936041be81f10ab00bc81a292a2063fd9ece9862ee430101be23f54003b6608100ed96205de4bac05703a2060a8e908060ad48cfa0ba8ea0594182517a166a8ec94a04ed40074fd9d49f0a841dac0608c9d610ae86c12a577537f0609c186c0608c1cec0609018ea060eee3aa528106bbc19e01622a706ac81dbd7f106bc0e85fc9d7210a814f6062e81aab001b4ba41a2027927a063d99c8b56a2e137c06090186953a00e9645041824101d3a1ac1f02a80ff07590ad4ad8186e074901c7c2ae2af066941837076d419bd432cb0b0610b2c2c12b600b84b881c3a37a4f92e042300fdcb405fe9db46a9bb003b6e5c17fa070d803fb65417fab8ec94a046dc5b01be64eb06dcc1ba5535072d419b60749568c1dac076cd1953b13a836d94e01001baf060d41d697e006c9c1837066d01a2c0748c192c5797bd064b8192f181d7c06ed06f46fc032ea4413fc0d2981da93e1070c4206e9c1ba9567563001daf076c15e805f82bb06c981c2f0768c25687f27657f3001ba406e990f00070bc5f89a49ebae4c8241932b50b064cad06c13fa7b7074cc19b2181af407688ab81da4005901d21074d5d921e4c8281068b818e1070e81c3b06fcc39d94a01 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000008f04000027c100000bf04000033c100000df0400003bc100987650661ee5ac10db87080436e1ca010db87380436e1d2010db87580402e61c4100db87204036e1d0198db87a043f6e1e0100a87650402a619810db86080436e186010db86280436e18e010db86480436e1960100db86204036e19010098725040261cd419873219040261d0c10098745040261d5410db76580402a61c41009863106618c86410098641040261944100d98610436d8ca01069ae1a48428122a06138aa01f0aa402ea598100dba870432f80ff)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1675 : CC8.value h 1675 = h 6 8 11 := CC8.value_turn h 6 8 11
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v3567]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1674]
      cases h 6 8 10 <;> cases h 6 8 11 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1675]
      cases h 6 8 10 <;> cases h 6 8 11 <;> decide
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
