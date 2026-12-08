import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,false)]]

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
  (cond (Nat.blt j 33) (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10b80ba3cb64d00010c840100742110401d084c1007431504261d060100a874506a10c8241a8421090419d83430730ad0af0b11ae72a1a813c300706d0edcb980656e9ce8130372a1a010dca768042af29cc8241075077001ef2e54c241dca7209043b6e56011000640edb968041d2e772a281fedca09043b72d6010edcb68072d95024138f0eb965805046e7b7228107906adc8720905046d721ce81003fb6a2010fedb98042883fb6da01eda7209076e610241b9da76a076d9502410b652180596610a810fb9658042e594e010b96518041dc1a9b0790b5321806a1cc8241078036e7aa2c1fedba090436e5da0114032e6141581abb29c824106bdbeca8a0400dcb95804372e5a01b96540904259486016c254c860195b743a0656e10e81ecb740907b6dd02410620db876805d6f67b2e281b865409043fb65601098651806576dce81657321a072dcc8241032e610241cb9740906e729da810db96480436e5960100965410596610e81cb9540904194c86010db9538054e5d0a8101d94c8241a7532090426194e0186ba75a06a19502410dcb868076faa1a81cb872090436d94e010db87580596e10a81edb8409040b9fed8a043fb6d601ed8720906d761ce81 0x1652970b04325c860106213a0f70f80fb0e40fd1620fa16eed9fa8b0530ed96580658b282c140037258810e2fedc97904000cba05041940872ba0b05952e82c11610eb543ec50f30f500db964044be5cae82c106a659721a0400b50b61c656e63282c10dc87580594a602c15839c2d44c6d4f282c10e8002c82bc2cc712f0e7181b41bc28c00fedcb8044ec2e3727aa2c10dc97680440c4ac38c02d50d0106806d07e002fc1c81941ec1bc1f41c00972ca0b06e5f282c10b9721804000b9764065cee82c10973218042e8706b872ca0b06e5b282c10dc8738040372e481074edcfa8b042a400bb0ba0f10bd953ba0b06552e82c10bf143e019d0a1d068106c06a00032e80410620954218042d508601482bc2c02c4f0b82c2da56e9d28195ba84a0560655c2cd80b742180586402dd91810965318042fbb6d902410bb0db6518043c996e10e81cb842090407f2e590241a8642090425908601002a42f82ed9661d281097421804a00d0a60640b70650611019819c1a2d729d281b5ca84a0419c55061c824a0780bb001b03b81b81bed769d281b5da84a041c29d0c824140261d0e01a874209054dd08681657421a042d94c60106f0b200206306406606800c07c0b6) (cond (Nat.blt j 3) 0x1a852109046e98eca7509058ee14a811720dcb638041c81ced97292c107e0db65280773faa281dbea76a07fa9c824103b6fea2c11ac1bb0b80002a1d80176a321a04029d94c15155b2e8c824100a86570551e661a6c7aea14c8241741fe5ae14e81ecba40907f2e90241edba40904032e90c1edb8549043fb2e60196dba3a07fb2902411abd9eca8a047983fb65a01edfcb8a07fb6d02417e1d76d2c101400a7655069d8c8241a76530904258c86010d6321804398c86011b0cb96309076e58c241963b40b0402594d0163dcb0a0403994d011af12513b965ba4b04032d004165edb4a04184036e904133fb6902413403b6a1012c031c104845f42ac3f84d3b72902410ab875ca4b04d0048bf29c8241a72c40b043b72a20112312eedfca8a07fb7102410ed8768061d7712c10130c3c43e32e59524116116017b185f4013c07e0f112707f0dc8768041e83f03c83cf29d4424196ba75a044f2a19482411651781671760f113c0ee00019500c1a76540906dd950241007540306a1d5024100854030436e9da010dcb76804261d460109875380401d484413d24c5cc3f430700b400ca705041a84fd806d0e00f606e002e588601009620504d009720504025cc141 0x12792342362ab270238004f83b65da0132e63292c1086847fc4905f401ff2200a6089ec8cc5c86ec7b89d48888c888c9b08908d08940230343ad94e012c03ae5901403c25d7692c1965da4b043b658e01639752a058e610a8107516b12900037290c10b20e92c92800a30a50b80b90ba0a70b63218042f09ac02d94d010a60e126f12434c1f365edc4a041e2db214e8100dca4107f72902410e2b9eda8a043fae5a0100fecb407aff72281fec8509047b83b21da01002f85a02fc3ac01361f00bd00dcb62041b00347ec8807f44a88e03f6e5a01cb97209072e5cc24117912913d1a31711f665b873a048e050b707d00dca84076ffb22810e2ec87209040b97ca4b06e57292c1234233004cc1f003b72d0106600ba7600439839c1be5d6e92c10a6062087c08a08e47c47f47c801f30fdcb9804ea875309043903987d1949d02c1008740104722d1f300954340656e90e8113913aea43209045b85f47c47c87cc7d36e3a92c11f423022e1f5b865209047d87dc7e07e47e80229139865ba4b042c48ac8b08b48b87c596e1d28165ba84a048bc5a88b85ac5e000076531042e02e9d4e0107200a875506a1d48241875ba4b041a401d9484109752180479d8c9d42c1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x107707a00abfb6e8c2410b42b32b00ba32180419018c194014a882fc6909f86944b4594ad839032b300db95204b98af8abc4c801fd1fe0e52332620e62b62b70e72b82b92ba2f62f42bb0e82bd2be2bf2e02e10071ec086843f841752651a30ac16b2680048481232b2965ba3b0402a91712f22b019949cc2c12e00ae2681ea26c2a326995b873a0407caacbb4180bbcacc3e49a49a89981ac19403b728c1a76520905d9690ec126a278ca43209043bc060018c81410065303044b01cc3d8c86012bc13107300f653404025950c118254a845e0b8d65d92e52a9683bc8fc9808f01841bdb0058c4c459e5aea16812330f7ba4c40b04af03cc4f45c43d04fee17712c113d2a50fe2e10197fb5281ed4320904313d12bb96d43b043c03cc98c3d43c83dc5a43e03a83e43b03d80309e05bcae8e40af00214c04127fcb9830904260c860100a832104526c27107226eeca3209058a5cc281b97ca3b04022e06c22f0001d8c04113707700b9867049b4590abf2e7aa2c1cb98549058a550281629850a04ab49c43ae1da01066226227223583b29da011c5e0ac818c5e43fc0372d481179225d7292c1108e15965ca4b0530dc963804d382885e04d8027f2371761bf1f2 0x41f058c2a8ca860985318042bc6f03994860133637f137b65c43b07710c824101d94c4241531720b044c41906a72e5d524112c0eb976806e7b2a281009b8ca0ea3b729524100edca5044e2db294e81eda87290460eab6da85a0614a902c13c26148601005321204000b653604c8f6d4c424107a000290c141761a40b060ca902c1875a43b047f42e41d4c8601edba5490662e94e81532a40b0402ba1ebb96ca4b046d42847008dcbc099cb96e5b28ec106400536836600ba860044edb17a17c06532c1f3cba4329045ce19690ec117433a1af17e0a21a100ca25ae1ce810682f517823c12b1b0009753405ce5942812ff531730b0419000076201072e9882410087205072a1c8241da8720907aa1c8241fa8720904029c8141cba7209061ca8c2c1872a40b0517654319069d950e41a875439040150c5c12761bc1be508d55261ce812e12f92f7a86543906e1950e4127f0eda86804ca8cb0bc0327a1ac2e74e552e8ec100b986f4ae90654983b04a8ee6328ec1b98da3b07b728c241feda309047c80054321805d90c8241098643804021950415c014c4141005320504014c84012f22bc0eb247a8a88a94606d2b91b02fb2fd2e100dba840422a2323277073170) (cond (Nat.blt j 7) 0x13be3bf0002619401079004dc010c84810a10c412a3ea49088cf9080fa0dc4db41c41a40144d4280f8c02e595811660b9541804021cc04112617b3e612c3fe3e401950c824106416401f42c42612f7018c6b4014840410eca868041f2a194424100cacea4ab8c9c00073201041f18c9c82c1098730804c882dcc8601654732b0591cc86813f01b100a873504261906013ec3b412533917636f3003fb7141fecb73904937437d0dca96807ea1952413b637a0db9618065a8c86812b716a22d17bfca3209065f6e8e81edbfcab0400643ef10506a00dd8ddc03b72c811be2713722450f610fb40194c98100532030419803940650001950d410e330261d4a0100752030400043203042d5082010ecb54ca3b042f56dca3209049e82d944201874a32b0545d0828100d8d23663870e6074321804210c86010b90beda87439076e610e410be0b93710e0842a30b04032e3b598edc4a044fee63692c16772908241230b98c43b0619690ac10b2125da832090400b652080439948201cb654390501650b6440fedca4907fb728e411330ae3a80ad3210b30003b2a101485a44d4594cd43ad946011661b61620001cc80c1007520104aa0261d4201da8754907ea1d52411a6 0x5284fd402dd4d01466421532720b050852a92a0017c17d0929518d1a08bd2ec8ac03e83fe3f23ff4a64a80be0a41b0006320304019480c123c131465467273010890ac2c11990a8036e58810b14a00b22eb0762eaea86549047e07e8e9c3fc01cc81414ad471267005e42883f429029d1d82a02a50f04ec6b4f847d07f802a1d0c13f61f20ee060edc983904180de40372a40147e0feda980470043205050ca902c10ff43ca40a0659690ec100dca450428c01a00bc0bd0a43218041a85c6a5950e41c96543907b69d0e41cb98439040290c1c132a07c0fdc9680403729cc15c028c814175a321a07f7290e410b50ae00ca752065f29028109742080431d082010ab236fdc7439042a036e5c201b6dc75a07b6e60e413f600f13b0640bf06606806943806a06b4360ba651804ff43f05b8e886d46fcee06d02c059802614d01532830b0518033bd0dca408044f44986805a00dca6549042c81f4f94f988b81fc9d41e4f880329d801842a40b043b71da010c280e0a209842180400bc43c742a040371d1410151251271281294601b14241b526a3ba3bb50ef4ef90653721b050e058c214c86013efcb9853906d72a0e811828842c1b8cb0dd423ec3bc4263bd3ee))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4028c80c10094a500dca80052ec52342350b0078092f844bc1ed4e037a378006984b13fcde53f47a802590d01014cd3dc8e13b08e93ac8ed4889f4dd47acddc02212255214fa0774fc0dca858052961529cec1007d6a1f0cac100ca87505412317eedc320904eec49001d4c0c14240a73218044913d2e5f70ec11250965308053c0025944814ad472a194e410db9518049b436ea1a01ba7dc3b04ce262e90e810c8803af2e550e41426001a88d82e9d0e0100ca74504026d00ba966052e002e5d8014f93a8447872a1d52410f016b1290f23f34e40075321043d6a1f10ec14a84edca83209050b08fd18aa1f292c1ca87439044bc025d0d0146022aec4320907f10c824116b4e506f98da43a06a5f712c1965dc4b07663b12c10eda96807b6bf12c132800032a614107d3b77c71e81241250b30f81ba06e0a7378091f12d12c86f50f02f0cf85006ed9661ce810b400b96540404763fb1be431ea87439046f87808bc48c3f01c83f4aa03ed1ec8c91e400b31e30f6787902e990e010b9643805d950824100a4201040290c0411e000a6541052c0029c81c122f386e3b729ca4113e3301b500cba71044fedd7292c1238222008320304021c81c1144a50c9c82c10b0 0x42e403af3aa5b93ab5bb3ac57f006c08ac6c4490f00a7302052c968cff53dd6842994914965ee10e81203659460142196dcb4a04e616d0436697ca43a06e1f292c13a45783a5014965b72928126e2e800ff8f9c9b0f98f904b8fa5698faca3ec30cb8f1b643d3e03be009f469888469c6a12a429c6a86ad5e8fd0cec6b21e950a811ac57723e2b02f70b832180660e902c17941bf1271280074201041c263290e8100cba45072d0c8241295f84fd4c9d02c123c0087536044f0029d4d0196ba53a07b6615241cba7549048d4c808bc2806a02618420186a321a04ec0023c865b43b041f13c55f418b72bf92c1b87c43b07f90c8241560db8e43b0402780fa16326ab965439049b03f91f909c1cc259442010754ea1200dc95180401504081edba439042ea5729d281741a30b042e9086014bc00a4205046a06a40eca87290418b2a1952410770feca98041abfb0c82413f6dbb0ec1dbaec3b049a11dd952e8ec1013fcf9ee721da811e4009865607b721ca41098541804e2311b513b43d13e52e3a800a973504025d4d81b97c43b054a5b931a40b040254c4c12634fd15c4ad4945d395b088f44a1f464002e41b25ae90e81dbaec4b04017f865a32b04029081c1) (cond (Nat.blt j 11) 0x51c919c00f907400bd4bdd0d90d57c12e18b10e51b98a90ed1c2196e8ec162047536800ca09947cc8e172fa0b26234b74b8617a4314c86010e62025f35f12fc0d5dcfbd791a016e89e57ccbe971f460ce58a002fa655e55d56e54915dc8857c403b6e501fedc539049c54a83fc800dc9500655328ec100ba372a1ca410f42721f81fb5eb46552606b0fbfed9639042ea546010ed9518072a550e41954dc3b043b72a6010f00139c2cd6d4032ea5c14f600dcb9404f895f939c1a442be0aa0eb0ff1ee2691ef0ac4a7532730b05784e882b17b16d96fc2b43c94903d0fb50b02b8032a11413e50ae32c2f40102f32301be223b76543904b901f17b52852880261d5015b20b0116ed6f56949916f8c92152dcec15f20dcb8580402e32e4654873b043b15857b5687b6e9ca411e71e85b800cb735053c81d93d53d0b8c032e8c413fb2f300dca3505d28c86810bf534b87c32b048816b4887b6e10e412260b842180401b52e51f81602e61261282e734ac455e15bb1f11b72a81351360065201050a40299490127dcba65490405bb5a13b04ea52e5a31d6a96b15d0029cc8412f23f05e100b872305d96e8ec1edb7209051ad6a7b2dc82415a65a25a40022773f1278 0x12a167318efca946c99c46cc6e0c884f0fc6a1f712c137d1b81bd006f81d5627d2f827e0074203047c05c89f95fc31cc860166f4e90087424058fd6842b57d06c4031d0d0166b1705ee07e57200c7541057b8ffffb71524197c843a065f72d28197dc53a07fb7212410f54fe119c92532c40b044ed3de5d7712c102596d0ec10096531054c85c83981ed7d0b8d0cb282c187ca43a0657710e81fa4320907b73e92c100cdcce4ce8ceccf0cf4cfd93844f15e00fb0c02194d4132d58e9d2d4c9c4f806654ba16927b4b44e34b2018a96fd5b498d3c1787f21c824100a8653042ac43a3329662278370b953209048f4e8c6ed2c002594d813a802197292c165dca4a07b7f21a810ed65180400065216058b97d865b42385b6865a21b048d939f2e884241149b6596e8ac1765ba2b044e57fc842e2405f63b15ad63f2322fd0053101052882614c201a8632090402194dc1018898d58918cd7b01e97e51a50a01f03b6dda01097c18e4da8bdd6c51f56d11ed6c18a005f35a83695a953f22c00db871056ad5d16a95d595d0c68136b87dca4a07290c424100fe7b7f72e81fedc989054802885cc52fa2fc193a90e97e4026194814bc765a31b053a51c72e8c4241)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4373206e06f070071019c01d81dc01e36656f84c794a1c9941f82cd9e90bf29084241fc42109049b6a1ff12c165da42a07b7ea1a810f0019f932fb7f29a810ee1995370ac1101f8000ba876041e41e81b01ec1f19e81f5d07082c10ea65dc74a04067d5c03b729015aba65c74b0729950a413ff2241b357463500da87304014840011b33a4fed872904258c42012180d9c05dc74109055001a01f59937108424100261d020166b17606609542080589c0b9ea86a06e7b61a81a87ed2b0618f486c1fed2109040653720b04e5771f21a15976196890edca68069971cec1ca653290771cc4241095320806e7b71e81baedc7a05988300720a359a03ae54601b9da86a06e7b69a81feda8290406a663bfedc72907fb70ca41fedc4290699770ec1105c17f25ae1d681b87dc4b0400053100045b945cc8281ca8732904261cc601ca7310904763067e653742b072a1d0a416275fbca74109050c5c82c15e2095431804000dba7106e9f70ac1feda72907fb70824100eda6405cc7082c106e65dc73a04000321040400c84181a8721090401d88441654721b046c168c02ea58810b20a227a3aa2bd2253ab1eb3ac14dc45f85fca84bf0612032c740a040329d1c1 0x172a0660b10780e70b20791620ec0fc0feb958053c81a1ebe5ae90a814c3658820101cbdc8dcb1b96ba74a05bdc0190c841cb963290524ec0db9508043f6e56017a70096502076ffb2a81657210a07fb21ca411c36590e010d963180590dc86c1631720b04150c42010367aa1a81d9ec86a06a1fb0ac11bfb084241003901bc1c019c40542108041c401e20f973506d865c21b072194ca4106e28021bab29d0ca4115ac86faebfb5e81730ed7432906e575d2c1003b95d43b4254c420100ac03a43a1b982cc14c8420106c4c1b52d61ee90a81b87ec4b07aebf12c10feb86804033306166c23b28d8457251b2089e48a09ec8a8345bc038dcf838805eb2fb439002f0014c40810bc0be0bd002bae7729a813fea65c43b043fb69a01edc432905b01daf29d4ca41343db96549057ddbe869c01fc5bd67e73106c1fe3ef06e18527e0b70706b30a66fb10842416f8a87ec4b048d9dc196e90a8167d01ae430b4006842e1bd0f30e001b196e9d281c865429041899e09dbeca6a05bc0000b96570402e5954196b653a05aa02d94c20123f3e1537210a04981f077b9dc86a06a1f70ac1863c21b07b708424100d9449c3b6e1a01066481d41de997712c10c8dc02594c81) (cond (Nat.blt j 15) 0x10bf0beec7310904296e1b1cec1ec86329042998c8086ba74a07b2190a410a362f0168d8a76432905e7d5b548c1841e803bf22a7a19728ac1b87ca2b06e5b28ac1060b42901f82dbfa884241c87ea2b040008764604eec0321d0c1254812a2a194ca41221865a41b054d42fc028840c100a4107054faa190ca410d5a4f060999e90453d61d328ac10a477f0ab51701ee03edac47d400650dc8658056060a94a9d96902c156f765a42b069d94ca41765a21b054d42d3b688424119ec6e761da816a9874da2b047775b9dc76a049dc7ea4b04053b0727f866ceca432907b2884241765ca4b053909ee19328ac17600d9642805fc3a9084241fa421090767b1da81c87ea4b07b1fe92c15e700dade854c019dfb5987b29d0a41ca7e42b0729fb12c1eca721905d8c19bf90842410b0ca7fe4b06e1f10ac1dbfca8a05f880ca8721904abaa1f10ac12ef13bca76549053b03ae9da016a54f744261942010ba865805b14336d13b7380a60f517077cda7ec4b05e81df148177bd2000f573326a06b0964208051032a190a41413cb2a18ca41642618c60169900d94be84cdcc02dc1f82e01fcad21ae90a812036e19601236ffaa281d9ea76a07a9ff12c1009f052f412d12c 0x179f060061247d0183268da72e9d024116d681841bc1884805f418c192a5b712c11b346b23c0fdba88042062e019019458019819c1a01a4095da74a06576dd281da7ec2b0418c4f00462348bc182d1fa385eea1b712c1381870783d818b295da73a04000b97570402e615c1062886806842e5502010dcb75804bd4dfd4b0e841946d90af2e9c8641ba7c42b072e9cca41cb87329050996cd6fda25b0ea125190df2e1d0a4106087b710864116e1fbba7ec4b04036e61414179c18a40018267fa0098744041822cb743290430038ced84ac00e6008642405fa802a19141a86c74b072a10ca4100c743304f0984318044f003b21d41743c21b06e5b712c15b90f0061db67aea281ba7ec2b043f367fb2281dbfec7a043f65960196db74a0407f63730608e1969cec1060b0182d5b1062edb872904186d1a67e40ba6e12fb47b1d0ca41b96c74b06e1b1d2c10b05a30e10ebcb86329043b02cc3ac00a57ef36c06099c1a12f609ff04fd6d0f98187057006a57f0fe5005aa0e00e100db9540418660e10db540805ae4357c083ec38819c1f4186d007c1206310056b54ba73a04186a100765432904c061a01d3b29cca41feca7290403b29d410a20ba7318042cc55750bd)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x17b195d874a04193c0000c840010432108047bc01c840010f91f413a2b40987108046e90ac021d08412ea00a871304cc801084001204ac5d86c76a1c86414d50a9063c5fe3b69c8641063d418f1062853ba2b04de92064b81923169064e418bd7345835155c9ac5dda319a9b13e771130fea721905dbc01244be184ac4a86e487e929db99fea742905db80070463062e018b4065901863063b0c062c429ea1d0ca41ea8742906a1d086410649c01d90c41065846cc19084201edb842905108ad54881906ed50648575800087211047edb8219049654b82b04b280061e4284dea87219072e1c864100a721104193795b874a05cb25ae1d281edca219042550c2010dcb65804582d9328ac1643720b0436d90e0100a901877437210a05217f0984308041835954ba2b0610e886c1edba21904000cba80044b44b8032a1cc13fb42e26700cb877049ed3a0f884b4cd10fd5f070ae3468c5ab2a14ca4112e0dba858043aea16010fba858072e19524117600150c82010643208057c0cc025504201127641720b072a190e414f80028871227a60fba768045b802e1d90100ba8620449418448ea1b292c15c8e418372241be60695b905d2e57712c13ba061ec01e54dc122 0x519c7f0193b00eca4504aa0072b76e060cc19731e0066fc197e95dca4a0419b02bf066ec1938138007f54ed3e418a2065c4197c0819af066e84dc7e019372be2a52744bb007c45f8ce0196632300b944c84cc4a402f3064c44e51a09b42f50d17ecba72904032e9cc100cba75044bf2e9d0e4153413600a8733045a2a772a281065a0372a0e014bc00987340559019713fe1660fb1ff183066c818261751760608c59ee571d2c10066a420cbc8c499096e995db83a0459ae0f086c11630f80019ab0fecb880419ac95dba4a043dd9ff6dfb0ac185a431a048c4ca08f4260c420195dba3a0402a0c4c1ba3c21b040063908cc029d0d41ea7432904029d0cc1da743290403aa1d416730feda7805d96e92c1eda4329041862b95da4b043ec032dc8c1064e44b991a477777d5c372e12013e2066c0a85b731a0443703210ee8ac11bd0ff864ba2b047ddabc0178743a21b0616e88681060e07dbb6e88241731a20b040edb732907b2dcca410ba065b0196e005e1d0f28ac11a5771d28196dc74a04196a0fa065a367faa281cb7ea2b044e80dc7ea2b0773fa9e81137004d0516fb8ca76a0459807b6dbeca7a0419610ad006b4036e18813360fed868045a763b29e81) (cond (Nat.blt j 19) 0x61690868165a0648dedbaec2b04180b9690f086c100010840c133b0792f13b41616e9ce81063fa9cf106c1536fec41090401ad1ae2fe1a627a00f3b1066bcdf03081e87e01f42a8007d0c07a123423672726223e0b72018f9143068c41a35068cc04418f7066f818f8208f6dcf28ac1101a33068c41a2fcb7e42b072dfa92c126823e4eb1c0db7e42b076dfa92c126523b4e810000a4213042e2df290a81dbae42b0539098405a1d2e8ac1cba742907b6dd0a413fc227874a21b04fe802e9d8810639c99018e8edba429042c195d04281ecb74290616e90e8185ba41a04186e067ed000a410307fb284241067ecabd95cc4281b73ca1b0419fb01e7037ff067c07e8dd2dd94ca411ee0b5067fde985c418bd26414192d066d806003b729c15419f200b8762044d818ba0819b3064a81e819fc0797620100be00a7421043a03b0d067e8197e7f5edca4290471fcedca20904f9c3fc02e19481067a43d8a8c9c50c6882c1238b6ca43a061b290e81187ac182c060ac2fc01c79c19e496b743a0596dd0e810628c9f418660f0060a09aed8f28ac10bb0db6318041827007a07a4cb47c419bfb74ca2b040360064f8cac196a72e0084325061ce90ac1066f07c5fb0013b 0x4032e8cc1069ccb00a8747042068a9c983cc1ab00f017e0e21438cd9ccd43004c05001a284b522b1a7a843109041aad06ba03986a83a838419f70e31b70e4001a39081a264b306aa08a43ac1aac0c6a46f81aa90037bd7e51a31b127e227fca2109042f909c4e84f4cc001e933f1ea0065433053d95f031b206b8d55805e5067a8de079ccf46c47a13d4fea8732905406b8407478c7901d0c8201094320805ebb9d950e417ae7b14ec09854080420698c19ba068e01aac622036e79dac1449087e93b96b06e0006784dbc6f8025500811a71be0db940805ad652e9ce812c9821b29d28106a96db29d28127b061fc7062ec18bcfea73290400e5eca743904193e068941aa133b728ca41061ede9d5a46d45fc6dad9328ec16ad0db64180619328ec1ea864390418b4273fea74390418b2003b2a16010698c182057b2beca75439047a036e9d601edba32905df6192e8ec11aa6a31ab008b4ca1580261442014680b22605fa067bc5811bc1d0372e0a010f24b30dcb878041a3900dcb82043f72e201a9dcb8a0402e1c84100b87410402ea14810fedb88057d0e7ae062d83fb2a2010698422622632643a8439061a1c0a4066ecd8807ef57c0819e118ef01a380019b9)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x130cc859cbd80329094106c8c306a801a643221620648c19e0067064a419652f8874ea2b04194506406cfc006aa8ccccd2197a92c1064b41b3f06cf76fb21a81dbe876a04ccfa1fe92c1066e97cf723a92c10648997210a81dcfe86a04c001aee13e06be41a3a5a23fd00206bb418aa06be18dc9d4ff01a7500c944e80329c94106bd81b21063f02069cc1a7f3284802f4134066c99064dc7acba81938601b325c0430069b89d96950c47e85d15c4006023906162c063d81b2d066f031eb1751a33a5064d81aa206cc3728842410648cb940069ac26ff333471538069b8fd4ef0ef57c81b2c3be06cb805be133069f81a7a06bc018f6381a6d069e4c3221c37194e0165ca42a04197e5ad821a40b04ca47db8e42b041b2765b821a041b280373aa1a81dcfa86a06a1f90ac1a87fe4b04c88000ea7450418f10649c1b2306c8401b10f51bc1e00f60fea868041afd965b84b041afe5f665b841a04192065b721a0418fe10bb4ad03fb6dfa8ac10db7438040875a21b042f18ee88681066954dd0428116b841a20b0403fc0053200048a87a85fd195885c82c14666b34ae44bec02a1d9c11fa00ba864041a616e10fca868041a3c062d41aec6337819eb062e0197b0fe 0x55d86148901a2600ba74504806995ac51d41a67066c7aa1d5241a8754290509c9d0d00a17c06bd81a61178021d690ac1965a42b041a616ab46f0019fe06695aa81baf46e06981ae32e1d524106da41b740019bba7654290419ef763a42b05c81980ff89af2e9086411f7067e419a0068e5a941baa0c1b6506dc32e1d4641273068e91a00eca421905bc158454660972108041a3730025d090197b742a0419fb162065a41a274c1970066b00301ba6066a419a800cb965043f72da0163b742a0443c19a800feca5041a220fec868049004ec4e036dc82010db75380419b5b72ca1b05d4e842c116800184183fa1c8641ec872190403fb2141067e18c419af0dcb93804196093b742a04197b12efea421904047306ac41aa800741010401d50c011b81b766a436060b36e7a9ec142d065901b6606db88e0196523a06dc49d01977a7654190404e107e314ac0965a74b061e9d0a81865a74b050bd3941f199c2e994e0157c00edba504ff5fb01b6947b06d9c1b3efea8729041a6e468ea65429050f4ff57e01ab806ad1aac193065ca74a0773fa9a8168007855e9d485adaa1950a415f552106bd802e9c941521522865ba2b0509419ed06cf81b36447f0d367) (cond (Nat.blt j 23) 0x15320648a5761ce8106fb019f126427bb73c21b048b01a37743ba2b053890d01b3f874dc2b053a01b61016f89d4fa41aab016f02fd6f40060acf06fe10063ed309fbc1bb65bb06f856f01bfd0be06fec006ed0406cf47c830f80f265ca84a042dc3b405b80b93ec5b906bfc2f16e96ec2ed2fc1aa706fe01bf01fd06fe819be2e406790ad8ef44881a7b63d06880480ecc1bfb0bd0e1001b6006d8c369d060106d8c3a8183cba42109041bc19eb5af06fd42ec1bf706eec006df018ad06bcc1b71068e9ac07b80321c8c1763ca2b07b71c82413e10018b5654720b05945c82c10fe7fe0065437041bea00653160418ec008651304018c8501006431204606dc41ae84783b76a56e46a74a95a343e4a1154fd6a0e8619710ac10d2ad2a4037289414fc06d919f004394a532a069dc1a6500fb0406d886001e83ec1e424c842012752762780735cc3ea2ac2ae322872a41b046a81a70edba419041a702ba068c019b76bc06f84aac1ba706df0f881b3606ecbb729064106d066b1ca55ea4ee90a8193b752a05fc025948201149dc19e606f81952e8ac142f27c541ac1a819b717a1770be537420a0418019f5842a10b041846a4006785b068f1c064014b801d48581 0x41800626110e81ba726b7099ccd8047106206ffc506eb418301f506eb81baf0043107041bb05a97c1bb1574069f0207199a9d391aa5aa88901c2b438070b47f41c2f0032e1da01070a09a01bff6fe3ff720001ba4481ba1102d81932ea76549050b01b67065810d0fd8196208cb0cb41bfd065b01b754a86fc070a50d81a234af001c616a2070fc788abcaf0acc1b74001c2f06ecc372e520106fe81a291af237b74ca3b0443e60c1c3e67f66e6a16a2854ba2b041c2206d881c2437000c981a313275a332a06dbd290cac193c32d4300698d0881a6406988033d33e17d004321405bc97064c0ca19a8cf86ac1c3ab86ca2b04010c408194b873a0652e18e81a863109061cf28ac106ad41a3a241a3c068ec6988d5058c82812403ee1f406dc41bf633bedb8329048a8bfc533333406482592e8ec106ffc1ba343d06fac19fa2282ff424954b83b04fd4ccc1a35a864109041a361a0068d402e93ef141bfc06e801be8067dc894fc08c01aae22b06fb41a33edc8209041a704a7068d2d8f20ac1068c88b0bf0c59082812f900fcc8acfec1be43ec6e3001a7ceca4309041b7a064f00064e41bbf069841bea43a06fb41c26667873ba2b058d59a1598af2152e8ec1))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x4dcce88db0e901cb2001cad0d965380425221700f4072c01cb200db8276a071fc1a71384909f44a04c59a0013a069e43bc4ec49d99c3d44d84f01cb026b26806acc1ae7d9ecb6a049ed013393db72a0400987428041aa02a13791c3f9d969d2c14734fb072941caba764219044844dd9845bedb61d281ec87109064ed90a81760131001c7406fe01c60069bfb728424136e872ca1b04dc036550e0106c8edb21d28100d9654041aa606aa01aa74b63710fed938050d88428193db62a06d8b286c1017bd7c038c01c841016370087521041f4183b07b985ba2b058e18e402e8c941734063b41b24440219514166c071d01c76070e81c2f070b8b06f801a6b36106ef4d901ba90cff8263413543846806ded0b0d94d80d9c1c3113c730068dc006f9c1be3071d09b41c3036433f3665bc4bd00dd8ddc6d819630659c1c6306f9c1c73cbea86a041c2e1e326b06aaccf595328ec11e3ecfa86a04dd4365506011e2d9ec65a05d0fed948049ba536d8e81001bb710db8dbc1835064ec193f724741c3b06efc1c6b33a06dfc1c2726433b065886f8dc001d90441a874109040325328081bbb06edc1c6826107090ce89b41ba826c267070a49a01aad4e433726933826a 0x185a731a041bba47852d53e103b61960106cf32e190a4147d067f94bd59959d5a0086db74a0419fc564566565cb73109054b21b6dce810003b2e8414a2feba72907fae8ca41071a4decaf01ba248d95c981ba3fedba29043cbfb2dca41067c81cb937036506eb8dc918d4854f0d9819f4001cb7067e01afd063e419bc00fa87507ea1cca4133e9d95241066b81aae072a41b343be47a0718c1cbf301cab2f0068841caf56b0d4e442f100df95b1612b4773cdfcc4b8f76532907b6fddac1141cb106bdffb6e0a412994ee0ac152f0db6508040093c94b5099106dd480129ae194ca417e40739418ed47efca872907fb728a41070dc0072fc5e05c84d84afea1c864142006bb41b6f0729ffb6e8641280066a819ac06ba81aeb06db41ca51344aa135073854c81cbc136072fc1ab5001bad0ef00872030419a50669819a7066a0029c80c1066a61ca842c1066a419aa071881c650e8071c418d8c0021c854100a721504da4da94e018c842010f64625240c1cba872ba1b041cb7101b6512c4a212d52a072d04b81aad001c7c2ac066f403b6e141071c01b6432dedba109041aeb072f81c6e965ba1b04aa87431904dcc347d5f7653ba2b041ca207098dc4e841a7d2ab) (cond (Nat.blt j 27) 0x129ccc1bee06ffc1baffcb72090401a01a124021950c11a300865330450630629de801a6c0c1cac081aa10aa514941d6c001ce05e3224061a81cbf065cc2a00081ae224a011372075a4006dd94d05b5ff5ca41d685212a5065c01be487dba2a041be501ce40261950157b2ab066f4b903068d81e14c54bc1a650767264fb07081ca01a67070841bf43b908f329401ca8298bd4f9ed124c1ba4501be3019981ca47bb4ad5734be01a37b501a632c1abb00cba7704266407289b7b90018b93ff2c186672e3054a4565072918b0600fca45047065a0f06fb81bbeba7fc4b07b7eea28101dbcb90ba32d0842416265bcfedba49041be96d1ec1b7a62606ee7b6ff12c12400644e5065072b8f80c841dc19a6fedca19041be72f9213f402e1d0c1071e8032dd141b42ca1b054bbb6fe92c1cb7fa4b061f6d0a8106dc41bb0018cc1c714797a86c07654309052e49b801d50cc1008543304500432000402610d4154033f12846b601bb8010b019fd2a1063dc04b25a04715a41c1ce146a66b38c62400da87104409632080559a5b61ce8153306f85147a015952954dd5bd5c15b81a26252dd4cd096da74a051e01aaa001cbf070aff2e9ca41fedba7905187b7f2e6813fe 0x100eb0dd41c73101d39075884881a315a93a50749d087282c15bc87dc42a05dc80a73c42b0418e56fb141d231e306272ea73c21b05c88ebe1f710e81431c20b0406a66a754c2418f328b0185bf00cb87505185bcf2dd952417a37a56b50bd293fc3b6e1601074cae17292c1b85c21b072e14ca41fedc21905b91c801ba40749c1cbda73dc2b058ac3b69da01073c86d41cf567c67d86da42a0418e802e371da81403440076b97913c0b5b238f6f16e76e96aa41bf1bb02c9d97086c1073b55f58a41d2795b864a061b71d28100c7435053f5be97d800c1da966e5ad29b90b6e700c4213041ce80c04b31ac014fc032e1cc1b87c72b056a32e1946410e106185af1af99a01cf8865dc4b04036e1cc1b87dc2b057e19f3f708424123800ed864057c01cf2073e05065897e81ca7072a0036e9cc14ec6ea658431a041a734efa8dc74a0401ae1af0ed6538046c59b93b0006d83fb6e624100fedb50419760aa6eb6ec6ed7351019a61aa075cc6ac1a761ae088b0ab49a8197973617b06e89cdc1d76074f08e14bcf2b307090197e001a3d068fc1a60069885ec1ba000dba72040064dc28ded93c3fb6dca4100dcb86040372dd8106fcc3068ec2d41a3d075c81b7b174)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x153f001b3752e171d2c15b55b607f66506ce19d9a836e18ca416a16686a00002ea19816f80b44c03729c4177f10efdc8729042cc3b721a016a5001e2c63b4819f3feb872904c737c73d21b071d3486c1a73d21b06e5b1cec15a9071c18e435b406bf818fd52d067e2e72a168101a9118598c1bbbda86429076a18ca4106ca18e59c19c59c80060e41b2567ddc7432904af49075d0182673021bf1a9cafae1fb4ac10679dcb19fe197486c143b72863d02e3b71e81066f803729d410eb865805a841c81c790a0062cfaff72a810eba86804000fedc304d4fe4ff33d1e3060a71d950e4106bac1ca87e3060a51a5f94cfc031cc8417316f47325e8854dc3b061d370ec1075c003b61501075843b55060154dc73a042077cdae14d41d1cd81ae77617634f91be013f87dc1903d9b864dc3b04de01822067c018e43aab73dc2b053dd4c44b81c93d81cf9075969d3086c1015e01997e41deb0aa066c8cd0db40214c5010604d0f9ffcdbc0372e10152837300edb84041c6e071a43bc7e5c906074ad4cd99c3073d198c1d6012900cba23051a10f41814ec1aec634014a9cd43b01adcdc36356347395fc86dc73a04063153a06ba5d00193e4a47b30d49ae9f712c1720 0x1b98ed4b04e079aee7faa28100a8421056da842190772108641367075cc1c6b965c84b06d97212c100eda43041c3459dcf25f692c1070e5dcc325d4e0102d9710ac1b97c42b05db83ee5da0176e075802e5d4e0106c901b252feb9fda8a041d68fda4219041c2b070c40fdc732904031d0c010edc43804a4057259710ac123f7261241181e35fa842190400779dbdfea1d0a41c96542907727ea2c10edc968040064eee5b10ac163d4bf71d0a410778006a02efb87d42b041d2c73a2c25be7b9141dbe3c0076e81db107756f0b96508057e02590c201016e818e6076e9ef0bcffb508641065c6e1fb52c16f8070a8cfec42190772a5d241211f43b2a5a012e3001c81a2f6f4c765429059971d94ca416e2065a83994c20106ff7f7108641101bf7290864100ca762058d40061c81bb2a5952410eba96804006d0edcb78043b72e201076dc2b4032e1c415a6668073972e614a41078d0182d7a63a9060bdcfc3066ed69818b207699cb5d8db8c1feebb7128166c01d8c1dad0768418b8395b4906d84b5aa6b9067fc03721d410620b4c764329041cba06d859bd7c99b9dc5eac3faea2010e0e9fdc8a07aff71e810fe9658065badd28100de01b2dcb86439054f81a37) (cond (Nat.blt j 31) 0x41c8037288c1964da2b06d5328ac1069c82d50c20162201d95086410819ea07bfc36f93a40ff07cac38c18e800624407abc1ebe07ac01872dc872190418a95ec06d86d721d281001af30798594e60ac1079d97a49001cb30bd341cbb068f83ae58e01963a42b0406fa301d2b06b8c3ad94a0106db41ca806cd81cb7b3c752a04bc75da4b040659742a0440739460b97208065cb686c1001ca80b2feda419041b6206fcc0b3ca42a041d20071e81cbf7b807aa41b7a072b7fb690a41feda109041c7d33f06b33e00186d36137273d0c7210805d8018b5096210805c817ddee81e81c6c1c1ab300c876004295ba5d8f10ac10a5dc8654905d941e75078f01b7236e0c1e6e0729ae5f712c10729c2940061a01d7133f067ac295ebc1d6b0768419f9000371c941075078ed6b01905061981d6f11909c86c1078dc02590901060c41ba433b0679c285eac1d67075f419f5001e2e73e060c4eb01e3b001c81e66241e2d658421a05cf36a1d0a41cb9842904ea0cd32d950a41654982b041bbc075dae6368ac17a3feda21905e856ec1eb8001e2b078b1965d068106099000dc421041aea1fb52c1081b3f071cc1ca4071d01d81d01b01b4cc13a41b8007986e5fb52c1 (cond (Nat.blt j 32) 0x10c1fa9777063c41d24064a729d08641062b81eb4001bf0210859d01da007ea8007d88032e5d41078a59c87c01f6e076d01f220edb938041971b75dc4b04fa41bb83ea0c18eb43407e8edf7292810c00648599018a767001d8ea194864106fa01a7d095210807f29086410095424041dfb66b077f58fe1cb706c1875dc2b07fb704241078b690b042c13e1003b72ce0107be01ef913413507bac1ba4075847841963780195054107d888b01cec6c1ac8079c41df906fdc036e5c410688802594501061c401d4404106e9d4a58428106fa4025d49010098526041a7b06fa0fb41ded78ec5f064001f2307aa01ebe4c18e7637210a042d8842010b96308058e614a81101de806191dd41a22ca84219041c63073d6a1f50ac1063983d83fc2c04881cff00196c201948420100b65240401d484c1075b47073be14a906c1da85219076a5d524174007589949c82c1060f41b7a075a2db2a16810f63b1853a42b041df106499ffc021d997d89fcdf8a076e8b077e93072f807b10042102041e019ea06dd4000765110402194441cb985190418c021c84c173f5ef27800a721304ddb2e608641076c4036a6141077c3729c8641072cc67a75f63a907007c941df007ad81ce7 0x45fd2e195328ac107cb4cd0193c07da800e840196b470060ec2981f3e07cfc4851c418200986308041f60064e41f61281fb20a7242b05101db9075d01fac075f41f711702bd07abc1ef4842ca1b041d7297dc84a040070f8400cb5fe01aa50a5064ac1aef075e41bf8b98dc4b041f6b001f6207dac1bf1070d01f6a07aa51941bc1d6d97dba4a041bf5001e7e0a6079f01e81af5071ac1d6607e901c3907da400658c40a30096524041e7c078e41e7a078891841af3070de18e90ac107cf400779d443706b8c18a7079e41af1070fc1ee8079ac1e3f875c42b041a10881e630799407ed32672542506bfc1ea107b981e69366872c21b061cb106c1872c61b04ab08c3fb710641fedc619041f3507cf81be307de47070d81c35103651b81f7e93b542a048001d3107cec1fbf077adaa41fa5010883594820106bc41978075902e10d1e078b1976e928106f901f38001e32078e81e39078dff29c86416c1f2f430001db807800752170418b3101a63305261065cdaa00372d801061b803b6d90106aec8f81f2b7a1001e2442642c001a3f23d201dbab5dca4a043b6d96010edb53806db72928100b653204cb1de9909c82c107c8c18b106acc1eb703fb290641)))))) (cond (Nat.blt j 50) (cond (Nat.blt j 41) (cond (Nat.blt j 37) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x41f2107f9c6077e019b21a316e133134954ca2b044d01ba5444d4fa545ecf258a81004d6cf150a81544e818360799c1bff070b82e550e01081fe2201fe3135001f76137076e9bfc1ded07788782cf1d0a810b63108041de1077c05885981de3160c74da1b041de3b3c972a058e5d06811a7001ef507eec1fea077b01824065f819a61626f9872da1b044ba5721d28196d874a071761d281071a83b7256010b96428043b714e01c9da76a050988428153c962a0658b686c1001ae907ff8489fe128c7f8282a1e20679c0070881f2c07ea41eaf0a6872c10b0419e00b00aeba4dc1b041ea846c07a981ea307dfd1fdfd4187d0a09c2ac19e40679419e62b2001cee43b6bb006210005aec1aa90af070a019fa07be54074210804187a6e90eb47c1b8f765429051cc01504001edcf76b041eb4301efd065f2e5950a4106ab8cdca07de00329c8c17ae064edfc81f7c067fc5065e41868728060b418664e30ed9508041bf5954dc2b06a1f086c126c00182573d065a72c21b041f71079e49a92f81e7b3210a0420864dc2b0428418fe073fa9d3042c16ed07c91ba803382e314406180ce8de81efa079f4008183f06080ce41ef96c1e7c07dd8de4b8800608c37194201 0x419f152836007fe41e201600c206d8018b406d84585fc01bab078d41be00be07ba81e6906f8418f1239001fff0a0a038c286306ffc1e7007ba54941ee8008e01d2e074c0b6a34eb070a87c4695fb81e3300ca962047eae6310ac1edc984904283f0982108041c2eedb98490402a084c140282d078fc213c13d13f074ac007a8ad9728ac1975a42b04193f1f4065800078819841e65078a7b69086410a0dc7c7aa1086410789028341e407db81ebc0a09d4b41f6fb65da4b0765fa92c1077d8193a0d9753804193a001d018ed73c13e0b4210804210842014ed4e507ca01f292428361b22018be064dc18a322053907ebc6d07dc1fe5737066fae6328ac1edc9829041bfe07fabf728864163c76d0974108042869cb974290419310a0af6d950a410a0a01ffb004e8187873a13b0c1f61001f69067a01b8ecc3e41afb06bf400a0b44e86ac286207ffc1bab0dc9658041feb0a0906d0f73c0a1dc3fb6d201727964ca2b049077941bad00dc952044ec283413c0628dcf4fc2d3658a813b0962ca1b04fa00060074c01d31074cceb8fc4ea9ca08428172a210a044c81f214a50edba98041de4683b41fe407f941fb707b804c01fbe1018b87274ba1a01a10a0d81c32) (cond (Nat.blt j 36) 0x10a18c286c07ac0287707dc95e82566181f3e1c056410286300db9320418ee47107ca801b242f015854b41f7952b015855901ee00a29428ea0a2c1ed0006a901f6007de50b028b306dd01b3506a8c19e4064e01f6f46d93d652a040edca719041dfb7b45272fd07bf9d8ee8ac1963ba2b041f3307dcc19e1070b4957107f8d49d498286c12d0664270a2b81b6f06cc00194c5c107ae6197692c1066f401d440c100a51030428e076c0054202041cf1cb8710907b61c424143107ff90d0006de028ad43c07ccc1eff0629d0ec1f6d06edd5900078b4287906f8c28bb07da8f1a406389dc9e913e9e946981bf40a1881fab0a2841fac341df04fc078ec1e352028ae06e0a1b002e594810a1a81bf60a1c018a5067fc4a428e222007b2428e377aed8721905dcd0d1d9ed761d2810a2841ced00b54220418ef068d002d90981b3d962a04fec59c1b50d0006a9c1feb1ac078bc1a6e0a085dd01e3007dc81c3c4fc639742a041e3c07bc41e781fa0a1ac89955620a1a580a0f03fb6ce015acf65ca81065be5cb286c14f642f4f700282c072c428670a0dc28a20db9638046a42869077b01fe552876e079c800688d4a018f313e0b72108041ff613e062dc8d02e44fc1a2b 0x100dcba6041ded76307f8372bf12c106fb81b7e077f4036e914176022907fb5d4e90ac107fe16dcf637421a04015084810ba5218040294c8416b518025d8c4107ea01a3f0a0f5da81aa5317420a04197b6d0824100a520305b739025ae9ce8107dc5ce90868107dd41a7f0a489d92e1f28ec138293b06ef0186786a421a0403fe06890193bdcae42b05443306ed81f6c96b753a040294c94107dbfb6dd524150f9428fb07cd41fb8063bbb21d52410a4d0807dc8c96db73a076d790ac176b521a061ad4868107efc1bb1b73c42b0585cc82810028f4ed9754907fb2e92410fd97680418a1001ea807d9e5f72d68196db53a06d4f10ac10001d8c8411ff72c0699c6637521a05486902c163ba52a06db294a8107c940064c9c8819fc863b42b04c5d482810a3f41da5062d81f210a38c1f3601eb1eb4197b46507321080420c842015380a32108042cc842010628819640b107f9c1fc7ade07fc41a703428e23ac241a6e1a92241251419a707d9c02e594c1078dc58c287f56eedb6549046b84b836d8c20107e9c182106fd01fa50a3d54d55a06c028bb07be41f2e001b7f06fc00259498100521020402548541010dc18f77a77b91ba438060bd4be1ca946c10a1d89)) (cond (Nat.blt j 39) (cond (Nat.blt j 38) 0x10a58cec771fe92c106de41f750a6f019fa066aae5728ec106bb8006db428bdedcfa7b04283f066b02833c87fa4b0429350a1ac286d0a5ec206dd88dc297d0a5f01b200a6e118c1b7506ddc07b40a4e16a4fe197710a81b7dc42a041bfb07bac297906bf429b546006dc81b74001f7f461edbfa7b0460db75180429a143e0028a30c297e0f30618361fa92c106684293b0c00a5f818839c00a5ec1cad06dac1fa7072bc29b107080297707e925ae10e810a5cc1ff60a5c58ee10a8106bd01fb467507ed4296f0a6c828616780a0fe1d7a92c1018776ecba429072e9082410dba8180436ea0e01072a01fe3070fbfb290a4107f941fe607cb81cbc96dba5a07693b0ac1068cb2e94ca41067d802a14c41ba4c21b0453437e807ef81aa0763a41b05d0a0c1d9c000a831104525f88282e7b806385ed40077ddda94c68106eb8282c00a8751041bfd0029cc820106eba7c43b041bfb0a0a21a94c68176a310a04c550828101db88dd1066a4a47196ba83a060e9086810c21cc820106606fbc1bf4071f1a0a39c0008732105de660e90ac106acdec95501bf0078f402a1d4c196a753a041b7e077b01de6001a89a0695dd41a6a066d828e106ac01ca1065d4dedc4209040 0x5ca0a001a700a49419eeb9ec86a0773b21a810a59c3ae5060106ce860066330a48419ea00c7621041b3d6366370a593fb718a41067cc297d0edb94804207194ef019bb0a0c019ed0a88829ff6270018ed5ed0a4a0622c066adbe41a7d0779400a28cef41cbc0a483fb720a415e30a6f01eeafa8210904df17a9972086810a4f418e90943218042923066987dc1a781f907781bd0006cac014c85010c23b7072d81f2d0a6dc06270a3d419be06cc98ad8b02939067a4297307cb01c3c3b3066c81be50a09c1eea0a7e41af507be57f81877066bd3f41efb46f0029e20728c1cf407fb81a7f0729029f895ca73a065721ce81066bdcc6902c1fedc879041f27066e81cf20031d086010a4a829350a4d3fb71d241fed9749041c7b073b028fd069dc1bf506cd5cc7282c106bfe5771ce81013fd6f028ed0a1c000a6e01b2d071dc00798828620a3ac286e001db506ad02934661da4210905ea419e106789086882c142a321a0419bc06d98029d090100743250418320a0d003e9d141a87fa4b042930073c01ce80a1c82932074b1fa90341bad0828e31c28660a6bc283a071b8287306c90037e0a4d0283d076801c31071f829b36b707ce721f692c1066800328c941) (cond (Nat.blt j 40) 0x41b31002a27079d16a400a28c1a6007f9418b80a2e80261d5810a3e42a2a074a41ef30a00a3e828fb07f072b064f54f30a8d01cb60a1800365d9014370a9a430a8bc1f700a1d41e71edbfeab055e81e6b5a572406eac2a690a6f029770a798283f0763e6010e81a20d9eb86a056901c215c0221070bcbbd90dca438041bff97dca4a04297b599c41b7c068ceeb71da810a6f01c3f0610a3f81cb30a5dd3247072943069ac1a2e1ae3729e81070881f6306c9818b50029b507594307cb42a6285ba74a041c71019c19c4fe0007cb819f307cf4000ba871043001db20759c19ff070a01d3f0a2e029af0a2d81a2677700297906494193f0a581ab829ae074f81bb31819e377d6257a506deff29cca410a6b028b407cb428b653c873dc2b061b72928106e901e35a72c20b04193c001b7d069f81f3600a6432052a4032991410829a66eb0a8bd4d81df60a2b81aae0a2ac007be55b81aad06c841df54b90029fa074b01de606fb41c35a65ca4b041aff060ed5b029360a68dbc000a2c4192a07fbc0070bc1d7456b0a6afb73faac16e806006dbda48800654170429f52b60749c1be50a084025904010a8a819e30828ad07398292a5ee0a79c1ef53a8078b4296a 0x1076982a2e0b3241abf0aac41e78142a200a7d019a0066e829bb7290a8a440a4c029325b8081f81c221c1ba8066ed4a81eb3001fe667f06cc02e01a3d06ff01afdc743109041fb452800292a07a06cb41da4001e2809fb5b069f02a2500292b0a4b56cd2e9ac81c7c06ff5300c7203041a7a6e10fca76804182c4ed5b00a8801b2a06be01bfd06b81398076d071b029b37e900ca2130419770a49c1b6e0a4a5ab800a9d01e6052914000753260420a4e01be50bd001db007de4292607ce41fa70a494f0a48c04af6429fa0a88c1d780a38dd9dcfc1f7b0a88029ad07e9819720659100087636045074c040829230a48573000a48c1b8293406fc81ebe00c42030400a78c4001b2606da41db50a9e2a1d4ca410a09c5a80074a860a3ec28fd0a3f9a88292f073ec1bed517430a06887082c1a43c20b0614e886c107ce429a803f290ca417b607cde18e886c10a39029a506dd4488007cdc1faa07ff82a38076ac1a370748829a40749080a6e04841b741028f37b4fca742905d8e886c10a7a800a3c83b618e01676863a41b041be0a41c20b04012b0a6c81b6d0a4843e828effca42090428ed0a3ac007cd96ac1d64075dc1bb00748c1ea00a3f828ff072882ea18e01))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x10a4fc297e03f10c42411be071841a605610a4f4297c0002dd08410a7063801a3ffedb429042a700dca758043729ce0162776a430a0436e90e01fcba4290429350a5d02975874db2b05be029a6fedb209041c622c02e880c1b43c20b04a87db43a04196a070d002ac06ed54994b028e60abb8296e07e0ed861806e9370ac10a5b61ae9ce8186a431a041c3a0a5f4032880c1753a21b04194c420152d065894b01c2c00eb82ab40729c2a2b074a93c40219484157007084a8cc0a8ec2a64076e429240a9842866071bc1f81da62c1af20ab901cba07aac1f3f08182406acc2a82a3c0a5800e9fca8a052ac30a896169d0e81594800142a380a3edfca7a041fb306ab82981ba707f881ca3601fe406e941936743dc2b0429f696ed74a04057e06ba149c2881ca907eb02ae1872c20b041cf0070b02813bc1b36073bc19e2014dc1c7d06e89353e06e80007e901db26ee6ef4e206b9400aa8428320a1062c419e607f8803aea10100ba766041b81ca333400b9753042dd4860100b8756041b42e150601352f81bef3029f8081f7d5f2076ac1bf7066e01bfb06b8c1a3f0a7d41ae506b841b270a8bc19a10a6f01b31079e5dbc1bae06e942954f01ba606de000a8a02a31 0x10acb80075fc1b6006bd41d767af0acf829ec171069f81d700a0f057f5077c41b200a6dc1831073f01de70c1fa0dca4329041f75066901a7e0a9ec007fc81da90964318042a79066bc0061ad4f42aa80fb074e81eee0eb001f3753e074a42a280ed00cba47041fa300ca42305fe46b84a01c7000ca721045841c6d07a075dc1b42afe5b32425cc8201141cb216e071c44081e320aa9c1f3b6700028270779c28320a5bc28b1072e8293207fcc1e3c0ac06532080429e106ed8598006fd41a3c0a4982826202830073c41fed06107fb8000754270401d0c8410a6068c429c1db70a6f45880535081a2707fd19a41e22078d41c6e068bc1de1573068b81fa10a6f029bd075803801860078ad4c55d01fa006ec000a9fdf9028207ec0a0acb0a69c29a90ed860805c5ad0a6a41ce70a6ec40c2a6a071a01bef0a4801fe700ba425041fe7073a9a001ba0065c43a01fe506fb428fe001f2f5e136c073a002e9084107f8c5f0c065bc1fe486a430a05a0a9943063a917280dba73804187f441c726d24dc50197d0719c00a995bcb431090478920719400b35e2060f82a4196a07efc2a61070fd2146f185d0828106ccc1da10a754296f2c2602a620a6c5dcc297f) (cond (Nat.blt j 44) 0x42b73dca73290419b6079d0287557907dbc00a2803001ef706d9018c18740adc01b6b002abe00b8744041a6a00ba846042ab106ef01bbd2c1b7107ce803721c41578071dd9fc60adb369d9524113e06d98287c061be19368ac106dbd90fc86580723f69e81002aeffdca729041efe073895b8292a0a4ac1bbc0ec8658049dc8632904287506e981bbd06ef81bbf001836fdca4290428fc5c1866479066e82e90c60100ca744041bb90aba15c42871072dd5b01c6c0b531080559c3dc2924b5c863a0772190a410029e6071883b729e010a0c81cac072c01b73072b41a6d5b906bd19901b7a071982a7f52a068dc06f6069ad4dce0a3802c050fd061f02ab90ace82831075ac1dfd6a6078f81b71079c90a01c750718029f90a7e8286017e070a81c63da87329041c64075f01a6b06fb02aab072b82aa80c1a34081ba356c5385ea53906ef40071b01c6d071b95981c70002a6d06f881c3f07ca81820036a1952417fd0a0e41df90609428640a6fc2a6b06ca06073f8292a0a4a41ffc5350a9f0cc87da2b07721d0a410aa8819b8fda2109051ffaff6a2810a3cc1b7b00182307e8c5060d01ffd073fc2a6c0a6ac1dea1e9077b01c3cdca4109047e46f7729d0a41 0x177e200290840106dfffa904241062b8407e9c2a2f0c2b24067a018a826d062b01ce00abc98edd068152d0a79c00abb02b23065fc1867002aed0719c1ba0073c07ac2ba2a87310904197d108ac19781f40040abac1b7e0a1f01cee2c7a42ba0065f21ce886c12290db7318047c41975001f7f0a89c30ab989d82afd072e01861265065e7fa908241002afa069d498c1cb61650639829e20a6f82ae80a6fc0062b419b227a6fd1c19b106684b07c842a270798e146882c1142a3a0a6fc30ab902a23261072d09c858d8ee14681069c829bb0a6fc29bc0ab94006dd4287307397fa90ca410add829a7065c82b77220284dc0079c44001ff82797f6078cc1cef617520a0418210029e887ca42a041d690a89829fe00a42030437218e010a8f42a3e078e01fe713613006987b21d0a41843a20b041a6e061cc7f02aba072a02abb0a0a42ab8002af6069d82af30aac4006d881df80668c2af5741a20b0400798c296d079941ea50719c006ec42b700c7d41de8001bc2b245605610abdc1fb00a5b57b42a26079842824361079882b657b30a6941e640a0b9d06ec02b6f0ae881bb1657320a042ae707da1a0769860c20779c1b3d0ae9859c187906dc000a3e84002873)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10aa9c037219010aafc2ae00dc65180498c6c460acec1cb565ca43a0430689dff194f28ac10a4fc1d3c001f82841a270a1942e10c60106af81aed001fed0620adac2a750688c1abd0ada81f8193806bb0acc18f1074982b3863b841a042a2e0a8b400afcc9d81e6902196a12c107de802a19541062f428f9865a54b0418e4076e42af30a48c28a600cba5304327165a321a040082aa10afc41efc0a8bc19720a2e82a66061d88dc19f90ac9c1dba07a002bbc0abf829eb0ae9c60798a1ee94a8100b76210420a8d42a6c0a7cc1ea80aff41eaa0750039c19f50e20a6b82862071f028ba2fb87b652a042bf20aeecc98ac400af8019f006c942a330aaa41c41ab8388c40290c9410a0fc28b70afc12e82a2d0a8fc2975061bd0c41c2c00b86320429fd1c29aa10bde1f294a810a9ebb72152410a7f83002bb52f3074c81865002aa60a7d87b6c852a0451029fc001dacb6ca42a04296c0650db6218042bb00a7e029f90aa8bfa9d52410ba7518040005421004329486010b85218053621102a220a8e420a98430a9e82af71ff06ea9ee41cfa0a3f400a9b029f110006eb42a3f0aca82a790018ab0a5e560a1bc00a7f83290860107cb82a34079c01ee1079c81e71 0x43259460107bd41f6607bdc20afc82b69073cc2bba079b00064901e7e0a3bc1d7ec9da86a041f6607bd030aef02bbd00dca8604292f07bec1f74073ec0079a01fad0aed82a32081b6a0a4e01e7a0abd89ec1ea80669c19b806591fdd9001bef102baf27c077901b4196296ca43a0570aaa8193d63ba42a042c230a9a02af50a9a42af30adc818af0b190007707e0b08828eb0a9882073e41ef1064802b710ada550b18c18ff0648418fe0019780b90b09c700654210401d50841062b0021508410abb82aef06c8430aea82a350b7ea74109041b2d7eb06aa0006be96e81afb1bf064ec2c3d3c2b6b467577068d82a617a1065ac2c952ad0adb01d390ada428ba002c81af97f4302abe1c1fff0aa9c506acc20629c1afa0abb02b7d00193f0b0ec2802b6907706fd42a60078dc8ea2b042a3e079b74c82b042b790772e2074d400aa06598b841d342f2638421a041af506be42c373c2b650a8ec2a3c002b62072f03068bc2a02062841af40ab94286f001939064c82c351c2b63201a350a1068c02a27067c8b2a00aa1b700206bc81a380b0d01a340ad8800acf41d77075888f42a230740899c2ae227e061f819f0064dc1fc0067a81972076064d819ef07e001eee) (cond (Nat.blt j 48) 0x694f10ac10b1c4eaa5b729681072b82aaa0aba0df8023d066f01bb5066f41fa86ae0a9c82ca90a0fc2e9906010acdc029950c100cb97105b17158036ea4010b0b4282007ae829390a4ac207cbd28c2b260abd0ebc29e50aca829a50a9c41a6e3b0074a82d82c7c33b33f0afe42b3607eb800097651041f2e07dfc1f3007e85007a941fea0a6e02926069f02a2e0a08f72bb12c1edca439042af70afc41a7900dba4704296f0a9b01f25282ca10b10aebc9db42109041d30072841ca3368082b2f0a9ec18ef0a4c4dec2a7977a0abac02b3a87510904ef5d46902c106a902b2d871a40b06db29d6810a4e82a3a0a9fc2ba763b871a0428f7075d800ad0a9e018e80aca02b292ad0a2c82bba06a80cb42ba5071f02a38001933065dc18e3063e41c790ac9c2b280aac42bb92acecb8729042ba3069f994e90ac10a6a01da50099c2be80afa4e06288293c07ca1ec41f69071f01f7dca82109041d270a3a02b230ac905181fa10a39c01d50c410a2b81cf6002b70076981f2d0af842c620a4e828f70a39f6a084241061f81e7207c91eb41f65071e01cfb0a3942b200ac84021d498100852130769950e410a3841cf10a5b400aa908ec1e26985ca4b0429e507ed02aba (cond (Nat.blt j 49) 0x10b1a0283206bf439800b2801fe808e84283107bfc39402bc00dca66042ed02ff0afbc507a88a941af40b2c43f654601074d81b68074b84d367fb1a81c65ea4b0401440a6872e9042413390a684029085c10afbc2b2e36c076fcdf49b81aa70adc0006c807ac2caa072d02afe001aa907bd42ab60b38050adc02b712f5082bed0759c1c3c07280297e077c01cb306cb82afd0b1ecffc2ca90b2981b6c070881e23063801e2406db400b08420abf02c7a0b2a02ca506da81c220b3841b6b077801b6d06db00101cbc753a41b04790036e0aae82ca20b1dfb2904241072bbb290824130297807e802c2f0af9cce4d901db70028ff0e10b1e429775730ac94029d49010abf81f38064b82b660b0b4296c28b0b1ccc0b1f82ec00ace01d660ac98f841d3c0aa8c2c3f0abbc1f303e20b2b83a0db4aa8cac010841412ed5770c2b673700acec6f41ae706fd82af0fdc4209041c6107fa42af20abcc036606490e841f341429bb0ad882c7a0ab8c192a0649debc30abc82af10b1ec1abeecba549042ae8075908001fe60abb41bf6ba3c42b04007ddc2ae70a5901d61142af6064993a02c250738fb29d524100ca75504eb02c69ca52109042c730b0002ae007ca82ae5377 0x107bbc297d078d42a3807da01ef12e80788429f20b49c182976207cdc00a7b01d2c07fe8282d07ee41936078901def074b42bb40b60b3b826194a010b4801e7e338064d81e6806cac1e330c2a7a0a8d82c7d0b2bc1e70da7fc4b042ab51e3074f4007d91aec02b4074b01a33070b01a347250b1d02ae90b1d429e807ed0183d07fd41d280a0a4282e0a5d42bb00aec42bc293c0a5d02bb233507690196406ca02c63078801deb079ec1dec0a7dc1e35077b828370b1e81ded075f9ea0007c8440b1bc28f30b2f02c710ace419a10a5b4296c335066ec328c86010acd85c02bae067f00290c9c10abb82ba00aebc2cbe07a8c2cbd0798819e9067d403c29690a1f1ae02c6e0828e70c01300b0f82cbb0b3942961001941dfa070e81cfe00c4325042a70b96c43b042b3e065b82ce9ca7d42b07729d52410b1bffb508241fd42109042e9d42010a59f29fb52c1ca7fd4b0419350a5cbaff2a2810a4d81d2b0b3b6e5710ec1078d02cb0002b2616012a0adc41faa0a2e42cab0b1803d82bee0aafc28f10b2bc2ceb078cc0324122169002bbb1677a00e62e20641a90a1843a419a50a7841fa10ea066b41ea20b1cc29eceda654905507dd81f3707f9c1f780929c2c73))))) (cond (Nat.blt j 58) (cond (Nat.blt j 54) (cond (Nat.blt j 52) (cond (Nat.blt j 51) 0x42d31082bfc4250afc01cab078d8182c060c82be7060e82be900ff019ba066f41fea0afe0507a942be700ca4030430ada4f97dba5a04a00181199f102be50c2ba6001eee0af942b660af902ba5fcba549042b7b0dba5280518c04ff382be83fd0afd019b3282cb8066e4183e0addc20af882aa50af85de40079f4a0aefc1b850b0f41b6a0a88b6e1d52417770aefd987dca5a0590b6181fbeba5c42b04007ffc1ee397dca5a040314c9410b2541fba76a521a0440110ad0aed82bb8482bb9079d403b711410aed82bc1952437075b0fb418343fd07edddeae9750ac142b86a521a041fb8001c76772078d800718428340b2a5fec1d3d0a0f81dfa078d41dfd001ff1182afc7bf0a4d051028332ed7fafedba3904293b067bc2a3d061c02d345c2ca716407fe550ade7fb2d8a410f00acdc00645c1fe60a5f828fc079001d3b0b3e8e0b4b46b5ef81f720003b72c014ea40c8437290a01064ee1f150a811f73520b1d028f77f1134242ca90fdca88042ba60b2941ead1429710a7a42ceb0addc2bbd5e50adc42bbb074066842ca0fca7549042ba60aea21f714a810aea1487102c10ae940074c82cf1142d2400865260468c1cf0765b42b0428e9079a81b2d 0x147f96da52a042a380ace82b60667002a3b4b00a8eb21790ac1b7c853a042b600a6ad5d01bb84b407bcc00b6991a490b4f42cf30fb6538042b3c067fc2d3d00fb964042ea58e010b5eee63f52c10087403042dd4c5d02c163f56d0accd8e60868106a880b6c875a044b721f50ac10b40b1002b6c060b8186a0a6b02d3c0b5dc18e107ddc2cbb181e2497ba42a042d690097212042bae0db92180429a4b9ca42a042cf40a7b40082cf30a7b01fee0ad902d650aeadbf4ef42cb7075e0000a9860042a720a6802a7d0aea42d6307fb08073801da1067c0c94932f0b0b828fc87ba43a042cbe2b407afd0f000edba680436ea5a0100dba940428770a9fc2d6b0b4f81dae0db8618042cae0a3e81fe6b87cb4b041cb9075e819e90a0ac29790a9d829a70b09c2c310abd4243d0b2b82cb85aa0a8ccfb028f50b5b4ab828a0436072e01eb900183a079801836060f02bf1061902bf3002c6d07bb02a42a00299084100a6426041b6a00a742605ae0019508c1072f028b507bbc2a73741f6307fe82bf100a9655042bbe0aabc1a75965b54b042a6e0b3802ba607f9c032d5041077c829ba07bbc2d643f8953a42b058b42dc18316028210a5bc2c270abaca060cbfb6e1241) (cond (Nat.blt j 53) 0x460abb82cb30a4ba5b690a8100d07fdc1dfd0a3f82923a87c84b042ca40a8942ca50a8c02ca654607afc1ef400fc845041f6e07485897b67f22c10aba570b79c29290b7a657690a814c3b654e01002d320a6b82d310a6958841f2a00dc423041efa07b942ae5082de53260a3e01bf607cc52b84e83e9fc9ccc2ba2002928079dea1f50ec1fdc432907fb50ca417ee72f0adf800b59829bd06bf8032a1881207f48902d2b4a30a69c2a710a8d4296efed9849042d670a8902b661ef0c2c770b1e02d290a8fc20a4881bef07ca01b660a7fc1b736a7002dbd0b4a9a9da9800a8ec2be1068d42a770aaf02b6f0af942a78402a6d0a991a9920a8f54e90868197da53a042a680b973180569939800a6b04b07a610e90ac1208c829290ae982b600b5bc2db50b6dd4e610a810c2a350a8d8fd41a2f0aad82c7a0b4fcca42dd48201242b3d0af901bbb0ad802b6b4bd0ad9cc0ad9400b1b42c6f0b95218042d6a95ca42a0560dc9538042d3a07eb000a898187a0ad902d397aa07a903854c820b1a42c6a0b1acb0a3d02a3306f842da507be829f1002a2e0a8bc2bb4068a02a6adc87549042aae0ad842c720a9a82b6ffeda54907b6bf92c167600dca53041db60c2bb64b3 0x100283f194909e53e029fc96a421a0428bd00b8612042aa8079b83ae5860133b52d0dcb618059c42dbc77e071850165242d400a88c68c98150a0ac3a81aa90a6dcbd48d42a3b0b8bc2cf36f90ed0aedc32aa0a6842bfe0aee02cbb07c0eb9538042d3706a9c2bea0b6dce841e82882c3d070d02bb90af914d82be00a50aef800aa8c2be10a6d82db607cd84f81e3a0aeb51401aa63040aadc2aa60afa82bee0a00609c2becfdca549042be786ca52a054cc00aef6486902c15314fd1c2d2d070e830af942db507d07c0a0b6c873a042bb80aef9cb000af903ae486010af92e7294a81feca54904006a0a3b81dc2aac0aefc00aad02c2b5290aaa81e3e0aaad98c2bbe0b6b82d8c8201edafd4b042bb9136c85d42b0400b2dc2cb80b2e53842db51ae0029af13007dcc4cc2bb900fda45042bb92e6002db60b6982db50b6d02df00aa941f69070b06102a71242da700c87640721b50ac17ad12f2092801055b40b6801ff3001825302db20b6c42db00b7b02d6307d942862070a02d4c82011232028210a7cd8125b290a81b5ca43a056c02d7c07fbc00a9a42d7b7ed0b6841e1e9c4a721fb52c1ecafd4b06e7fb228100fac2d6c00c8745041dff07b881ef7141f72)) (cond (Nat.blt j 56) (cond (Nat.blt j 55) 0x13730b9e210f28ac1fa8432906df7212810b68004720b7f01aad0ad9c19bc07a9ea1f28ac10a5d029a70b4b82aaf0b4bde1c28710b6d429330b7ac1fe40a6b018a30b7842de00aae82a34077b4207ee5ac02e730a8f42e753b61829a853e07f801fe1001fa907dd02b7473307fe0408ed42e720b1014f01fbf0a69ccd7710c42410a6941dec36b0af032a1082411a51e50a8e0187d7be0b0b400ba9658042e290b7e42e285be0a6cd2b02dba6e60a9941fb907ef41fba0a6c41d7a0b6dc1eef1c1fe40b0a860a1fc2dfa060e01874a95c74b06a5b1d2c10eda958042da90a6d41eb407afb6a58ca4107afcd07af80061e41fab280b6da74a042d90860107abc50b4afb7f2a681ca96429072a58ca410a6b4607ad81eb707ae00065a429ac07ad41eb707ad81faf165b69ce81001f2a07d8c18eb07edc1f653bf00ed985042d240c2e58c60107ac81eb307ac41dba0a6a01ce70258e886c196dc73a041fb407ac18a01eae076dc02d90d01b6dc74a0400b6a90a9d068107ca82965003b43b81c370ef7a600a8426041daa62c0a68c1fbd0ad842e320aec9f0e2090c42dbb0680799828f30b8a028310b6842de007cf81f2907ee41b02bf106d0a5d42cfa069 0x16cf801da1061ac1826db87429076e610a410b699edc2c620b1a896c2ee0658321a072e60ca410af8c2be907cd41da707785965d0e8100a2105041bbc974ca2b04a0ec976804bc9eda8a0400abcc2eba3fb0af8c29ed07684c282ce907e844d82c660b1c44dc2c676a7060dc2c767eb0b1a02c690b1a98e5d4681639721a058e610681159aae5f28ac11380b97438058ee5d368ac137d001bb17aa0728c1be8feda209042d6c06fa81be900da81b7e0b1941baf7e22fe0b1b429f07b40b1b82c3e0760b1c03ad8c6013780a9002dcc42011801d4c4c1cb97329042a220acd6dd7692c10b19def000b7d95b99dc809731080423ea0b1802df40b2e02d630adcc2c3d0aca02b317ba0b1942b32002a7507ce02ae90e65108042afb0b2d82b2a0b0fc2bb007bf0ddb10f486c165ba43a042a2d07edc1867ba4ed2b040082a700a79c1f332f00ab901ba10b2c81b7000f8c2c390b7b42cb10b4f0cec1b6f0b0d82b2106bf81ba07b30b088bbc2c3e07b0b0fc3d42c61002af7067a02e284e00abe02c2a0aaec2d3b0ae942a690ae902baa075a064be07fb429e5082dec0cf880079b818270b4b02da9002db3568842ca0b07ea1082411c2da6002dcc82010a6b802dd0d01) (cond (Nat.blt j 57) 0x196dc42a0400a4802c6b0b99019e10b9e82ca1102af807fdd5941f260b9f02cad0b3cc2cb300fa845041d330b79c2f210b2cc2f230b2d45b848c4f42cba0b4c82eac0baa958828bc065a82dbc95dc42a042dbd17000cfc2842eaa7910075423042e6c0b9849142a64082b670c2b6501fd02bff0b2ec2be60aea170b3b40da8432904f8c4ec2efb0abe84f42ca6061ad5fc2cba0b2ec00bbf030b2e02b7b0b6d82e670adf42e69da8532905f9000ae8c2cb70ae882ce80b2e02d233b30ad9d5f02a2d5e30adcc28660b2ec1e65dc87329042c790b2e00060a42b640b2b2e5f692c10aafc2c7b0b49818a10ace0186d0c20b9916a82e6207b061b82dbb0b2942c7f002a3a0bbd0d84413e001e220043202042bef0acdc2dad001dba07c0b6dc2c7b0b284847f0a0f4dca5cf68ac1061001dae0accc1878060ccf0b8ed00b6d42c710b1e4c2802dd94410b8f42dd4c6010bbb41c3217fb68ca410afce5d768ec10afc02bf6076d0f0a38da102b2e702e5d460136b478002beb0b29c2be90add02bf4db97429041db13000b1f4ee1fe81df60a8a02a75002cf7060f0e842c7c7f90b2902ca50b2982ca7fec842904ebc2ca8015e41b3c060ac2da0cb98209042b6c068c80 0x1a83d21b0729fb4ac10a290007bad10750bad4000feda30428e5062802882b210b48c03728cc107db01942ee14c2ee30badc60a5a41ab55ab72a0aac42c77077d430bab02ab807edc1fe1963ca2b041fe213007f842c610adb0096ca74a05ca7e9d0ca411255b8132002ef10bbd4a190945071061a1000b54120402d50d8106cec02d0c541002aa80bbcc1fba0b9810b02ea842e0779003af0aa9c30b8a44982e280a1a42c3800dc8730428b40618830130b1429061841aed0b54318043f01fb4060e42aab00a0a2b001d0c441122067069e8183e73206ba82e230b9c067350b64318042e2306ef1cdc40c96418041b36079b4d06aac2b000bac818e30ba982e200b884f0bb9050788c1e69079a82b7b964da3b042d5042010b96418041afb06be8007888292e0aa88a071ec60076311043ea5b690e8196d843a041d3afa4310904d0a30b6ec1f2c0070bbbc0194c8410c284182a963da2b041b330f4001a7e076c81fa40f00f300fac1d280c0069d42bc00bad42af40bae6d71d0e81575c74da2b042eb93f43780028b20b9d828780ba801f2c073cc2ea2135201f200b7b82def96d842a07b63e92c10b6be1cf68ac1082eaf0bacc2eb5570002ead0a2fc196d))) (cond (Nat.blt j 62) (cond (Nat.blt j 60) (cond (Nat.blt j 59) 0x41de600d4325052ac2fa9965d43b042bf40b7ead9750ec10abc02f640a1b1cdcb8c2f730a9f403ef0bbf59d42ef20b18c018c408177d0d63108042a39442b7c0abcc283f077b42bf00c6510807b719524130a076bc30b0c028620abaad97712c10b7cc2f3e202a690a9a81f240aad02faa7310aba82d721c1ffa00032e59c100cba6704037258010b7bc40a9941f200aaf03fb29a010be97fb10c6410ab9000bc882deb0b1b01fa1002d2d0b6cc2d720be882d680bd97aa10c6410bcd42f62021e90868166f078f401cc4081002f7f4e000d6534040214c8410bba02f82e37077a02aaf06fc81bf90b9d82f6c0b9dc40c1d7f63306fdadb6a0e810b6942f2e0b0902f3b0bcf400b5a42cfe063dc05760a4f82f200bbdd9c02f2b0b5819a82f3e0b5957f000b0982f290a18c2bf800dca820418ba0a3f02bbf0a1902e3207ea42bbd067e98d828a00a0b42ee40aab02f330a3902abc6614b9008987f49cc28650a5a82efc1621220a6881d1edc2f32064a02f220bcc5b9c2abc0bdb02c210ad901e707ef0adb98c029e20b8202c240b4cc2eff0b1a4036a1d414380aae42c7f0c18b8a87da4b042ee15b6002ebd07b941de71028e5076fd0c02e6f0ad902eb7 0x6df290e81dcaea4b042e7a0ae91d0a2c005f62f722d2002e610c10640650c2e600adda59750ac13800acd428b10a0a028240bdd02e3d0bdf42fe60b1982fb80b6f42c7fdb8fe4b0460a0847e721f90ac1071b82de00b7f87c82e3a0dca52805bf000beac8f890bed02fa40b6e42b700bfd02c7b0b8e820b8e43078987d828ad071bc1c6c6e9065b42fe20b7f09ec2dbe27c1f00b8e07bdbec00ac9040b1c000bdb82e370adbc1e2400eca43041ff80a2a81ffb07ff570befc2830002ce00a0802aad0b1b028a90abdf657b12c10aaf83654820195ba42a0400bdc42cbc07ff02aea0abf428a50b1a42ea500ec8450428200b19c28a1db9ec8b042c3b0bdeedb69d681002b370b1cc20b5c01ded0b5ac2f7f0b5f47a82d79070f02d6c0bb80036e0b99428a0073a5da061e9070ec1c3f0bafc46ee0b7bdbb42c6e7b30be9c19610be942ff70bde3b61d5241b6d873a0406b796ca52a042c700b59debc9900070ec2bf623fb63c42b04989eb404b61650075323042aa9b7ca53a042e770bdf819386b1070c82c3d0b78b6e7ea2c10bfb4192b6e4062983f6dda0100fea45042c6cb7d853a041fe4d85e42b0400ae902afb0bed428670b58263fb52810a2a7b5084241) (cond (Nat.blt j 61) 0x4215086010ea0e0d42ffd0074320041d0c42010b6f42cef0b0002c33064edd90842410bec42abb07ecc18350a799a882d6a0e0ec2fb40e60b6ec2fb6079b8d0e0e82ff90bfa42ff80bfdc38330b0ac386f4fa2d1bc1e6f2450a1a403a1088100ea4220428c03b611c1066a829c28f61028f50aba4286c0bf8400758f61f90ac10bfe0386d0e1ac012e7f722810bf94af002622637f20fdcb58042f2e066f81d3e074fc28600029270a0d41dfd0a9a846ab0b2f82f2d0bfcc28317f00e19a5b210a810e19c1d27070ac2ebf002a2e07c0e0c95cc56730a49428330b7842dbb0b8842db6a87ea4b042e7827c0bcab657a92c10e0c42db50bfbc2de20bf888c2db654e81010fd20a50b7c80372d901072d82982fbf0b9d0900ca841047182fed0b7c82cb40c382d277539721a042b690669428e503b2e55241603fb2da010b9b982250b9b54e156eb7300bb882e3107284075eb02fbf002b760b2c87002dae0b7d09c038260bf902cf8074b81c7a00ea84304282f0b28803fa11410b283727fa2c10b95208049c49c003a80b9fc2aae0a2e81d231f80a0ade894e608681074a02fbe0bf8038202a80b29ee729d6811fa6e17260bae02e27071dc0102ca95c1e2e1a3 0x402360e1fc383e068d0383d7f30e0f02be80e1e02fef079f02c7007df038b40b1e82aee53f3c2bf30b4c01dfe0b4c81a203040e2d43862075a01ef707dac1ded0bfb02da00b6b028f807bd028f6077e82fe60afb48f81bc4e7aa590a41060fb73faa681002e222ad0b2fc2da907bddd97692c10fed76804507d9bb61d0a4107d9019ec0e2c6d75d0e814e9d74ea2b04283f002fe37ec13b61cca41004fc4c44c81c6c133002d740e0944cc2da00a3b02f72072b81842fba07bdba9d0c641075d01f2207bf4c019c42ffb0acc829e00feca48042d710a3902f6f0ac063ac38a6001e75075819bd5a4f2260e1bc382e0e0b4382c0aee02ff90e1a02fbf0b18038a40b1a82d640acc02b720a6f829e252f07ad02d7007dfc2fbc0bdb81ebe0a3a028f40a3982bbd2838a50bee438a7d87ec2b0403b61d41ed7431906a5b5d2c10afcc2cfe067b2d76a0e81a83c21b0429390a39c19a9dafec7a06d771d2811800e0a428b6fb2a68100ea8730403b21dc11fcec743190400a9842fa506c882fbb0ed0b7882cf4082feb0bf882e2b0af882d630bab02d6e0a2e82eab0b56e74e307ec42e300e0d000a6cc2b7b0b2a450b400be81e642fc22f0e22fd0a7ac2faf0ad941eb3)) (cond (Nat.blt j 64) (cond (Nat.blt j 63) 0x17aacb97439042a2c0b49462048c38e0001ee00a8b8282b53d0bc9438ae0baa9d8400c2b7b0a3bc2b7c26f0af982ca60a4b02bfcfec42090400e0e42f227ac42c001eec0a8982826ec87329042f200e2a42ea573c002bfd1350add828310afb42b770e2dc2be10afdc2927fec43290400a9ec2f370afb42be50ba942f710e0d179c2db5a753109042dbf0d65318041f7c1f7001d93c81c81882c260b8f589c1c67069ed20aac02dfb0bfd02e380ba8c2c350e0a84f02bea0af882d63242fad0bdec2efb0bbe826b00e0e838315e40bcd038750b6c82f6e0ba882dbd0bfd41f7b0a2887d828b15f55f40070e1d038b40ba842ff40b3d41e2e0b6dc2db60b6f01f7a0097432047d036e50e015f2539421a054e5d0681b94ca2b041e7e076b001c30e1b02ebc0e0fc2e71001f740afcc2cf106d0fc00207ee02da70b6b8293b1ec0b3b07ac00a0f41f710a3fc3e81f720be8c2fa40b8bc20e2a07b01fab1ee076a00064902e6000b75360418751fb1f14f51000b6902beb0087435042daf0a3ec3d81f6e0bdfc38650be802e2b0e0e02e290b9a82eb50a5b42e3d061cc7b87c07bc2060b01e76076ecca02f60060e41dbd07aa41dbe00287b0768ee5f68ac11e81f0 0x10a4a41e27002ea60ba842eec0e3ec38fd3680b953180420bfd438bb0ba8438ae0bab82ee02fc0bcac2eb3002dee075c02da20bed400e2ec20ba8c2ee70e3e17cc00a7b02f784a10b7c429b3ec43109041a720af8cc65c82810bfec36e4c60107c9ee729ce810a985ca806f01c2c750e1a8021d504117b32634029d50410b9bc38630b3982d438650e1a81e35063a438ef102aee0c38b30e28c2eb80b1bc2d7a702f390a795a0e3c83e43a438f3009853204cf019bb0b0bc2bec0a6ac29220038760a484283d064ac38a80e3b849838f00038eb0e2a838a90e2a038750e3902a3d0e48029200afb82a3a2fa0a6a4ae02d829aa0b40a3e81a3e1360038630e0dc283f0e0b801d505c12a00e3a438a60b0c9cac38730e3f82ce40a8e02dbe0aea82a390b7a81ff90a5842a3e2b00a19c6b42865ed8432905d97612c106eed7310906a5b5cec10b1b42d780e0c038fb1210a10a192a5b1cec10a28000b1a0383d16f0b5d850e1b428f80afe42a360aff82fa10e0cc2d2c0e2e838a20a0fc2ba50fda8680403f72901082a317ae7a3276064802cad002a2f0afe049cc8d6f418ff0e38800e29038bf0b3c02ea90b1802d6b0aafc026184810bca4c147f425d4c6010c3822) (cond (Nat.blt j 65) 0x4199fe01941ab40640060e4e4207cec2fb807ce81aa9442d21062f838eb0bbf5b37f0e291917d0bfcda0b4f41db20b7a81f6a061982aa5002caa0bb855f5aac2d200b1ac40aa9020a08038a20e3dc9cc38ea0e2942efc0bd9c00e1e018200afcbaa1082410e0bc38f50e0c02eae1bc0e0c805a0079fc382e0e3d0382f0e39c2ef90bd9038a22702a90e1fc6ec3876002f370b1e15fc90baf43932079dc02a10cc1082f620bbdc38e50e3c82c7a182d780020b5d01ffa07ab4382b0b8d8382c0b8d42eb50b8ec1ff907ea49d02b2823c2760b5cc99c1f356be5b100387d0e19438720e1a42d720bbfc036dd90123c378db7432907aa10ca410e09c38280bac498c2a786ba973ca2b056b01f30001f2e0b2d52d41f2d069f01f3d0b2dc2de70e1e02cf40a7842fe5062c42a760e2f82d6d0bbc02daf00387c0e1f838a3079b923c29fe0ac8c4c42faadcaed4b052c81e2d0b88802a100c1175ed431090510a5f2e6350ac1b98d43b04ba5966086810b9e02e7907a8080c2f280b1a6d9728ec10b6fc1f350b5942fbd0a9b800e48c5941f340a9bdce2db29ce810bae019bf102da9531840b042fbb0ba8538041d790b6c4182d002da0363002ee20769c38b00aeb038bd (cond (Nat.blt j 66) 0x16baa58ca410e38019391690fd0179c1cb707b9849099878438750e4eccfd7064e039ae2002d7981cb607b9448c99478038740e4e8cf96064dc39ad5610bbf47101f7e075cc8bc3827edc8429065b210e8107af02b6f0a18028a60a29c2db8189809841d7201e07df401d900410adb42e5902010a0f430a29000e3a81cf90639c8dc8f08e259328ec123c075b5905cc2c1227873a20b041f75002abd0b9b82e7a2c38ba082e640640ab8828eb0038690e4bc192c0e48839a2241f7308ccc80a7902cbb0e68c38a106388096c873a04888a0b0d4db80190c8c1eda732904cccc9adb721281a74310904bc828e4002fb832c1829bd0b2cc397c0a6f018bb229001cb607fa829bc10cac006bb8282f0e2c43ac3886b038600a0c43f6d9601064882cb01a30bbf0307da41cb407fa029ba96ca73a04ca00064887e01d66327002b3f0baa838a3070802ce40e2e42ee00720b7bd95a10b7d4b0e490a0bcc82f310e59038a40b69438ad07af82e670b9982e6c0a0a8a9425d0c6010b10e5882c80254c8c1101b2e4f28ac1b9ca43a041f6207d900319420a04c65d02810af874a20b041f3e001f3c0bee42ce34e307cec2e320b39429ef0b094383e07dac2aa6060a01823 0x40000000f04000007c1000005f0400001bc1000007f04000027c100000af04261d8201098761804261d8a01098763804261d92010987658040261d8810098764042a61da010b98768043261da010d98768043a61da010f987680401d95041000004f04021d898100a87230402a1c94100a987004029d88410dcba980402a5c9c1cba8729042afc062bc2aff0ac802b214370bbf02cb10e5a02cb20e0fc39aa0e0e48ac38790ee0ae0aeb02cf10b8b9f3340e5f4393c0e4b0393b063c4393a0b39839760a1e839b20b5e02bec07bf020b5d438f40aca42aef0e3dceb038f916e5b207ec85b05a01e029ac1ed0b0bc5a800e3b0283d07e841ae307e8860e3d81ee0b6ca84a0438e833a102aeb0b9f02ea84029e80b9c81e6407fcc29f30abc3a9cc424136123e)))))))

theorem ok : empty (outer blk 67 700 68 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 67 700 68 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
