import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code, claude-opus-5-5). The CC8 resolution checker below is copied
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,false)]]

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
  (cond (Nat.blt j 33) (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1006421104019084c10b96418065b2952810ab0ac00ca967042b3298c82410ba96380436a58e0111b0790af0680770aedba950904198291b87a954a05b79c002b42b81f03b698e01a6dc54a042e990601141c13072cba6509050073381d61e994e8107806373a642a0400a4a87b96b04d0a87428069ee58e810a51c54407940740750edb838041d41d82e1c8601282801ac28428960780ed8738041e0d06c87a963a0429cc860106c0eda878069ee10e81a8dc54a043b6e9e010ba8428041d800fedb78041d4e07436df658e810b732180661cc82410dc8738042ea1ce0106787a962a0419c1a41a004524c02e10d015166070edb87806e3658e81b8dc54a07b659424106a0fed9880403e1ee58e814021cc860106645279f4d45560261c8424100732100401cc84810dc87280661cc4241442a0c86010b8321806a2e58e8100b873404372ea201db87609072e9d82410fedb88042e9d0a015ffb728241a7dc54a04d3836a58a0173a962a07fb6a42410eda73804083b962a04372e0e01cb87609042e1d0a0187ca54a07b72942410dca988072a59424183a962a04372a0e01ca87609042ea1ca01badc98a043fb6ea01fedc50907b7f2628187dc54a043b61ca01 0x138f087421804210c860174a952a041b42e9d0e01004ac3f41884a828049261d4c24112507532180402dd4d010b8421806614c824124032595410641630765218042e43b325484241cba950905384a952a0510ba843804f98432090400b965380429b194c824107ab7dc65a06e3719681243b6dd20174b853a0400fedb48043984903cc0372d08100dcb8004483b65d82412c3cc3943903bc1f1507107432180661d0c2410ba8748043721d201242dca062b7da93a072a4c824112a066064b8ca65a041842e150601547321a0400bc0bd0be0f30b87318044a76a1d82410ef0feda880418261d082410b874380402e1d101101b3259482410be437652a047140a65430904185d0b84318042d0c8601b4ca83a06d3658e81b4d873a06d365ce81b4dc73a07b6588241ed8760906a5cc8241c97320904025cc4c173c541a043c43fb612010dc9758065d504241eda960906136a4e810b87548072a4c424187ca65a04372a5e01edca6090400b742180401d0c801b7d964a05950c824107f300984210904010c8401654310906550c4241a54310907150c42419843109040150c4c10a76548042e595201965310907f2594241c9651090509d946816325884241) (cond (Nat.blt j 3) 0x146d76a4281541a90b061daa42c10c7946e06ac1d003b6e1011b90721721f007e783ac7c9700217d17f1ed407b911ef1f04c5c5d0ea1f10e7005c85ec6b45b05bc5d87b02e82e42e1c0ab0aa085e46985e05e83cc01ededafc9b045cc5c400aa12f00654310449c48f2590c24112534b2879d34802a180c102597282c1876ca0b044a42c83f82c02bc00fe076421807259082412c7804faa2e592810edba48045a292e58e81a7b964a04290c86010a74218043d41e42cc4802a10c6010a87438044850dd94681005f82ea18e0100a8761045f9200c854007b150c241c543209041f41842c81f9d2e58e81501f81fc1d551ae0a71a600ca84205d5450f51aa1a90eca988045ec03b295c1075167d96ea5b042bc00aac654309045139103806901ecb07a482e940a200eda84042ec80ed8748053002ec1e42e41e81ec01360c1b85801f81c42d82aed36a4e810af0760b317f3c2ec2dc2e400c5c45f852cc34e1280b63c006a1a5fedc609045bc3715060117bca9760905313013217e0dca84804b0e500c6543042e4e84b963a04b0dcb848072ea58241fca9609045c02ea5d601edfca8a065d50c2410fb0a987dc65a040381c45c0f0e787a964a0612a58e81 0x13e1dad42c140684900c9623045ec90b96218051ed62109048b96983d62b042ea60e0100032d40c1071543760b042e5d5201606d05b43946b46a46b04e83f82d05bc4ec3c82c90ee582810691240b000c9603041d4f0a87548045f47a419889ee3725e810e900edc6507b7188241225130ed63209065cf18ac116bed97509047fc036a6001d98420906a1358ec10ba9848043eea1201bafed9a040500372610123d12c12b171da87509061d6982c1ca87509061ea5968116f23312a0e0082e03883902c801201300b4168037259424117e00c9653043b81884c41cbb7194241c954309045e03b403721941987dc6b043b040f91be1fc2321eb300372e8811e91621be133186fc4c48c0782950c8241307847804a469089c3ac8a06848a48a802301fb22800ca957048a32950c24117e17f063184fb261d424155f1a9a87dc6b046bc7c83b6a0e011f00e583a952a047b40b87dc6b047883b6e1201607882a46a42d41d50c9d82c122806d1a21ec0edba88042fee9f71ac173a952a042cc7cc7bc0008760307261d8241d98760904025d80c100c760307b71d8241edc860907b72582410dc984804372616019854309051344f725950e410f00765418044e0029d80c1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x42e82ec2f02f400097503061da542c10ab0aa01e00a5305040295014100a650104029940c100a75030402a1404100a85030402a540c10a5321804029d4d8100a7546049c89f051b42ed1b5106b48c86b88ac89c29d0c6011ec1b807f43ba80a041b83cc9a0ba82b43b42801f000610b50f61730b622e203a0000fedc504b22f7c026195c10b217f0f31e2009653705e16f0f10b2fec6509048a45f82ea54e012e50ba754804369d52010ea854806a1fb1ac10ee0beda7ec6b045e41d04842e02d0488b844909884b82ecb886e0017e22317f1f81231be12143ba50a041c03feeb71968107013a001a802d4c14100b65010402dd404100b85010402e940410b532180402dcc14100b74050402e0c1410edb808043b6e820123e27423f185c07d45c4c1ee1ea3c6c05f018c1902e00319418107113fb71da41fedc869044ac1f029c6f84d9e1ba0ae0af0e81b60b60b75039001731741c00097650042da597142c11320b76548041c402dd80c1005987ac59e994c8241d653209047886f83fb596010b74318046883d0c860116d52d0f142c1b43ca0b06d0f182c1b4c873a050fee82810a4edc876905d0c6b0490c1a807c07d07e0a11a40a40a5854973b042c40073 0x400b9650804c9d94281437650a0489ccacbf48e9cd98730904ca5ce194281873950b046ed0c9942c132000c9503042e590e01fc96409072590424118da0da6e1b716c10ed8638042e19060186dc54a0402ee2fb2efed964090407001d4c1410076501047c891fe2a31ff0ba0bb2782291ed1a323e22a1ae438750a046810edd42810ef0dcb748047fe61f196c117cb7ca65a047ec3b4584ce06dc89aa1f596c10ff00a9603043fc9b089ccc0012027d1211ee1622310096503042b45c44844889e47b848c4907bcd06e33632107132e12832f1292a62a716b12e1c62f12e3c98730904ae04f4ccc59cae8885ceea02817c7fc02a180411fd432860b046807b8ae402bf2f60cbd0017112c17217417e208a092273312ab004b0a844b44983ae9ce011241232be32cba8ec6b07261942410a865480401f02b52f33292e21230f92e12b622b2b72292b80fa432750b04ae0887261d02412fe3262b8874a50b049e8bf8784bfc9dcc8002ce00853050402194041008750304214c86010087536044840150c9c12bb0b00b10b423027c0fc081dd60e83401be2631bf2386542109046b07f46810ee142810af0f71b21bf0b01240b217a0b32251e30b52200b72b50b80b9) (cond (Nat.blt j 7) 0x100b96340552e58e810edb638042e4c86010dcb548043b6d52015c01cc414100732050401d0c04100743030401d8c0413a3007431604dfcda0dc401d0c9810662ad37d008743404029d8d0100b743404190be48bb550c8241e543209049ecdc8cfc1ae61f552c1321872950b061ca582c12720612b507116e27327408d98dccd9d737207207000ee88dd5b7dc54a043b6dc60171b640a04306c728650a041b41c01bc1b81c8edc1cc1c402fb1f006000806244020c81410084303040218c041008730304dc8dcc8f86c002a1cd013742e800a876304bc85e0994aa0bd01e44947a45e499869c99cddceb8de4e98e9cbf8bfc69878c0006410504019500410b96408040190c4016192e9e543109048fcd8ccd5a71ced9028176db7152813a633133e332d96e54b040987640905106300741050401d0814100743050401d900410b97408049a00261d1c12b69543209045b07a88e4afcb805988cfb7259641275ec9650904b801943c46d45948c859c5a08cc532536337900fedb404cc45c85a05d8cc050feba7804c905baec98a04c90c94c98c9cdb4ba88c429cb9cdb8dc0dbc037636136e36f2e62e71ab16e0b874180661f152c13763752f62ef2f72301a8 0x127d2b82a547a46706436847436d4782fb36e2fc3a484a973a04022b3aa00987570419c8e8c88cb106dd42812ef32e0edb41807b63d96c1b4d853a04023e32b27f36e1ae3ba2af1af3b732c43f27132d46c46d3e43e574a963a04bfcaa03b69d2010eba748043b6a12011602653f433ca7d953a06ebb66281fed95090403320f436d0feba4804223542223642323900eba99508241c6542090759508241140410aa5828122300ba963040b4dc93a07b24c824100c9323041849428750a0433f94331f43fa18d9c7c07ccd88eec7e4fdc7e87eea1370ec11fc1fd1fe00db402e1d501754963b05509d82c136623b23c2633f2854963b04c88ca8cf0cacd8400fe2601fa0e2842960b04c90c8cda43fc7f44807f8dacc990bc0b4dc63a048bbb18c4241364875963b04af2d35d4e8100d8742075fb196810fed748040c96310905c00632100590b76218046d57546d258b0c2c1531630b04780014c84012e032236c542630b041d5086010b5421805d6e592810edb75806ddb70ec1fedc30907b70c82410fedb5805930c8681b5dc64a0400054303040150c14114018c8141006530304500765340409876309041d8c8601986320907258c8241cb63209042e58c601))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4bc8ab92d0ac1084a88ff022ad2d1d52c4f0001d50d41541760b054c9d82c11f422685b963a0696e58e813e40ba5418042e952a58a810ba9858042b402a008754180765f996c1e6541090402a6ed987690661370ec10ac2a72a82a900ac840105d942811761724a14a0011f0ac11f4acc018015080c1431520b050c9482c13fd0600bc0bd0610f42ff0b50f03200064203042d43b50b02f4a26a0be0b62690b70bf2770e00e10e20e30e4008006210504018c80c10065203043a4dd001d949010076536042cd4dd886810261d882414c2f001cc804100732030401d0804100742030401d88041543720b043b11b10d50f84c04d001d95181007643604de43b83bc4cc2f0fa09fcbf43c43cbd50c824136b13b0f20bd3f242c2783651343a84363664ac36736a090e51990e84a919459458c0fedc6590471611633f9c96f54b07fb7296414a2a96c54b04fe90b02ea1c6012bc871950b044f401711fd0f200010c4141004320504efc190c860136c3302e63a1987643904afcb80fb41d02cc2d0bc21d258ec13222e20b507c3633b632327a3352e10ba42180509d94281648c4a9402594041486d47c0be8da89ac9d8a3e1556f65420904cf4cf830620633a8 0x153a014c4dc14c8dc438cfe401c840414240b3004320304014400987450661d042410f3310f0f810bc89c3b4046946a0ab3b946c46f23c3b50fe3b33b20001d8418100762060401d8c181007650404db09ccde42a401d080810086306040298c0410043201061d254ac10084302040290c0810074302043c4e98e9404a74a047c47f42d3f13a746213f3b20e43e53a542643033d3a4248501b44a4612846f3e033108d90dfcdb15854b84ad0bd4ed0d14fcf890d4f8d1ac3a4006d06e00b5412050c8ab03ac4a6d7658e81543b66160100d8a58b182c106600bb45013d4cd13d8ee0bb9ccb182c141b960a050f438c01e44683d047d95042411fd469535fedca69050894b8bf2a5f196c10f20ba974805d06582c12e63b03f40ba003c43cc4cd95370ec1606f479875439043d83d50f050fed9580539e55370ec13300b95418058010c5532d3f533542f0f44343fd3fe00af001d5048143ac6541090699504241743da61f596c11ed0f200dc986052f9490af4fcda3f24384292ec1ee00a875304388fef69f996c1b4da73a0474b03b7b7dc95a0655318ac10ba9548076a7996c13793ee932a60b053d90c80732960b05cca982c12e242f3ea4f3012d13ba1ee59681) (cond (Nat.blt j 11) 0x11e25ae1e3d97ec6b053e021bb4e75214fd014906fc7892d129c032bfedc96904d90d941b0010840410b54108041f12e91f90d10fc5c51c90c92cd2f4fa90c4346d3be3e90eb874805b4ae2003a1932c60b06e3724e81badc93a056b82e8c860150caa582813761a60035754ba4f81b6451ed1f00214c8c14a5015d16ad6a4f4f60b87538046ad3c53b420f13e64215e35b04b15bd5e146446516b00b8ccbed7660e81b5dc83a06d761ce81c983209060cb282c1fed876904f9d6f16a46982ea152015b50ed85480616a5ce814aaa97dc6b06176a4e81006991ad1e0ccc9f91853a9e5b642f0a3832960b0528d6bcdf6a1f196c143b43d00dfd012a4c1d94c6013a250226427f161015b9582df724e8153e932c50b064cb282c1fed9659056bd5e803b66101b7dc53a05695093f14c424147b87da93a0765bf16c1a96dc5b07aff6628152b13e47413b00194dc50f8ec802594d410fb07654080401d951014e7076530804dc4015040410053201053a11ed0e50e8b44e0764308048dc3fc0190c481008643005736e3ec0f11eb4eb22b0f4edcf54b046d82e1cc2010f30dc9838053fd5cd3e43cd48d3b13f95e4ec14810dcebc8c50c7142c1832950b06a3710e81 0x41f8aed898a9d7ed7e869cba8c8cc94056556856c22c56e22e1a626e217650a04c5d942815ec0b97318054f80261cdc1987dc3b05762053456ded93209052e97e2a1f64ec1ea53209054eed3294e81eda9659052f54ca4ca942c163a639017ed0e97f10b0bc402ef4ff5a400b9654055f15e15ed4a53b54f88ec7807f95804b87fc8801c09804bcef0fdc1abb71842413f5edc6309050a0f5f7b87ca6b04fc6e1f596c162f5f63f453e2d7cd228333a5059c5bc2e5d4e01004462708841f6a1758ec107e52eeda9769052c54984e92a01840077985c63b05520c86810a985480405f66305f4073005a05a459cfbd6b4fc450a8753804513c13e361005431166129987d63b045985901a8fb16a84e8fb952a1ce8133e0fba548044e805e3126b4d983a053dc63bb53a1f82f04bd628372d4c82413a4e653209053d14e84f0fb8490bc14ac7953f84944984b16d402dd4d81126954c61b0449c4a12813d44a51dd0004bc7ad3ddd5370ec15305b21700fed758054ad7a14997993b3b65c8241d97ea6b041ac1884b42e5c8601ea63209050a17f43fb262012fded7210906d3298e811e406000a85350616a58e81a83d72b060ca982c13bffeca609053991a003e43ef)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x419ddb6a4e8152d67da86dc2b06a1770ec115bd19fa9dae4ec1a75b93b058dc29d5060106b00c1362d3f91a82fddaea0e81da832090402f167a6b86ee6a700dcb72076e1d8e416ebed976390582cab0ab42983beddb64ec1b75d93b07fb0c82414619865439041802ea196010b7541806a1bb0ec11b60ea8758043721d601450700874932b061e4c86815f60dc8718048e2dd370ec1b74ca3b04af80328c8c1964c32b0589d599928c868100a962306a5b0cac187ca64a07b7298a416ae016b9688d856861db28ec1876a93b04c876932b05d24c8681849321a04a9ad765d2810b8410804ab4aa905d882812ae854932b056c65970cac1b8d965a057b95ed518c8681015dc02a4c8c167fedca3290400b9630804ad42e58ca0100976330402618cc100b963204ac8acc018c4041006320104ac8accad0ad661d842411e70ab56362866667c56400dcb8204ddc987690528bb7258a41320edc9769054e16f56c958d5e07ead3260e81b4c973a04384025cc9c117b638721960b058c18e58bd5857d98988c86988f425283742631a25a5566567014ca582c106cb4c953a07727996c101143a47b0eb0ec0ee076532804014c40410ee5683821ef5382b02b10fa1ec2b2 0x13773ab062063876943b056dc0194c4c100653230569969c0250c8c12fd3760ee0670043212058d16e937300b87108041c81cc01d84081719320a04f8802e1040107137707231cc02b465a35a4415320a043a801d0400174b410a0402e1d181001b84d5458c82810b85108042e544201b8d975a04025d45c1016142cc38d870c82816b86b000c64150440e336f17c01507e595edccd706dfedc329042bc2fdad586ad416320a04381a0000c8410100321060438403258cc100c963507b7258e4133637133736f0863218053acdb4dacaa3261d8e41d98763907b7218e41008653104d994c98c2c157300754310558d5910c54c2c1005321204ae59d57c55dc1affb718e415429e164c868107832d372e1d8e4106a0dcb858055983b61c6015ccd0cd4cac1e82a89d61ee5928185b964a059d88e821d082010854218042a098c21504201754932b042898e82e5d0601974c32b0406bf00b87120402e1c50137200b851004c9c3b6d460132806d07d6730b96518059a8ca5970c868107d3295e75f632107a032e4c8241932c20b07f24c82412e2172876b93b07fb7082417203206ea6b3876dc3b06e1b70ec16f500ed874043b61d6010b86218057a43b5d96011ea) (cond (Nat.blt j 15) 0x101cc9ccdc9d39801d904813dc9402a1d08100ba984041835ba8dc6b043ee9d201bafec9a072618ca41529bafed8a042a18c60100d86320726194641963c51b0761bb16c107ffec5109040a87d96b05c801a72594ca412a7276141dda6dc07a6e17886fd0600620da984804189806f17b0608105d8c281062963a20b04000321000410c8420165bf802594841c965219041d484201435210a072a1d4a41875a92b042e10c201200372a541ca96529059eadf6a5a814bb6a4864184a953a054e48428101fb4032a5881edca2190658e886c100031484c1953c21b0658f086c17da9a125486810076312041d8c42016bf76487a953a04029948c1eda95290436a5920139effb7288241edca529054c6882c187ca53a0400653208041d4c820105321080659728ec1875a63b061d6a4ec1280298c8c148c1364decf2a58ca41019063210804018c81013e10780793b60edb76ca3b0593bf7b476e00dc32505fed9653907b7084241076410806597086c1964c21b041d9442016e70053100042dd04201ed93109061d24c6c16770f9cba9329044902ea59201124ca9653905e8000b93208043d4024c8501769321a04394ed80258c4c1060062009632304ddc1d8c8201 0x1060c95d54c01834063994a403259141061dc1874c942109061ce50ac101c89fea19254ac1b7d864a05fe81b42a190e010b86438042ad5e818700fba87805ce1946810b7310806df590e811c036a1941a64dc2b042e990e01bafed6a06ebfb1a8120700036a1c810fda878041b36bfb268100ed86507fb084241d64ec2b0400a67a5143f5da3b148424100dca25040255094106291ffc3ccb0b4002a02a438580b725ff82ccafec5219041a4ab54dc000dc9360403718c410f300d9325041b4188806873eedc5209051f82d803714d010f20a10a20ba442c32a58c6410ab101e9fd9de76a7b16c1fec531904180a914b80060c0c001fdde480eded92109042c61d2486c10b33bc0764318044874953b07254c42412e70721240e90ee0eb7b201d8d7dc47b1001d81e862f90b74308072590ca417ae01772d0a60e3072073642af2550ca41987432905ce194a81c987329061ce54ac107c720273ed95219041d7fb148241a7d954a061f6552810dca878043fb69e010fed878076bb2628172df6a1a81632a18ca4100186343261d0e41493c54e9cb9457b7150e41ec543290726194a41074ba8dc5b0540765208042b4ec985209041cc842010fba73805cea14a81)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x10054211043a818aa4c19391a81691420f7180137060dbb6a4ca41178874a93b0418b1060a03ac0064ec4a03f58cc0063b01f8b0e20609c3e49fc45300e33a913417d1e6a75dc3b046bc3c9d218c6810f30f50f4005bc010c400116b1ac1a60bc748621a042e995c02ea1981542e9952010efa65d92b043b43fb69a0101ff1f88e0bf0bd0b74711681651a0a95dc2b050c83f870a1c987429047061988000372a5c10a200dca2304036a49810ae0070b60b046a16113e07bd95ec2b042fadf6552810be0e056a0e10e206d0e32b2a190a41d86ec2b0436190e010018715bc009864304183c0ac3959518c0190c441ca86529041984d42e195201738621a045bae1b70ac100381ed91900194c80107912e06f443e83ec3842cc842010762108044c66150ca410a70a81260787aa1201220b01818aa242a82a42966190ca412fc87d964a042ea192010aa0afca86219043a840018f30e00b65a20b8c986219057a82cc2eacf618a810b80e70e20018a23360a20a30a12f5ed95209076a5482415aa0a30a44429e1aa55281da8ec5b042a00060d84ede9818001948581060009532504e9403b19541063881c04c5ed03c82060807060894c8182a07506f0315084241 0x468868c3f41924543c21b04037149810f90ff013e9566e00dc982043f726201066f41977065bd4e171701320b73208057fedf725281943c52b06df650e812003fb1541dc6fe5b04ef2df719281643c52b059bbb2590a416327f4e542109040fe5210907f950ca41d94e52b058b61e5086810b9642805085942c1005ac5b041419650018a4061e018a7066a991aa062b5394d84192d987c52b0449c3fa61f716c1d96ec5b041961009949980258c9c15681ef987632907b258ca41963c52b0658f28ac1edc632905dbddc1dfc193a6bfed96329043e5f0087647041878061e4186d0fb8748058ac59c7060dd394187a1b0305f47b418e8060e03c83cc01d88481863952b041975063fad3618e811e31a408186816516716867216b170005ca1ea54a81061c03e401787418650a300fba84045bc5b8186e0ecb76dc2b04196f1be17fa93dc2b041986ec182916e3f43e3172062fd0dd88681342d0c8201b4d653a04a1a91a61438cdd85803844cc02ea59810727ae3f69a81eda6529040da9ec2b07597b0ac1865a92b06e3fb5a8106b014f83c45fc684183e003d801d0c8c1b43dc2b051a02d0c4201ba9dc2b054e61cea4ac1179060e00066006542604584588183c) (cond (Nat.blt j 19) 0x41a3b7018fb063f01f53f47d15067c86d803714841580066943105066a819771c01c19a4b7d965a041825543621b0402dd5101ca96219041972874962b0400609018f10619479dec82ce1e995281066b019e5487ef2a5482414f2065b8a065c06d32a590a41ba9dc5b0419a6005b82a16b429c0dcae54b041a2a965a50b05086942c13e687ca42a0419b100186d0659659314ac10659801a1dcaec5b0550f28ac106886dfb15281a54210904193f00192220025948c123f5660e816b22f22e067fc8d498e1ce886c1543a21b0419fb066d002c02594941965c92b0488818fc965ca2b07b7194a410e47ee063b0186a066c019b85a1ed965290419ab1a8065a0553e163873921b043fc032484c11a026bb86d92b045c03f06c83ec01a01a3006f018b256006f57b06390f1be0ff120b3dc92a04300d9655041b1a959067d819b0066a04a06a403ae9f65ac1b3d962a07b2588641962ca1b047060f419a31a41a387d963a04684032548413f41a91681e50ff0fc1a71f7edca1090432a55201952a10b040067ac3e59e86ac006294014840414a5064c8b00dc96104197654d963a0419760fed548045e7b5484241062ec1977007431206eb6a62810678fb261da41671 0x419ee74d952a05d3658a811a7065bc19ff06adc196e771068e219770ac10b81b61b5182e807611c9d97cc2c82bbf2594a411f7067f3fb654a4106acc99ddb4036e1d81068cc2d06cbfb6486410b5865d92b046bc0066a019660659d5a08fc280801e7b07c294798180187d50842410609019f006106273906594b068e48f41a3b06a8988c1aa40672b4309493141aad068b89861f72528163f1e677687d942a050fc2a1c86010019ee5fe0fb0fa0088ff148424106aa003f255410689c1aa603f258ca4112006a907fc1a2506a9406e3068b9ba83fc7f80067f402a1d0c1067cc192b06998187cba7c54b07fb6a56411b81b900943250481f9069f43e8031940c1068a03b658e01067ad0c01a28ed9f54b0520ba721805cea50a81a7d942a041a6700186a77152810ba94380400fedb38041938068ec1a716fab87d96b04186039085482c177395421090419c6a0015084c1d542109042e419b07e5066c4371952010dc95480419240e4067dc1a200a0067e01a2e066faa1f152c11fb067e41a60189c01a651419baba9d54b0419bb83a942a05086542c1012068fc0068f49c920018a210182e063ec186f1f10669def02f4f9019f007c061067c43fadce0107c10b)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1337fec965904bac1aa1062d835d9520100db765041fc6d82e86e46e81aa5fedc52907fb728a4106cc8e84d88196f1df9de881b3b0eb743805deadfb65a81b7ed86a041ae40a40aa863d92b0618f70ac12f72b7001e01a7417236a07b2a41beb64dc2b046d96068b419eb067b17b610e54ac1270069a09c48a81a6a0782bd87ed96a043ad90e012712700e872180403ae5901068a8ed96a043aa10e01261ed90e8106336a2e552810c1aaf7c036a19c1649c09c40069ee1e990e81da9fc5b049b7aff69a81003ae1ce010fe8738061ee54a8100feb8407ae7f16c100014841412bf639521a06d9770ac11eb87b654a057ec1a6d06ab81a7f1c1afb2c1a7c0ea87380402a1cc812adeafc98a043fa9ce011eda7ed96a0401e52b4064e41a2a7eaa7b654a047ac8e41a7b1eaa65dc2b046d86f87baed96a04006bc4b731b73dc2b0479c29cc82011e5a7b653a041a7506bad4c43aea1e012baebf26c10b85218043fae1e0100b865606e3b65a81008a9ce1486811e6b85dc2b06a1770ac11e50eb85480549878baff2628176b341fc03ae9d81a7ed86a04043e069a81901a6b2ff150ca41067f43ec03f19541ed9fc5b0571fffedc21907b5ff1ac126e1b10ed7438048 0x418c193207b233012d05ec0194c4410b753180426a8793c918404f41851c9e54c50b41bae20680ff41b2246f0003721c012bd87d965a061d328ec10ba8758061d28cac127352b42706ea02ea59601ca9643904006395197fb258e414ef874dc3b0402dd90010fa0edb6480514e2066d05ac3b659601101ba94ae1d9e418d2a938ccae58f082c1541630b04ca8fe80123fc9642907f248424106bbcc9d0f0fdc04a80ed8658059c92f13e43fc7fc1b41a01b793e80659c36a59601066d41b25a8d965a043067801b7d5e3067a5521886814a80292e18e81a4b753a049f661d4ca412644243ee0019a50076542041abb063c01abc777068bde941a310f61f6068c01b797c1b703bf3a0066b5222307e23b0eb6548041afc13255042413ea26027827600eb864043842d5f1c0009854104800fed93045004310204f95d214868123a0ad0ae2720af5b42700b07fa0bc0feb748042c02c407622f55bb3663af3f81cf8852f223563f6484241600543b6552010eb75480654f70ac1b75dc3b04ea4000dc92604ed0ba05a8f2ea0eb74180400054323040150c9412f0428007543305aa14a1ac8021d510176d6e81662670054315043b418770b3065f43fc1929067d8196a) (cond (Nat.blt j 23) 0x1070c019630a74108042b8ec8be03888cc3e5d2e18e810018f23e9c654329041af5002e9ff81cd0444a7b965a041bb10709cf9b2610ca4106bc805350a75318052c02b4053f22e1370ac106c88606bd4c32bc985439055601c2474ba83a04289148a803a41bfa4690a3067a01a3706e9df96a0f70ac139060c8281015dc5f49f43981bf74660a0067941a3406e902854a598c28800b946c3a1fed9209050c261f086c10650b853180402150c41141d504201571854921b045d89d98f02fea1764ec106fbd0f81e019bd068b01b7c02106482c10ba841806a1364ec1141bf4073864dc3b0422700b906fa90e41cc19b80689c1b7700218c82014a94f4062b0016d06c4a806cec05210ab0643208041d0c82010a43208049e11c0010c8501004320405da5da8dbce981a274a726300953270419f17a900c9325041b306c5d81aad7e906ec01be60fed968045d819b506f9002ea1d810ba765804a06ca0026194c11a54fd0869c1afb5276b44ca990e94f5553e1ad06eec006be0e37a1d0bad5370ec1117c90d54e4d948f48fd790cd4506ee499b2a484241863a92b0402a719ec803612a71e12b732d001dd0a8cfcfbcd8044300019a5069c819e60679c1d950a01 0x1524438651a041b69065a15ff2a54424107122bca64329041c631f5b8da64a0613654681620001bfd06ff01ae10d5e802ea1c0127e06ff85c49d805a100b8732041c2c070baa3658e810ba831804706d8c5d87daa1b656c1105850a42aa10e486c1831920b055016b47850e188681180a8d964a06a36552812721ee1e5879521a047e40380210c481318520a050e194a8106dd0057406ce01bbd0b70fd9658043c41aaffed932905fdc036e4cc13ef754b93b044d9df41c2956c5ec06a0640629818a80618c183d7f600b8546041b270b85428043721520106cf01975f654329041b26741bf9071bdad43ccd067ec8d01d0c4201101c716b5201d87962ca0b041c3a0719f2a5882410ef068d01aa306fcc04bf2588241fc63109054c5882c107085d963a059c2a1718ec1853ca2b05ab01aee12efca9629041c3e001bae843962b0550e58ac184d962a0437210e0106bf43b610e0184a962a041c60edfa98a05fec03ea594100fc96505cf7e9884241fc621090613298a81a84c62b040372994106af81c2fca9f65b04006ece9ee1528106ee0196873b962a047d81b7c00ab01b7b0065211047d05a01b6d069bc182c008542104c1c1c2e601bb85a8206b8029d5101))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41cfb4b9072981cbf2a596410e106ea438c037306cfc1877276001d21066ec6071a43b82f5006ef03841cba0bf072d0437206cf8025908012f7438274071b0a981876073dcae81c70072881b3406ccc1ca4066d50821950b04d0002590941741bb143536f069cc1b370739c1cf42b7071b41ba706cc0006a94e141c0d49a06ecc2881bb40bc081cf307399d0ad060f00071a0b902b41a41c665e8060ec9d729904241072b48fc1b213654a8106300da41b354312ef26c432071909fa1b650a81061b4036e50c10086212041cec73b942a042ea086012ad087320806a3650a81071841c7306c941c750019053884b106e9c1ba8281ce72b9796f46d49a81ca3066a48d57d89014f5bf8010840c1006421404184036a58c100da9610402a595410fda9880481d2a81ba006e8430738165d6d86b898c1c7c066888b97be1b654a81006b4183d072c4928c5b4fda520904a071e6e1b696c1317ae1b714a8100b893a46a41cba003072e53a0f341a16bc1bbf071d6e3659281006981836072a8afe59328ac196ca52a041b75064065d16afe9484241521ca0b041f190f28ac1071bbb73e96c184dc52a06e37192810b842080400708f2a5946414bbca9641906a5b14ac1 0x1065ecbc81d6c2eb3eb073d93fc8d0a86e7715281a7b943a0406eb065f819330fd963804bc018eb06a9019a1070d002550d41654cc036ea4410649423ba06e99289284af528c19f52ef075981d01cf0076073989ec014bdc036ea0410be0ff261da412b30758d49c1ced0600738d3d81ce9001b790c4072b40073dc1b74073f58c5707394cd962292a907594a9c02f26390ba0e21c012f06643a962a049cc9072fa93658a810739c1d3d2661f192c10638319084241001ca70939ccbd38488892019f606fd11f41bf547a00222a13406fd01d3906fcc1ce306df81a6f2070002a10c8106dfc3b690e0114406fc01bf17f206df41b7b073801d36bad964a0419e4062e49ee93654a8127c001c2f4f53f9061d01d36072f419f0072cca9c44b8338010d01a2aba8d96b041cbb072c41cb74e2070b418720a7310804cd50cc798cdc006cb5dd41b7b00dba7504844032a6081066f04a11a09cc1beb06db49d4036e544187b954a041ce1b8d954a041be1082843b81c750018c1aaa5bf16c14ec0ed2f30eb4c00ee071bc9df25be96c1c96fc5b053a41bbf06c2a2fc95209047d43981be218be4de419bd5f4fc64329041cb907d06f06eeaa1314ac184ca52a04187a) (cond (Nat.blt j 27) 0x61d2e4ec1075d8227d6302765f4566060bc6d56e99b002e732da4b653a053816e13899a92a86cc026553086c1325b93dc2b06992e4ec1a74b93b043b6992011462e92e44a40ea654805b8c03aa1901009941843fa9d2010ea741804afd4e49981af4cb9210906a16e4ac1015832d50ca4153e00643210419220679ccb90b41be5074d532bc0ed9648041822694e94d0633f127155c41c67741c686b14ed5600ed8648053b8b84036e19c107b27b074d69ed90e81001ca53a546f063a81d335e1556f852f2003b6e1a01074f402ea19c107c0c1ca23a20639ee5770ac15bd5f55ba015a01c3e532e548241db5210904bfda9938a992d4ac1db9fc5b053883a990e012752a90fea878049dbabf6da8126d002074c81c81c4bb4b90de0be41c3600cb59d03d43f42a1086010d49c207490506efc1ab0001d7943f065068a05d01c33063f4afc18c1c342e1064066013fc3074881d78565c986429052e40141c72372062dcb9d6b81ad6ae9ee552812be06ef03a9d0e0100a7434051981901d764762b74772e1475014d81c2c00c5203041c2c6752625241702a6073e400764208050c0f8c1baf004320205094c8281062b41c270065325052a129c1c27065e12a419fb 0x12b9263084320804dd19f08b14071892e13c0d881db233d067c08b53e5920c868133b00a8640041c802b82e0061b840d6c0267863c67b061dd9e5889ad002e10606b3734678401c3e4b4076b93b00073c8197a5b363e5ad0659c063a36e081c3c4f7075e8192833c076b0cf4d94cfdb36152701195da92a05494998dc4606b8001ae37321ba81cee065d81cb752b5b15fc061a03e41871072e40210c8410caf99c489d8d98d58e419621a05a817d5aea8d953a058f12070dc00d1070d98ecc356b1484f5a65e136d262065801e2206af218e486c1636005fc7fccf41cbb179438521a0521a20168d6e87f01dfe1c180aa0d919b04070c8036a4cc14bf076847f0f548320a04183f002cc574ba93a053e402a4c94136423906b1c02a5060ecd33e287070b2e36a5a810da9548053d72a54ca4100a952504cfd9f48d019998a192486c1003b6a6201075d4036a54c107588032c1f80086523041aec748653a0579005fd060e178c214c82016741f463963b624071d41bff075bc05b3075942881e01d34607f47f87fd5bd69888ae5770ec1069c81de60728403b6e981070a03b6e9a01075b81c7e075accd01de72003b69c81a7edb6a04bc0c9a9d370ec116d27216e)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1079901e7100b981daa0638c1cef262073fc1e7026301ac41c3d0799850729c40029c1a271ac074880071d81b3b521760b042e1d4a0101d0e54ac1543762b041d6b0dc9748041c20075fd1a41db32bd2651ff073981b35c97f65b041e6f0018fb2a006ad83b6dca010edb738041d2e069a41df600b97220402e5cc8100b9752041ba0009872705ffc19ef1ef070c41cfe071c8ca8032d95c1063881c722ad2ef0638c1da93270fc7244e00689c1daf6fe07e078b01c62137598a01cfe005320004014c8081073f661484241073d55e56e02ea14a01066a57a01a6f074b0f812fd381398cc4ca03c0ef4ca41cac073f9d901e3a6a9070d329484241401df57381b9203b694a0100da85107b63f16c106be42c8308606e3a4001c325a31be1bd3725a45e836d5a5012b81c7a0064325055d55d07077880071bc46740655e576157b155e01af5071e01e3b57306b9c00ab062b15cd7901af40ad1403b6a541edafc5b0418a1b694a8173d001981dba076a0cbccc02071cd5b95c0f80ee4057232257b575325b8eda6a04cbcdac00c6a0ff41da5018c41d2b37f42b4f01704f163e101de587ba96a04699a9f2ea54a41076893c96f01cf900ef9c94b0a00628455bb071 0x10e874280403a1d101974210904ebc2e83a1086014b30768c0079901d2e6b000a8744043aa1d201078b41d2d16a074ae12e54a81075986dd5850fd0a858cfc3abf6e28112e001dba076ec18f407adc02e1d08100eb9840401d90881076881b82ccbd5d901d74781d770a76528042dd94a010b9652804019509c12c3b08072c01da76a4069a82461073f41cfc4e607ae5a981bb106ec01870078f118d4c44436421014d14dc1e2343553d11080036e54c1a7d952a05b460073e41cb500e80f8c1a6a3690ea7218041a663b8a7b952a04006995f6be5310e642f3fa3af37debfda8a04d94016e430073d1d073cc1ca707ac01d7e0003b6e9010c032a58016b7279073910c85ac1df542b075a81ead061910a81d2f075ec1e3018000a9866047945ec1d79150cc6074909c069003ea5541fa96509050987c01860078b08a87c52b041a21074c41ea21a90149dbc0dc01ea100307a801ea1060f41e2987d962a0431f63ed4220019fd079c41ce1060ec1e2787d952a061f294a81ed9fa5b047a0047c6a106190025951810096536042e548601a4b953a0719484241a65210907d9484241072f07079e41d67672185068e0197c1018b725d4e58ac11c02a5d501072d41cf8) (cond (Nat.blt j 31) 0x7a9fd96c12421ea0ef0f1068b08068acca41f3701f1104a7ed7fa6b05832332874ca62a041f34326003add0e98ac10ecca62109065f299681012c89f52cc1f2207cbc1a230689039d280c47f974c62b04bf40073fc1d6052f079f01e7806f07ac41d3100ba842054fc1a0af803654c0100d54350418c1eec076d01eed077801e2d0b974380421d0c6010dc7438041dbf2c5076f024aa474475477479478005974c52b046477272476226edfc97a0405234e607c8c1aa207bd81e78075995f55f8006af82a01bf526ffa54329042076d93d55f01f2157b06a801e7601d3294a81201a7e07bfc8989dbb7f29e8147146f001dc3d9754a963a04bb97812f1347f081d394a7079a88901db3577076c400eda54804f06ad81bed062dd2a8d4ed07c88a075801daf4f574a962a069d314ac106edc032589410dca738050c5942c1921c50b0421cc420173a921a04046e4b3421c50b04197c4a1a7dc42a041ee7001cf4076941ee60768e9f72528146a63047c47f00036a54416a7073c41ee30003f714c146d4374bc07499a941cef07b84056a46e56d068078e4ed91ac3861f6a5a815724354ba074911de1f654e815c1ea907af81cec011ccef43b65d201569064 (cond (Nat.blt j 32) 0x1075e81abd079ec1f2000ba742041e6b07a9d1a47a5518c828100a6545041e7c131b7da65a041a790b75218041d224c6ac1e39076c559c192e4ee381fafa95c62b07f2a54a413f61e2876921b042e54c20110025d50c107b89ed61d770ac1078e01e28001977075844e14dd84281ca97629072a5842411c025885413731ea5ff1ac1067c0db8037447195ca62a041ebb876ca2b041eb8547621a041ef036d85d962a04da819eb36900deccd44b8607ad65d50ca4113507ac3261d8a41876dc2b07f25d8a4107e881df80002e1d8c1075e18a41d79130078841d300dc754804407dd8da11941f69067753ca2b06487282c112e3e610532e18ccc00699cef06a01a680b9531805d0e58ac1743921b04cac210c420132e00ebe1da54ac10095320061da54ec100b9530041c7306dfc3b6d4e015f50b0075a81ef1075ac1da2070b01de800d8761042078a03c95a8193200014840c16818690b307ac8193000d9654040259498133c0f00f10f2071be0ee54a8184b953a041df70a8320805da0c8281077d92c802a18d01a8b953a043cc1db1075882e5d4a015700ba7528069f6596810c1d418c1af20da7438041d770f20f50f4001afe277069885c803fb6941 0x107df42b800b17e30ada4b873a041f7b079ce97658a81bad965a042e94860100ba85f52b02b81e377e74370a80da8548041f7685a962a040077c51e5110507a8870a0b05e804e842024807cea1d658ac1077bd2c11dfe61d4a4107dc436a1d201471079f80361d101edaf98b057a028260d84318045ccee493bb002806d01f2f0a20a3079e82824002801ce81b307cc80075dc1e2c07bed5bd7fc1c01f64078d81f6a26806ec14c29db70ac16a36ac412f801d0c841cb6432905fda9cf70ac1475069a948c6401df75ad07cb520a43108043079cc1ffdc98752905eaca07bbc0873dc2b041a41eed2000a2078f8014c40c14ee07cf81df30076512058842e9d46010ba7318069d770ac1317520a0401e5427181dea077ac1e2226453d0739c5077b41f6d12d07696a3b6da81875b93b053d41ea284b653a05f9805f87b8074a82e9acc507a81f94007b941efc07db402e190014634f1101e6223e875dc3b054d81e7d07381f888ae12994e81078a81b7a7b4076f81eb503fb61ca4107fa0036a1c41c987539041eb1079e1aa5ef41e262260002a595016b3077b8036ea581bada97a041d391dfa41ea4004d002ea584106df002a5d8412f52fd00ba7650402ea1941)))))) (cond (Nat.blt j 50) (cond (Nat.blt j 41) (cond (Nat.blt j 37) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x50e1d0a8107df81cba12e063ec18a32fd73f0606c04b8141ab41e2074b81f6507285cb01caf7251f10c186b581879781ef876e2f5081f3a5b15ee2707a2001f3a1ee4ba01e070bcb9dd981f33081f3807ce52e5fd46fc00b45ae001e77065fc9bc02ea1dc13f3079dc1caa7397a716a07bfc7b21daa4ac16f9dbafc9b05bf958588d99818a54b407cd01f337300e86548042601c292e10aa5a9003061c418ba0ab2074c5e16a00299508101d2994e810a95a557c43a3f6da810fe8748040603a1d520100a752104bba5dc2b055fe12e94e8173ba53dc2b04a063e1d2988681087410804007be4021d0d81743a92b044e83a1d0e0106e9e1fb69a8116d57673a621a05ccae9b70ac100029d90010a400a97650402a5918100a9540041f49b04079ac1fa30c01d90c817c007a941eee07ee81e3b078e8007bf01fa10f10a4241e3606d941e37079b821d4860107acc2ec6077c01caf07ee01e38bad954a0599802e9d001075dc1efd06875a962a057ec1be807e881e6e5fc5b73ee75a963a041eba4a20e23ef007a02c48ac1fa007ae40258c941001fe9175066b01ef856c5f707f308a51acb07d94025d504107c987987079a44cc2078f028354e2069e41eab0af0b3 0x10a1a41ea10a873180448e1f714e8107df890638c1b3801bd4036ea1c10f60da86480470fc1a99770ec106cd004ed07dd002190d8107c07790021d8cc1062f01b6206cc531440a7071cc2981f2c061bc5b81f2a069e94c7082c107c8e9f714e8107af83bdbb40062a830a0f4acc28a70028302b1063cc1fb4063d4074a951a05d2a54e810721ae541c20b041bfb0a2a078828ac73a951a040061f01f72181c202762771cda082403150941070801ce61f873607ac8aa98fc287307acc7cc287407cec283507d9c287f07ad41fb4ba9c54b06ea714ac16e21a807d9c6d402276e11c187807db801d9488106fec9c49ca54b082c136200753250654f082c100dc524041bf83f9072f8fd87c1cb8fd41eaa070a01eab07b8828a907ccc1f2842007cfc78c1fac07b998d01f613b107d801bf20668405fe3ef07b94da418b82a107dcc7c002f3280325494107d9cca0025949c100c9321041f6463f07fd4196407e997e8fac1f39081ee1365062d09f41f6f1ec00af1dec307ce4bec1838073881bac068335a74dc2b0428320a1e9d981800008643204021d0c8110b88282f2ec2ed2ee070d830a872a01fec4c4067f5f35b42ff0b50a5060c806af0778432f4060c4182f) (cond (Nat.blt j 36) 0x53cc4b4287f1a0526002c02a3fb254a4107fb43c429d48601063804a55a401230c036e9dc11ef6f3079b81f2e07df01da4069ac1ee50a4bc1df71372b517b001cbf00eda740418f8072f43b5d520107bd01a7c067ac19ec7a807184283e074ec0318c9410a1d81f2607c9c2fc7a63dc2b0612e98e810e70bf53a621a042fc21d4c601066cdd4f70ac1001975068a4193a24193d541620b04e0bb3c007bbc1fbc07cc17a0b801ba107cc55b16b82868079f41dc0371890100dc6260403724901065c01a2400d9622041d81971b54c21b04d8c031880c1965c20b0419b6065c01d35951c20b041a003b7294132d0a3d10c81eeea54c21b047e8189bd41ff5669965c52b05781507407d88607bd028ae07cac1f7c2eb07dc4db419b8064b419fd064c24c7082c10c28750a2fc1ef51e6065c0badc901923078d81a01b77063c4193a0668defc2b81ca874a931a0400f100da870057b8a01a96e1370ec1076802824062f01c2f065941a6736666323c22284a951a041ca407ba01fbf7b707cd292e546810eda418042063a4193212812d07da028f2001b6e06cf5fa4d953a043d01aa5341fe3987c53b0440a3bc1f65001ee707bf81f6f07d901920064881923101ee9 0x1531754a93b041da20eda75804f8521c1fe4681f7f6c28ff71e0a8752804196a11e72152e4ec1381a3a0edb858043730001af70a1c4222107de0182907de45a401755b42ed16d1a6064b81ff50a5fc016e060e490a1bc01d4c9c11c28680a5e8036ea1413c1f7cc98761905ca89e402e95101326543761b042e90c60116500196d0fb3211f07f00a2fc00729090a1841de8065b1e8061c80a1981a6706bb105cc828107db85e212e9ce81001bd8b419e0069d18999074876c20b05cd0e1c5881ca026e5eb14283d07790196806afddf03b6a16010ba741806152a4ec1065a01a6000296b43b068b952a18e81075e4193a003b6e960107d9a952e4ec10a396a2e596810a54108042a1d06010a85418041ab9064b478c19fe07db9f801d2d064fd6fc0754921b041abb1bd0a1bdef878478d51d8c68107dac2963065d55ac1ba72ed4fa07cdd7902a14c6010a0b54c5d82c10a4f85941fa107e880008754004d0a3981f3a5363a40a2e829d50a01069ac29d502010a2e41ef006ad01c645aa0a0d49f01fb300b8540041ffe075c9bf456019a9068f42ac031884c1654c21b05b3e76fc077fc29d482010a4e44b9ad84f41d264ef533003987c95b041f3e0a4dca941f7a)) (cond (Nat.blt j 39) (cond (Nat.blt j 38) 0x15a37b15a52780028343280a0cd1c9ec21d8842410a4d4df56ac9d01f7d07e816b4df81eb20a7b4dfc016506533c1bc06006d8c0190c9c10828b60609829e807ffd2980078f02965159a81faf07ffbfb6a4a414a476666516d07fc41db00a1a81c2c07f881bef77806cfc2e14c2013710708d4dd882816fd57b1bb001da233d073d81dad0a0d02867574070a428a807efde9ddd41b3c0a6e95cca0a3d4dcc1dab0a1ac33726fc088fc292e0e52600e3070a8f10023d2376ab0a6f0007ffc28620a6b829bb016948e3ea5d82415a836e6f8a85c62b061729ca810a19bb729da41fca97690429b5018a8283357f5a0fa654290428ed5a50a6cc2225066f86cc286257600cf8d801c253630a1842ea54a010a0f9486582c10001d509c1075f0283c155e4282d06fec8d48c028ff2313306ed0a4de9d484241362ca72109041ff00dca75804297e015d803ea5d41fa976290489be9c8424122906ec0293057557687ca62a06a5f18ac15770a6940072ec1802878141d69072f4406098c901a2c06abf2a1d8e4106be02822fedca390428310a6895940075c4282b0a1e81fa306c8006292a53ad07ef41af6726076d403b84bd3ac00a9652057e03b699601067071d81caf 0x10a0c41941981f710778e9f71968101bc81d3c3e32af075f1d2b0009762304031d88c10a4f1c7f322efed962907fb718a41302a10c20168adc1b2f3f606c84286d0ee0a0a41f71702078f8ca9b32c74007881a983ac1a2606bf8000d97650403661941061804941b2436e0a3a0296d66706facaf56c9a88286000dc956056c96cc19a1798bc02150cc10a2d458c1f266e65fd0064323056da9950ca4116207ca028b2641e780a68419fc0a0847d81830119dc1feb39b9c1d3406bdc1d382f6322543a92b04a8418e00a4c01b26c974329059f41af7067f40076fcde8a2a507cfc60a5ac489d2e58a8176c5bf0ff0a391edc1d227e317c1740a2e90bcea89ac9f4361d520176900d876305d9cb8d7997949a9d7298a810a7d97a0007e9df8028fb2a70a3d81d25083d56d16bd6c029e80a7d40ca7532905d7658e8127e0ed6e12f50a7c96d403aa27658287f019e59a81fbe3fd28286e0a1bc90769cad81f350ba7538042d8ea01d619876219049d550d882c17b80698c1af7768430a049f81a270b5631c20b04bc02e94c601a5dc63a04bc002f007de429397b32e11a8075f818ac06ab83a800a090876d1743a007e801f2c3a21b83a10e7089dcbbc287f002937) (cond (Nat.blt j 40) 0x10a0ac3077e02a6c37b5e75e696dc52a057a000a9de5b7296815ed43e7647f996da52a041cf54674ae0198d1621c50b05f8c2a660a9edf921f729a81073c8d892ad2feda65904097dc62a04949f8000a4d429ba070e028ad66c62607207de41a21edcf65b0429224cadc1e322b83ed2b907d07a9828263840a3c81a3b73e9ac107ff41ffe6322fc63a075d4d9829243391c1d3f0a9b0afd8fcfd8dbdf7bd74dc52a0400a1825f7196812c1ffb62f2f9075c8d8c2921a9dc65a05284474dc62a069d318ac17b73323696346393330a9981d39018d1887282c1edafc6b05ecc2a367b40dca65805d3698a8133100fe81d35331074d01d330a980007fc029b064182a072e803b65d012f00a2f44e428ef081b6813f13e5fd5f85f90a8c42a3e0059c1cd7f1d7718e8113c01b91ad5207fd043c02a60d8106ae402a10d010a89c28a10028bd4c1fe9543c62b05480cfc70a6ec283bbadc54a041de00e80ccb828ee329badc97a0402e43ee3ef975c62b042870154906a4dc52a0400a280dd01fed2e10a1fd2f81eff875c62b04fa90dd486813ea521c60b042a3757f5f70020a1f0dc01fe90a1ec28be07bedfe028ac0a5f82a362bd3e83e7001ea70a6c01ffa0a0c01d67 0x41e6f0a48c40a4880125b714e8106cb41be11fd06bc81af50028bb062a41e6e079c429aa0a2cc1e6f0a5a81ae8963dc2b041aef06cac0edc530905e8661314ec1064dc29660a3f01e6b0a3ec28af0aae029a60019336763b90a595bbc1e6a0a3ec28ae0a3e829a50a2d81e6c079a4006ea08d95a406be0b10a5947cc9b81fb67761f406ddc2a720620a284296e0a3881aaf074a41e2c0a38c29fa0749028a5074a8292e550a4036a5881076851fc6062d02ea58a010aa8c29b00aa9428fc2780a8c4ed69f7192810a9e828b00a58428b1067b55e02aa01fd064982ab4964c50b041f69217640a04ee8183a00ecc29fa96dcb2a0480a3b8293d0c22720a6ac1a3b062a829aa301b2806bf81bb206c801ae21b306c8828f81b433a0a3d87c01c661ee0a3c01e3f0a2b07bc28ad2bd0029a73a00a3d89c92802a2b0a9d428ab28077400c652304032d4841061fc29a706c90df49bc9a74b52b04372e9e010019e27fe0a7d01d2d063ee5b710a8196dc54a04ec02aa700fa03061c429350a4fc293e0a68259770ac106bcc1ba706bd41ab71e706bdc6a4076a0aa9018773a51ee060a4ea41f3b3a73ab3a83aa0178802a594c13780a4e8297d0a4bcdc8dd0025d0941286))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x11f810029d9501065071001f211e817b67f1ac1fc6542905bb4286aa5dc62a04bdc0077981eb7853962b043ae952010a53208041e2f010882a690f22750638c1de2701d7306ee02977781c2307cb4f7360c29ac07ab8296207ac429610a3d429ec07acc2afe07ac0df828fd0a76218040fd9632904185e00fda95041b6a06ff81b2f776301b3106cc831b30aa9028f8a5b964a05bcc2a776f61b633206bd428af1b51ba0028f7dba932904c9820a7941ae207ab01ea90028ed0a2f86a47c216a5928100a753106e9770ec1094cc19bb1a70a0c83a800fda75804790601ec019f96eb6e8074dc297b307a89581b6006fd01b250a76318041b271c2a6d0aadc28ed06da028ee0a0d45ca743290769d0ca4113d1e075a964a0400dca748045f83c8384282900698287f0e0001efb0a5d81e7b0a2fea37196810a6d4287d1a90ab9cb9e17718e810a4a41bea0f60a4a8bb40202973079e028bc0a6cc287b0ab951e02928078c4292967e2ec00297d0a3c41d380a8a43b6612014ae074e0293c34f9c8e81b7d965dc3b0659370ec106f981d61074c01b3b07bc030a49dec829be00c952305e7a806cc01be40c18e61e50a5918f828bc2e70a2ec1c782200a6d87e00182 0x6a1f18ac10ac8c2b3b1429b5feda769058ec29a806a0778c7803364062d8d9ee369d681014a948d49d0e54c02932001f2d47ba8dc97a0429343025281664375976aa60033f1600a4add5318ac198dc75a06eb71d68107594da57a5dc72a04e0003725501060e84802cd3e93d800799c1ea2954c63b06eb72568100a078c83b660a010ed9738059821960b041db167ca8dc75a06a371ca81754c61b05c87182c10a3e81d6a12f32e1344ef97dc52a043d005ca153d04c908ea3714a81975c60b059d0861d428100ca04a6a365d6814c1da6334548721a069765ca81c9721090401370ea062b539138000a4ac1e128829fc0aa85ebc3241afb00dc6540429bd012b14903c42970fed964907fb658e4112bfc65439057d029e44350a6e828e20a1f029610acd829b80a4c9bfc2e950a01854962b042a22075e8292f0a7e13805dc186d0160a2fc19af12507da029e14320a6dc1ee64340a4bc292a0a4b82a210759c7b820a5d829770a5e5bc9cac293d334002b320a4d5085d82c107cbcc2428e71b207be1d5258ac14e34bf061a5da0297413fb65da412eeb65d6816f7322300077c41ee20ed97580661718ac107b8dbd01da6d97fc6b04033107fc52bff194c641) (cond (Nat.blt j 44) 0x42a774bc07edc29a60ac840501c8c0c29e90aac82b200649c2ae185dc62a041e347b222e23e002a6b17b2347b4325d298ac1975a62b041eb757e0b97508042be300ca977069d7182c123d06c0b972080418ffa72c60b061769ca81225078ac00a9aee36a5e8107ea82af4002ab385ca62a0418f9001eb207ba41a38a87dc5b0401d50881077c53fc286b0aa881eb6074dd4dc1fad0a9c80314c841071d81eae3bfb6a5a4110031949411a54260a9f6df6a56811684262210aecc2aed07a9801ad106b01d22078b7fb698a410a8c060a9888653ca2b044fc187f0029613af77e16c421ed8fc6b045b02ba100b7654042a2c87da65a06df729a81ca654390402b65e20a89c2ba90a8a21f7256812468c2a390792780aada9fc6b0418f64fda96dc2b041a7e3fe061802e58820107ab8fdedfb59681fed62090655358ac1b7ed95a0403f307aa01ea9013e4036a58010f1079c41a82a23fedc619045e01c6e07be829a90a4e05d8292e964c62b041c610a5b81c81fb70a8c12842a264e9075981fa00a890297e4020a79429a00a7982b200a7a1d854d429ac0a4e0286a0110c2aff0ae858fc2869987c62b0429b70a4d888418fa4a1294bda30d374002a6d07fd02967 0x10ba6528041ea607ab06d82c2d07a9d99429be077a42aab1bc4fc0aed61f698a8101de079c6cc29bc0029ba3257ee84dc63a041cb50d842180435b300c6527055cc1ea007a842aa51c2baf0778c2c270a9a42c260afe40079e037194a010aad56c56c82aa30acf81e7f0aacc1ef7fed9609042c230aaac9d1fd82ae6002aa707dfc6dc29bd1f50a7d01e75273074955bc9cbe99442415af0acec7881ef41a90b0841db57f40aea82ab087dc52a042a7f00021d95c10a49802194d810087635041ce41650aa9829fe1829ad2f80a6b840aa841f791b10a8a029ee7ea5b10ab8d94e98ac14bf5b11bc0a6e25d318ec10029fa00dc634056b8b5ad708f801f200c63210429f7072d96b095ab688f000aad43714860173b0aaec2b60076f95f9c3e124032589c11ee3700a7a41cb3198b020e3573079b81c7b0a9c81cfe002a7c07f8829f40a7cd60aca81fbf237a9754390419300aba91cdf806b83cc1906bc2be40ec078fa17698a8197dca6a052fc0a96dc3b041e3c0a9dc2a7b0a7bc1fbb0a7b82b250190a5f4297e069b9ec42a7607ef01c790a9dc29ee7a3073941e3814be42bec06db8dc95a06a3725681064a42a68078de1771ca810c2a6e0a9077c89941ebe)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x41ff00a0dc1d3d060d42b397fe0dcb878042b0192d060b01f39068902c660e7002a3b621404076ac192e008754604192c0a0d21d324ec11335e30a0b01ebe073ac1d23075c41d6e001f3b07dc82bfe1c1c0efc1d221a80aed825e2077881d23061c800a1e81fea0a0c428370accdfe02afc060fc9942b2b142c612200c2f429f30609cdac183053107da81d6b16306ce418ff67a95da62a047f800aec08e5fe81a2a07ae9fe01eac7fe061b468214f70ac1274075a00064b02c307ff1fa061ac29ef068a1fddfd9ff000a7b437188601581abd0ac94287607f90282b7f17f0065e82b2d067d82af807506080182107aa01823067e7b63e9ac10bb060a02c3a060a81f2d00021d914106b842b2d23600d976104036618411a83b73b81a75a00b85b24a007fed28528c29fc07dbc2b2a183ac1924fedc539047a42c3d7a517c876c53b0468c28f20a1a41a7d5b40aaf82a36082af45be77b077f805e17a05a00a8941ead0a4981fb007ab81df00a8d02ab20aef21f718a815b71e007ec429e41bc01d0a0c81d214ec5f70a4e80214c941480261d44106ab818be07df828641780aae42a31b87dc5b04d1850b0842c2e0ae9027755ba0ade82abf28293943120057a 0x42a710628c18a1062802c300b0cc78c2ca907bbc00a2ec1e2a0a0ac2bfa0ea9638041d6f065a42b73079c02b3c07fe8196a065a02831068f0019508410a1c0c0afc49e81ca707bec3b660e0100eda970480acf42ab10ae808881c7e070cc1cf4076a01ef306aa8032480c11431fc0b0b59dc1b690afe02b610b0a82c2c00c5435041ae23e2060d400b0842070a029b7182ae6001fe106b81dc42ca406a942c24001f247fd0acb4187a1018320a6d428322af7fe0ab92a3718e810b0a1fe82c7e002b3e0af8c2a650aad81875061d01a620b09002590d410a6c86d82ae107b882c260b1f000a89c1a63069ede8818640ab882be10a98c8cc2ae0061cc18720b0882c251b50b1ec1ee1002a250e1240371888106bd40258c8010698037194e0113e00d6325041ff90aabe59358ec1064dc2b61075946064d91d818342390b0acd941a2a0b0b4186f0acb02bff060e42c750accc0269074fffb7192410a7fa59718ac1074c4032590c1736068e41e3507fd01d610ff064cc2b3d0b09c01d50981064c4182f234360068942c28061a82b270afe818340b1c02b2e00282e7b007e882b300aed41e330aaa03f57cc1d85264074e87f829fa074ba59318ec1fa654390429f9) (cond (Nat.blt j 48) 0x1082c6e0b3901ab10ae882ba1342b7b0b1ac29e9068ec2afb0b0a81a3f002c630aca02c690acaa1ce58ac10a79c1b370b1982c28fd9650907b7f66281005b81c7f0669c2ce11a60ade8296e0ad882977069981f7b066c037260a010b08c2c247e3079d41f3207ccdaa46068d41a7a5e907d901a642390a9a899830b0f02cbe068e02c6887dc42a042c3d0b1842c63071c000b2902aba7ed4270aaeea3718a81069942c625e587a943a05fb000abe42b2006ab82afe0a5c82b660b18c1b250b1802cb9a8dc64a042b76001d7606ccc1da20b0882aa7062a59b40194c5410a38828e51f906cd4197e002b6f0670620aa959ac4c8889c0bd00c6521050ac197c075b8d075d05f803658cc107ca01f7767e2c1c3b0087433041c62071c4192a063a01dba1f207e941da2074b02b3f0b0e42877082b6b2301f1074881f210739800afdc18f107e8c20b2c42c3b0abd818ab077841e2b06cb87dc7d01d21062b41ab7062981c37001dec0679c18bfa86dc3b04fb81d711f21b51f5fed632907aebf66c1073f41db10679c1ce2064a6e3b59681073910618c281062cced418b5076e21524c6c107bc00075c4196b0add41ff20acf8196c06ec828b81ec07be018a60728c2bef (cond (Nat.blt j 49) 0x1061a018e70b3f418e007fa82bbb0b3dc2bba063a018ea0ae9800abb1ac8384b6725600a2ed58c1f62142bb507dc09f57d02bb707dc42b3c067b418bf1020b3f818662a40618c2aa806188a802875001f750ec72e0b3a0a942cf527f2a00b1ac1ae70aa9daf579429b4077ad90e94ac1202cb00aec4186f005585e02bb0077a418650b2bc0077d58fc2bb90b0f82822063a9a819f99fc29fd0b2b82c630aef08c818b8062dc02e151010da8438041ff9062e02bad2a97290e13718a810638018b80b60adf818bd0638818bf0b3bc1fe20018bd0b21612ac2ad062dd6fa13698a81005bc8fc2c6450e081def6390b0e018e406d0a7dc2c3d078002baa0abf8036594c107d902bab071fc2c3507d95aec1fac0678460b1b82cb60a29402a10c010eba4380420b1b82c74072842c724250b3c81b2b070a41b2e0acb82b35068dc2b331c00b1dc2978072e8dd4ac829e5068cc29a907d983ae18e0107d9c00aba42ba90aba81ab86bc0aea02c600b1c81a220b1d01c26435068c42b2b0ae89487082c1069a3b5bf16c1077b41a21964dc2b041a220a686e3b59281643dc2b0400a9c0aa41aad0629418a40a5d02ce9261069f41b39076d42b720ae80031909410b1e81830 0x7fb72864101ad819b606794282f09bd4b5e2002c730875408042a7f0aced03300b38910096213060ee94a810add72ea486410a3b8cf13dd8f821d0c20107580daa94b706c1962c10b07fb70424101bad4e0d972a1d8a4106a801afc0aee41d6c5e30af9400b2d0fc42a1d02011c30abadba0d896d450ad802a150201070f400a09829fb0aef801d500810aead518842810b4d3f258864100c8446e2142ae50b4bc29f7006b0c8c28a52bd0bc00c961304c802ab82f10abe42f5b8018ed06c0b4868ee58a810afb42c720a7942abf0b2f42d210b2b83b6e8e01fa653290418bcfa6432904adcbb8b19f9028e87ec0b4942e90c201074b1d4a586c1082ca50b49c2abd0a7bc00b2e02aee0b0e10e1d4a810aaf02be36ba0b2b82b3c0abf402bf5ae0affa1ee58a810aae81eea0872108065cb186c107fb82ea5ca010b3e81fee01f901e6b0b48c2cff07fb02ca30b2c42cf906ae02c740aea018ec003801fae06a0a3e41de80a8841a01ea00a2841de6067802bea07b9c28710678428a86be0a3a037214a01082b7c2f20a1d0ab02ab22ea0aaa0b842ae90a794da02aa906b9418bd062f19902c6307b8428270639418bf6a50a8886ac2cb30ad902cb57a90aed02ca7))))) (cond (Nat.blt j 58) (cond (Nat.blt j 54) (cond (Nat.blt j 52) (cond (Nat.blt j 51) 0x106db81a2a0adbc2bbe0b4b8b841fed0b69c1f42d31a3b852a042beb0a74308041da93b3852dc1b041ac1b000658c3881e01b6b06cec2d340b49c1e41d0842010b2d82da5ca6421904196806bfc187f06b9c28c00708c2c6f0c2c6e08dc82d747330b4882b330adedca41fbe0b1e82c7d62a06e802ce60ada0df819780a4fccec00aca85002cfc0af9c2c7b0c2af6076801aee5fd07684014840810accd6941df10b6801def0afd81ae65ef002ce2065d019c00b58c2b790729c2c690afa02b720ade8a0a1e430b38428a5065cc1a42e1d0201002c320ae9950abcc406a46206b883077cddb01d260b1cc01d90c01001832070d42bae075f42b6f075e81d790b1d02c715320adc8a0b3e40071f870a2f801d94981ea876290428bb4e71803b6a1810779c2bec077957941abc00f0aba82c2b5f10b29148cdd42ab10adb42cf400ba83204d7646a5101c7900621040428b85f10a2dc1ab90052100041de10778c0962c51b05e3d0dbfb7146410ae8d006ad41b395280ad942075b81d6f075c15f110a3f54980074be0e994a81952c10b06e9b716c1420ee98a81a62dc1b0400629828ad071b41b2c06dd42d3f0c00b2a8193c0aaa830a48cdb85501b2b06dd02d3e 0x42e82dec281debca95219041dac075e428eb7f60a006c802bff0b00b5be54b706c1a86dc5b041cf20ba8628061b6552810086213041aafa82dc1b041ba273ba82a04007790214842010a1881aff075b02d66077ec2bf6001ce608621080429250086521041ce0076f81b2c06bf01cbe077802dbf00eda80041cbc0a0f83aa19201073900076941874081ce10a4841dbb071fc1dbd0b58c283c542bfe07598006c0a9962c21b041b02bee06c804081c7d3c2d61001d7a082d600b1a02db6075e41d7b0a9941d7e06bf02da80aaac1d6c0a5ac1afe002bb4102ac00aebc1ea4062a82be70758418a9060c028370759c287006af81abf0b4e130b6e3f150864118183406bec1edbcc706b801ae1002d68102a61075901ce10aab41ca506be0192c0a0e41abc2001d0c001a3b742a05da02a6c0c1caa0aaa01e01af806a984002db210192906abc28360b4cc1af10a1b82db3075981b6f06bd550f042c106bd81d81a79962dc1b040074fc1d3d060a01902a68060e01d28ee18a81060e218b706c106bb80076ac1ba5076b4182514183501bbc2c690b3b828b21230af84287a3a606680193a065fc1b6d0b4f81d3500dc656042c320b1ac507806edc2daa06507fb82da1) (cond (Nat.blt j 53) 0x1fe62109041c6fd94e62b040077acc074b01e28164070cc2db7202d6b067f79950ca410f6edc9619041fb5852961b061f255281b3c852a042db1dc8e65b0400aa981c740b7f82aad0003fb70c10acd8282d0adc02b710ff077ec1dfc079801e670778820c842010a321080430c8420106ae83b01c7607acc2be9078c41e81da907b841abb066b01fe20a5b01abc0a68c1d220720af942cb20b0981abe7b6076a02d3e0adcc186b0a8c8b1380ee06f855bc2daa0ef0780afe02cab082dab06c901de50b7e41c370abb82aa80a6b81b3f72a002d6d101db80ad065881bb16f20b7c029710b7c82df50b7d018f90a5c82ca1071b02d7c642c51b061f719281001be23630a1bc1828082d79066e9db018ee6ef06cec2ded06eb8296e0b1f82def063d800b7e150b286c106ce42c5efe1f72968187da54a072950ca41002b7a6f30ab763077f828bc00ca6270430b5b02c7b0b58c2be50afb01d7b0afb42871077ca61d48641181e41da0073d428570a206cd81bba7be0b4fc1aed0659c1c6c3337a5075941df70b195ffc2d710b7c41b3306ba81b3573d06ae01bad001da45028320b5f81b2300ba872042ea1c201075f41d7c0b6821e48428132a06fbc1ab106cc8c 0x10b1941ce500dca80042e3a0b8c42d78ed96519042cf407bcdaed95109042e7627b714424100ca51304406adcafe5b041fe7073b190e946c10abe02b33002e730b9daa4b146c10b9d2cf6a4a810a0dc00ab802e7a00b742406cf61ca810b72108061ca546c100500dc855040371d54100dc655041aa30a6a41ce43ea0aae01ce20b6981ce30003b71541078b01deaed54329042afab87c54b042ab0a87d54b042c2d072b428f10b88c2d61400371d9417fe0a68c2cbd00ed965041ffeea543290500afcc2de900a5325055942df80a09460b7d002e1cd811a30b4e82df507ff02e3c0b831080430b8f41c200b5ee0e5086813d1002e3a068b474b602df294e81b7dc63a042d2e534a93c52b042e37076cc2e3600ca62005886942c100037259810b09b71ba96c1072881fefea52109041ca80b6e82ab50b7a81cab0abc002e5910107fd81cab13d0b5b8ab7ca64a06df6a5281edca65906a5314ac10b8b003420aff42cea0aae42c3e070c569c2d760b3ac1c3a071cc1be3002d7607fd35950ca410689cc068982b3400b954404292a0b5982e5086010b79c1d27b7c954a0767b1968107ef7b18842410b8a81c6e071c0fb82dbc943c62b042a73168dcfe65a041c6d)) (cond (Nat.blt j 56) (cond (Nat.blt j 55) 0x10bb8bb7294641073e81cfc079e8296e0b9e029a60bafd50e842c1001cb2dba9519041a0025944c107cdc007b901ce6079b400b8b0707a0b2c02cb10b2f018770b9ec1ec2de8d96e52b041d622028620b2b02d790b3b41d360e3073901d3a0b4d41e6f0b8942b6f0b5e82a81ce9074901d30068982e35071e41d290660feca88042eb9eca9629042e300b98eea7f96c10fb8738041d670028c2c730b1d371b94ac1082ca6074c01cbd0ada42d74073f81d2a0749000b5e82dff0a1f7b594ca41071f429b40b0e01a6b0b9c81c7e069c429b97610799fb654ca41076c4032c0b1881d3200b96240618e58ac1069d01c7c6ae0a40b8a4f0b7e828780a6f82992c81aac0b10a70a6c02b7e0b9b82dac0a6e040aee42dec0a8071e82842d770adf42c6d77ea94c62b04c0bab6df295281300079dc1db8401eb41f0072fdb0a4e02970543610b07b6584241875961b042b42bc2c02e3f0b7884069e82d710b4e42ea800b7524042dd442016419ff69b002c640a1c0032988c1a92c61b0550e98ac10ba882ea0dcae65b0400b1c82b2e072997f002a5944100c765004032195c10799c2d3d4c1ea2079a42a41daa0b92108041a351e1072c2cf654a81073dc2b30070e81ce4 0x42f2a725b3ca72a045bd5c889c2f2a229a8c954a042dea001ce300c97510771f996c1302e3b0b2fc28f00b38089c2ea70a04f12280a22250a98438048743c62b05fe47b25f2952810770a00a3ac2f20974c61b04896a5f152c16bb83a972a0472240fba838042a360b390098dc74a06e371d2810bae41f260a8d41c030a3907fc00a8a029fa0af982df80b7e42eb80b4a1ea02a3406af418b2b3d972a041f2406e437210a0428e11fc002ca60a2903481d7c0788c7addec2e5502010b494eac1e2332a0c00b3a02cf40b6f42de86fa0b4902ef9078882de70b85408047a149418ab0b8a82e2c0b3801ae4072fc2ef20029a707a9c1fbf06ee42a600a3802a6a06ee82b260aa841e200620b28828a05c1ef607af41dfe06aa8d0b6e02e3d0b4c03a41aef06bb81cbc07a9029f30bbdc1d260749ddb8e0bac4293d0feba880428fb0b6e42da1ed9621907fb188641072e81eae079fc1ea0d8ec65a0449c192cf614a810b7520804025840c1852a91b0614a842c1eba910907fb28424107d982d3f072cc00b2dc2da40b3e01e7a0b8c03edc6219041ced077c82a32002cb80b2e42ce40ba8c1b310a1ac1ce80b8f8807ab42a31077c45f41cf9142e3b962a51b041caf) (cond (Nat.blt j 57) 0x1070078badc74a042e2c1c2b340ba9738042a620bdb83b82eaa069d1301bb8c954a042e29102b310b4c82a7506cc41901b340bdb018cf0baa0ea654a982c10875208040068c81b337665fb0b8b4197426b269002a780a9a82c36987e65b05d9c2e670b9a02f277f70b8902aa3bad974a042af0282d750a3f860acac2d34068bc32a1ce015f7dcae98b054d837290e015b4a4c952a0400b49c2a3606c9aa5f996c10b99b73aa628153106c9d6c213254a81002d270b5b42f63063dc1b220b8c4182e06c942e630b4ad4bc2b220a8c82a310bcf42f42e790698d486982c1002d30142d3c0b8c02e3b7620b9cc2e757eb0bd841b2d0b8bc2f3b0b4a42a2f0ac802a30005981e670663b65320098623041aff063c950e18ac10b3c4292e0c2d2d00dc965042d380b8b02e3773e0b9bc2e717e70bcf41b290b8ac2f370b4942a2b0abf02a2c002cf5520484e828e60a3b82e584201b3c972a06eb255281b3c952a0428fd182a627320b8c81f3b13713913a0b89c2e6c1e54a986c10a8e82af60b3fc19fa0b8948c03ee90e0107c9dbd87e65b061ca586c10e1002e650b3a428fa2310aea02eb100ca613048c42978972a61b06e32a5e8100ca953042a320abb9caa58681 0x41bfd0a08c1b6f0afb86078ecd0a0a8306dcc1c260618d08aa5718ec1002e4c4201079d2a4f086c10b8c800b9e02e60070842e6b06db81e7207bec2eb9076e8077b182da30b6bc2e780b3e82ea30babded42ee60feba58042eb30b6f82fb306598183207af02ea1060b82ee10ba989f5cebb25d8a416730a6dc2302fac07f80d07ca0282200d0adc2ea7b0ac107ee01f220b8c81fe50b8f800b5a01e3000dc62504286d07ff82be1242fa8182b6d0c2d6106584182ecb87629042fad0baa02e7b0bab49dc2e3b0b8bc0060ac2ebe0b58b6e1cca410b5882f29c97532905a901b630799c18b2060d900b8e02eaf0b5ac2ae00b5b000c2d3c0baef2a5d4a410b4fc2a775a800193a06099ff02e2f001fae079ec032ea4410ca9858041a7807ecc036a60813e107ab02d677e80a3b42f3da974329042e7106ccd79c28ef064d829690b9d02eb40a7802ac19357fded97629041fbe976a20b0450a4e551cc428197ca63a058c6882c1025cf086c10ba801e3863e731a20b041ba285ca73a0403ee0b4915a9a06ce0adc01884041064a9a0b4a970b4c0293c26b28321d52010baa02d2c0b3f4293d0bbd018600a6f040a4a01b42d2d06e53e0b4c4186327273d061a01b38))) (cond (Nat.blt j 62) (cond (Nat.blt j 60) (cond (Nat.blt j 59) 0x187fed5a042fb20b6b82de2edc6519041e6a00c9745046a42dae0638028670ba885de50b146c1183bc1fc1dac147e01ef92f1076b65cb146c10f00f5bafdc9a042db2078eb65f952c10798000798c1e3c07988e37e002fe707ff06ed5b800b5dc50bf981ae007fec1e2f0b6c029360be982ebb0a4e429b30bb981e670bba42bff077b81df007ff028290bbbe596886c1965a20b042e3407a9c29a206e0bb821f298e81001ff00c20acc02ee507bc02ee20ff0b78c007fa41ff0077a81ead07fa81feb0b7882eb507fb02ee2079882e6907fb82e75002f311c2ba50c2ee30bb881de907ab02db60b7842eb40be802ee1079842f6b077a82ebc0bba420bb981ea30b9d1fdc2e6807fac0079cc2e2f079c428370a0d40062d82ebe0b6fc2d7b3b10b5f41de712b07ea02e7e07d881e34062e81e2e0a2d82e730fdc938042b26078c64f190a81dc6e54b0400c2eba0b6ec19b30778f71bb16c106cc02e7907cd000baede881fe707dac28380028ba064902e7e0bc8c29a10065321046b96e81bb41b9078e41f42ce10b9adf801942d670a5942f27076841bae062bc9071942ab80b2902ab90bef02eab0baa82ef00b2982da40bad0292600a962507b6a58a410a49c2fb4 0x418b3067985b82fa20b790018840c1066e8f8429fb1aea358ec16f00e0d42ff90a85218054a870a8902a2d854c61b042b6cbadc85a042df40a8a400b7c81882df30ada82a2a0d38d1842e950201075a418270a9d82bfa068e02e3b0c04e01360c2a750afe41a370b8ea60f18ac1002a366700b4b81d66953c62b06e371d681b4d953a0771ff9ac1d95e62b0488800b6e82dbd975c63b042fa47200b79c2de8102dbf0790065201041bbe0a1d42d8192ded97529042a82f29017ac2dbe7ea0bca3994842410ace000b7b42ca90b8b82be20b8bc1cac0b5ec2be40bccc2db70a1ac2dfc0b6e02f7f07a882dee078906d108ae1f18ec10a6dc1fe40bae81f7e0bef42a2326a5f14ac10bc902aee0ae9c2de0402de1079a765f94ac1079b80072f41cbe1273e00610b5d42d380b7a42eb60b2942e2a07fdc187c0b8ac2f620b5dc01d94c81182f2e0b6c8021d4d010b7d829e20b6c82f790bee02de8201dfe1aedc6ed5b04e0a1b81fbe7680bbdc1fba07de06c05f8021d4901063ac18ef973c52b0460f50ba9c29472c1db21fe07bfcbdc1db3203dc3f090b6e81e62281e6900c46d077dc2ef4063a42ef10b9803e1d0e010b0dc2df10a6f41da80b6b4f8cbd02f74) (cond (Nat.blt j 61) 0x10bdc0c0a0b82fa0002e27063dc2fa20aab829f1001ef60bf9440e1e82867063e8293d0a0e42a188601063d42ca80b49f2618824107be829ee72e734006881ce907c8829e707cf02e6e0b2982d2507bd42866fec6329042063c9cdcd81ff439800bda1ca8372a160100da852043fb61601d87ec6b042f75b5d874a072a1cca410aa89bf800b8982e3bedc643904ff42fbb238382f7f067f42c34142c2c0a39831a408292c07bb828ef0a4c029bd0e1b41cbf0029eb0afbc196b0bbe82a324fc0bbb818e8063b0cd8386c0bce8063e0b7d8476114f0b0cc196a402f794fb00c9871042f3e0b7c4ea42e25482f6f0b9b82f350e09000adf028350a38c1cbb100318c80173e963c62b04b0b0bc2c31302eef0aab42ee83419f6067ac00b7fc5f42e52f028b61828af0a3a029e00a4876a1d8e410a9e02e5042010bcf2a53086c10aab5da94a0400b0a42c2b0bba42f34062d818bd036e1d8a410a4b0032e1cc10e0d02df50b1b42de507afc28fdb54c63b05e43e0b54208042ff90a4c840adbc28280acac2c260aca82aa2063e82def067ac19e0082df51730a6c818b80a9bc0a93c62b052d42eb646b0a8982f32002bf8064e02ee74e90baed3007542505d5318ec1 0x418b4b7dca5a0769798ac1a53c62b06d3694e81002ec2d6c068882f7c0e0842a7f582a630bb902a640a5f05fc2a650a9982ee05310b99c2cf00b0f82f3f00ca973042a660098327042e7207e0bdc02a6656f0a99cd0b9b1df82feb0b9bc38750b4b838370e1d81bea0abfc6063f7b72a5a41063fae3729e81079842df6a75c62b04187d0b57210a9a29f254a81001c780e2902abd0b9d6d329ce810b6d1be01a3c0bcd42ca414187a061f42df2bafed7a06e9ff9ac1d75e62b04aa800ae6fa0a986a3254a81001d95f81a3cb8c975a06eb25d6810bccc1de40b1a818a20aef42bbc0aa882f7f3ea0b8c02faf0b8c850e0a4287cbafdc8a041e24dc9fe6b0761f98ac12a2001cf90abb4383a569002c670a2b82c69642e760ba842c740e1802fb80fb8758042c6c00c63270470aedc2870073e01cf6073e42e7b0bfc89bc2f7c102e300641e70eb0a3b429260a7f8293f6fc0aadc18479ad5364ec1062d93ec2b041801ff4002c78065ac9e028210aabf6a7b1ac10b1a82fa54be0bdce5ce98ac10bdcc00b0f428f7142cb30b0842fa10b198197d0bcb02d2c0bc803073c02e753680e08c036a10810c2fa10bea89d0d00387c063f022730aaa95bc2a730aeb4286d)) (cond (Nat.blt j 64) (cond (Nat.blt j 63) 0x4307c84483594842410bba02dea0b2fc2ff80bba42c2476b76a001a6693c652a04031948010b0e02ab40ac81dcc20a5dc1ce10e2c038a20baf838a00e2e82ebf12e0bad01f6712607db43822120002cbb0aaf02beb0bfd13f569000bad0bc82eeb0bbd82ef20e2d42ff3081aa1069882c3607dd42ab20a1c0387e2bf0e2b82f770aaec00be948a028b4002fb30659596e58a8107be02bf900b9656042ebf069ec2cb65720bac0bb9f802ee70bbb838b10bfbc1e01c3253fdafec6a041b250a1a03b41fef0028e10e1cc38f50e2ec28e007cd02dbd0e2e460bab9ef82ee50bbc029650abba60f14ac100dc5250428b60c2fad0e07e307bcc1ced0a38428e40a38b617b0ac10a1900069dc1df7068e01f6801f995c42cbe079a82ebd0aa9c00bbe02a780a6c02d771b3dc9ed6b042a785640b9e818e80b1c42cbe0b5fc1a350e0d002e594810afdc2eba0b9e82a790ba982fa20a9e97b42a7b0b1eed3214e810e1bc70bee828b77a70e2c838b0103adcdcbb82a7e83c952a06d3720e81002d9ee7b7214a410738828b60a2e5fd85e62b05f2e1002eae0accea1f58ac1064a4e0fdca88040372a1010beec02e99581682fb12bcfe65439042a7387c952a05cac192c 0x10a8e82ffe0e28c1d2f1030bd9c393d0e0ac1d72ed96439041fbe0e2a900029fe0658c2d6a0669c1fbd07bfc00b2f4383d0b4a82de80e0a029250e184a2f40bfbc2c330e4e84dbb5950e410b884196106092e9f596c12418220a49803b219410a2a6ebfb2281002f210bfb82f620bd8c387a0babc1fb00aadd2e81f3400965470400b6a038b1202f230bcb82f2a0e3b4382b082eff0bfb02f600bd842ead07eb92e02cb60e0d81fb727407cdc2c6e07cf81fad07ef828f70bfb42aea0a1941fa30a2a038b607ef01ca42770a6b400bfcc38780bbe968c1da71780739c5e438a0075d41c6d18297b0aad02cb50e0d42d2207ee42de0d96ec2b042fe617d0b0abb194ca417fa0a289bd8fec6a055f83f61d201002aa70a7a01d37003802ee527317f4bc0a5f0387a142fe607cbc2ef8b4c653a042b780e1c42aef0bbcc0372a0810e0885c420a5cc2aa40a7941d34002aa80b4f42cf90abbc5c81ce2075d419b257117100015085c10065213041f760a4e41a6c069b49071dc297007dc029a007e944dc2fb40bb9c0006321204386f067b82c6907e80025909c1063f40298c9410b2942fa60e0942cf2b4da63a042fb80bed98842caf342fef2477f70e80b3bc2f7d) (cond (Nat.blt j 65) 0x42b690b2bc2b313432a152010e0e42b310a3853a62b042b310aea82e039260e2e421a22623a52fd0e1c81b22001b26067bbb7254a415e90acca54e98ac1002d6007f8c2f635c2d220e2882d6f0e1b8383440c06b9838600e3942b630b2a42e2d0b1e0b06c8c40aba765ba8ac10abac38b2ea653290511c8017c82f28065d82f35067a02c7d171173175d95ea2b04dd772bf9ac127a988424100a62130773fa9a81fea210904017406bf0bbc38a91438ab234002f6007de06a01fbedc6fa5b04382d93ca62a041fe2072e4ace4f294a810bbf4396a337002f6b074f02d3e0b7f838a40b1a430b2ac1f740bf942b270e0a838f333a63ca52a04bd4cbc1fbf0bbecac0006ad438b406bd5952886c1654ca3b07f28842410e0ba1d728ac1066d800a8a01fe907fae58e94ac107fa429a50a5d829a632106bf829a096ca53a0438360a69a1d728ec10aed41db20bfec296007ca800a79d90a6c82ebf0038b40aa0098755042c360754208041d02d230a5a82d25075f9e0bbb8025d89c10bbb00325c8413840f41b34f00a6c038ae00c7213041eb9081fe00a7f82ce20e0b4393f0b89c1fb707d8868428b40bfe400a78120a8ac38a42802f60bcb02f2d0bce038f7242dee (cond (Nat.blt j 66) 0x661ee5ac100edcb504032e580100cb9620402e5d94100c976104032618410a9f02a3c3e407dc438a80b790396d0e6ac39e10b9a80372cc810e2a00372d4810abcc2b650bebc7881df4077d41bb40a1b429be0a9941df7071c40250c8010b4fc1e839b70fca988048e08e41cb000ca9840429eab4ca93a0418e1067fc2b360a1f9ffc2b37238128b54ca3b0659328ec10abf8397200a7327045f039250e3bd2402d7807fec2f7b0abdc2b26078a02de6118b42f630a0ccd0e2f020e3a42fb20bdb839730bdc039740bdc80547652a045f860038ff0abf82b210adec2bbb0e3982e620b5ec20a0d029f10a78829b1061d429b00af9c00b79838b60b5f57c44e4af01a2e233dca21090429ef0e2de5ce886c1235233002f3c0a0b19f41fb00e2cc38f636a0650bcf460e2d442e700dc621042faa0e1cc29250e38438a26a00e28c38bd973ca2b040082f600e2fddd42f64019f438ba0a9802f670e1fc38a0002bad4da0e3852721a60b04e902badd97e62b0400acc42a69102ec2b320bcd14c59d57982b340bcd5012a5be533072e82a7eb87d63b0418360e2e42a7b0e1ec00b1e41882823202faf0acbc2a670b8bb727a9ac10acbc2f31065fd9c81f6d0b5d41aec 0x100000003c1000001f0400000bc1000003f04000017c1000006f0400001fc1000008f0400002bc100000bf040261d8c10098765043b6e5a01)))))))

theorem ok : empty (outer blk 67 700 68 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 67 700 68 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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
