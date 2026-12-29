import Dogma.PairBurden




set_option autoImplicit false
namespace Dogma.Plural.InsideShare
open ShareBack

structure Triple where
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, DecidableEq

def Triple.total (x : Triple) := x.a + x.b + x.c

structure Transfers where
  ab : Nat
  ac : Nat
  ba : Nat
  bc : Nat
  ca : Nat
  cb : Nat
  deriving Repr, DecidableEq

def Transfers.gives (s : Transfers) : Triple :=
  ⟨s.ab+s.ac, s.ba+s.bc, s.ca+s.cb⟩
def Transfers.gets (s : Transfers) : Triple :=
  ⟨s.ba+s.ca, s.ab+s.cb, s.ac+s.bc⟩



def Balanced (paid share gives gets : Nat) :=
  paid + gives = share + gets ∧ (gives = 0 ∨ gets = 0)

def Direct (x d : Triple) (s : Transfers) :=
  Balanced x.a d.a s.gives.a s.gets.a ∧
  Balanced x.b d.b s.gives.b s.gets.b ∧
  Balanced x.c d.c s.gives.c s.gets.c

def send (x a y b : Nat) := min (a-x) (y-b)

def moves (x d : Triple) : Transfers :=
  ⟨send x.a d.a x.b d.b, send x.a d.a x.c d.c,
   send x.b d.b x.a d.a, send x.b d.b x.c d.c,
   send x.c d.c x.a d.a, send x.c d.c x.b d.b⟩

theorem one (x y z a b c : Nat) (h : x+y+z=a+b+c) :
    Balanced x a (send x a y b + send x a z c) (send y b x a + send z c x a) := by
  unfold Balanced send
  omega

theorem attainable {x d : Triple} (h : x.total=d.total) : Direct x d (moves x d) := by
  unfold Triple.total at h
  exact ⟨one _ _ _ _ _ _ h, one _ _ _ _ _ _ (by omega), one _ _ _ _ _ _ (by omega)⟩



theorem edge (x a y b e f g i j : Nat)
    (p : Balanced x a (e+f) i) (q : Balanced y b j (e+g)) (k : f=0 ∨ g=0) :
    e=send x a y b := by
  unfold Balanced at *
  unfold send
  omega

theorem determined {x d : Triple} {s : Transfers} (h : Direct x d s) : s=moves x d := by
  obtain ⟨p,q,r⟩ := h
  cases s with
  | mk ab ac ba bc ca cb =>
    simp only [Transfers.gives,Transfers.gets] at p q r
    have u := p.2
    have v := q.2
    have w := r.2
    rw [moves,Transfers.mk.injEq]
    exact ⟨edge _ _ _ _ _ _ _ _ _ p q (by omega),
      edge _ _ _ _ _ _ _ _ _ (by rw [Nat.add_comm ac ab]; exact p) r (by omega),
      edge _ _ _ _ _ _ _ _ _ q p (by omega),
      edge _ _ _ _ _ _ _ _ _ (by rw [Nat.add_comm bc ba]; exact q)
        (by rw [Nat.add_comm bc ac]; exact r) (by omega),
      edge _ _ _ _ _ _ _ _ _ r (by rw [Nat.add_comm ca ba]; exact p) (by omega),
      edge _ _ _ _ _ _ _ _ _ (by rw [Nat.add_comm cb ca]; exact r)
        (by rw [Nat.add_comm cb ab]; exact q) (by omega)⟩

theorem moves_iff (x d : Triple) (s : Transfers) :
    x.total=d.total ∧ moves x d=s ↔ Direct x d s := by
  constructor
  · rintro ⟨h,rfl⟩
    exact attainable h
  intro h
  refine ⟨?_,(determined h).symm⟩
  simp only [Direct,Balanced,Transfers.gives,Transfers.gets] at h
  unfold Triple.total
  omega

theorem coverage (x a g r : Nat) (h : Balanced x a g r) :
    g=a-x ∧ r=x-a ∧ r≤x ∧ (0<r ↔ a<x) := by
  unfold Balanced at h
  omega

theorem conserved {x d : Triple} {s : Transfers} (h : Direct x d s) :
    s.gives.total=s.gets.total ∧ s.gets.total≤x.total ∧
    s.gets=⟨x.a-d.a,x.b-d.b,x.c-d.c⟩ ∧ s.gives=⟨d.a-x.a,d.b-x.b,d.c-x.c⟩ := by
  have p := coverage _ _ _ _ h.1
  have q := coverage _ _ _ _ h.2.1
  have r := coverage _ _ _ _ h.2.2
  simp only [Triple.total,Transfers.gives,Transfers.gets,Triple.mk.injEq] at *
  omega



def two (s : Pair.Shift) : Transfers := ⟨s.fromFirst,0,s.fromSecond,0,0,0⟩

theorem two_iff (x y a b : Nat) (s : Pair.Shift) :
    Direct ⟨x,y,0⟩ ⟨a,b,0⟩ (two s) ↔ Pair.Solves x y a b s := by
  simp [Direct,two,Balanced,Transfers.gives,Transfers.gets,Pair.Solves]
  constructor
  · exact fun ⟨⟨h,k⟩,m,_⟩ => ⟨h,m,k⟩
  exact fun ⟨h,m,k⟩ => ⟨⟨h,k⟩,m,k.symm⟩

theorem oldBalance (x y a b : Nat) (s : Pair.Shift) :
    Pair.balance x y a b=some s ↔
      x+y=a+b ∧ moves ⟨x,y,0⟩ ⟨a,b,0⟩=two s := by
  rw [Pair.balance_iff,←two_iff,←moves_iff]
  simp [Triple.total]



theorem oldAgreement (b : Passive.Debt) (p q : Person) (es : List Passive.Step)
    (t : Moment) (a : Accord) (expense : Bool) (s : Pair.Shift) :
    Pair.agree b p q es t a expense=some s ↔
      ((agreed b.file p t a || agreed b.file q t a) && expense &&
      (b.file.group.payers.ids == [p,q] || b.file.group.payers.ids == [q,p])) = true ∧
      ∃ rows xs z, a.pact = .price rows ∧ Named.Same b.file.group.payers.ids rows xs ∧
      Passive.report b t es = some z ∧ z.due = 0 ∧
      0<byPerson p z.credits ∧ 0<byPerson q z.credits ∧
      ∃ i j, amount b.file .payers (some xs) p = some i ∧
        amount b.file .payers (some xs) q = some j ∧
        Direct ⟨byPerson p z.credits,byPerson q z.credits,0⟩ ⟨i,j,0⟩ (two s) := by
  simp only [Pair.agree_iff,two_iff]

theorem notPair (b : Passive.Debt) (h : b.file.group.payers.ids.length=3)
    (p q : Person) (es : List Passive.Step) (t : Moment) (a : Accord) (expense : Bool) :
    Pair.agree b p q es t a expense=none := by
  cases e : Pair.agree b p q es t a expense with
  | none => rfl
  | some s =>
    have u := ((Pair.agree_iff ..).mp e).1
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at u
    rcases u.2 with k|k <;> simp [k] at h

end Dogma.Plural.InsideShare
