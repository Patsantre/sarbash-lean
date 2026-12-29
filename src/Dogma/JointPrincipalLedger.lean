import Dogma.JointPrincipalInput




set_option autoImplicit false
namespace Dogma.Personal.Routes.JointPrincipal
open Tape

inductive Op where
  | claim (d p : Nat)
  | cash (s : Side) (n : Nat)
  deriving DecidableEq, Repr

abbrev Column := Parts → Nat

def project (c : Column) : Doc → Op
  | .ask .debtor _ q => .claim (c q) 0
  | .ask .surety _ q => .claim 0 (c q)
  | .both _ x _ y => .claim (c x) (c y)
  | .pay s _ _ q => .cash s (c q)


def step (z : Balance) : Op → Option Balance
  | .claim d p =>
    if d=0 then if p=0 then some z else add z (.guarantor p)
    else if p=0 then add z (.main d) else add z (.suit d p)
  | .cash .debtor n => add z (.borrowerPaid n)
  | .cash .surety n => add z (.suretyPaid n)

def Full (z : Balance) := z.debt.face ≤ z.debt.free




def One (z : Balance) (o : Op) (w : Balance) : Prop :=
  match o with
  | .claim d p => d ≤ z.debt.face ∧ p ≤ z.debt.face ∧ w=z
  | .cash s n =>
    ∃ a b, a + w.debt.face=z.debt.face ∧ a+b=n ∧ (w.debt.face=0 ∨ b=0) ∧
      match s with
      | .debtor => w.debt.free=z.debt.free ∧ w.excessD=z.excessD+b ∧ w.excessP=z.excessP
      | .surety => w.debt.free+a=z.debt.free ∧ w.excessD=z.excessD ∧ w.excessP=z.excessP+b

theorem step_iff {z} (h : Full z) (o w) : step z o=some w ↔ One z o w := by
  obtain ⟨⟨d,p⟩,u,v⟩ := z
  obtain ⟨⟨e,q⟩,j,k⟩ := w
  change d≤p at h
  cases o with
  | claim x y =>
    by_cases a : x=0 <;> by_cases b : y=0 <;>
      simp [step,One,a,b,Tape.one,Tape.At] <;> omega
  | cash s n =>
    cases s <;> simp only [step,add,One,Option.some.injEq,Balance.mk.injEq,Position.mk.injEq]
    all_goals
      constructor
      · intro t; exact ⟨min d n,n-d,by omega⟩
      rintro ⟨a,b,l⟩;omega

def gross (s : Side) : Op → Nat
  | .claim _ _ => 0
  | .cash j n => if s=j then n else 0

theorem effect {z o w} (h : Full z) (r : One z o w) :
    Full w ∧ w.debt.face=z.debt.face-(gross .debtor o + gross .surety o) ∧
    w.debt.free+gross .surety o+z.excessP=z.debt.free+w.excessP ∧
    w.debt.face+gross .debtor o+gross .surety o+z.excessD+z.excessP=
      z.debt.face+w.excessD+w.excessP ∧
    w.excessD ≤ z.excessD+gross .debtor o ∧ w.excessP ≤ z.excessP+gross .surety o := by
  unfold Full at *
  cases o with
  | claim d p => simp [One] at r;rw [r.2.2];simp [gross,h]
  | cash s n =>
    cases s <;> simp [One,gross] at r ⊢ <;> obtain ⟨a,b,k⟩ := r <;> omega

structure State where
  capital : Balance
  interest : Balance
  deriving DecidableEq, Repr

def startAt (n : Nat) : Balance := ⟨⟨n,n⟩,0,0⟩
def beginAt (f : Case) : State := ⟨startAt f.due.capital,startAt f.due.interest⟩
def Covered (z : State) := Full z.capital ∧ Full z.interest
def left (z : State) : Parts := ⟨z.capital.debt.face,z.interest.debt.face⟩

def move (z : State) (d : Doc) : Option State := do
  let x ← step z.capital (project Parts.capital d)
  let y ← step z.interest (project Parts.interest d)
  return ⟨x,y⟩

def Transition (z : State) (d : Doc) (w : State) :=
  One z.capital (project Parts.capital d) w.capital ∧
  One z.interest (project Parts.interest d) w.interest

theorem move_iff {z} (h : Covered z) (d w) : move z d=some w ↔ Transition z d w := by
  cases w
  simp [move,Transition,Option.bind_eq_some,← step_iff h.1,← step_iff h.2]

theorem maintained {z d w} (h : Covered z) (r : Transition z d w) : Covered w :=
  ⟨(effect h.1 r.1).1,(effect h.2 r.2).1⟩

def play (z : State) : List Row → Option State
  | [] => some z
  | a::es => (move z a.what).bind fun w => play w es

inductive Path : State → List Row → State → Prop
  | empty (z) : Path z [] z
  | next {z e w es y} (a : Transition z (Item.what e) w)
      (b : Path w es y) : Path z (e::es) y

theorem play_iff {z} (h : Covered z) (es w) : play z es=some w ↔ Path z es w := by
  induction es generalizing z with
  | nil =>
    simp only [play,Option.some.injEq]
    exact ⟨by rintro rfl;exact .empty _,fun r => by cases r;rfl⟩
  | cons e es ih =>
    simp only [play,Option.bind_eq_some,move_iff h]
    constructor
    · rintro ⟨u,a,b⟩
      exact .next a ((ih (maintained h a)).mp b)
    intro k
    cases k with
    | next a b => exact ⟨_,a,(ih (maintained h a)).mpr b⟩

def evaluate (f : Case) (t : Moment) (es : List Row) : Option State :=
  let xs := visible t es
  if audit f t xs then play (beginAt f) xs else none

def Allowed (f : Case) (t : Moment) (es : List Row) (w : State) :=
  Admitted f t (visible t es) ∧ Path (beginAt f) (visible t es) w

theorem evaluate_iff (f t es w) : evaluate f t es=some w ↔ Allowed f t es w := by
  have h : Covered (beginAt f) := ⟨Nat.le_refl _,Nat.le_refl _⟩
  cases a : audit f t (visible t es) <;> simp [evaluate,Allowed,← audit_iff,a,play_iff h]

theorem play_append (z es ys) :
    play z (es++ys)=(play z es).bind (fun w => play w ys) := by
  induction es generalizing z with
  | nil => rfl
  | cons a es ih => simp [play,ih,Option.bind_assoc]


def received (s : Side) (c : Column) : List Row → Nat
  | [] => 0
  | e::es => gross s (project c e.what) + received s c es

def Limits (z w : Balance) (d p : Nat) :=
  Full w ∧ w.debt.face=z.debt.face-(d+p) ∧
  w.debt.free+p+z.excessP=z.debt.free+w.excessP ∧
  w.debt.face+d+p+z.excessD+z.excessP=z.debt.face+w.excessD+w.excessP ∧
  w.excessD≤z.excessD+d ∧ w.excessP≤z.excessP+p

theorem limits {z es w} (h : Covered z) (r : Path z es w) :
    Limits z.capital w.capital (received .debtor Parts.capital es) (received .surety Parts.capital es) ∧
    Limits z.interest w.interest (received .debtor Parts.interest es) (received .surety Parts.interest es) := by
  have plus {a b y o d p} (x : Full a) (s : One a o b) (v : Limits b y d p) :
      Limits a y (gross .debtor o+d) (gross .surety o+p) := by
    have e := effect x s
    unfold Limits at *
    exact ⟨v.1,by omega⟩
  induction r with
  | empty z => simp [Limits,received,h.1,h.2]
  | next a _ ih =>
    obtain ⟨i,j⟩ := ih (maintained h a)
    exact ⟨plus h.1 a.1 i,plus h.2 a.2 j⟩

end Dogma.Personal.Routes.JointPrincipal
