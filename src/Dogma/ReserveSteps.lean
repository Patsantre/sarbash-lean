import Dogma.ReserveSchedule



set_option autoImplicit false
namespace Dogma.Reserve.Steps

abbrev Policy := Key → Option Instruction

structure Credit where
  sender : Person
  recipient : Person
  units : Nat
  asset : Thing
  received : Bool
  deriving DecidableEq
inductive Action where
  | event (key : Key)
  | money (key : Key) (transfer : Credit)
  deriving DecidableEq
abbrev Entry := Item Action
abbrev History := List Entry

structure Book where
  raised : List Key
  settled : List Key
  cash : Nat
  expected : Nat
  payable : Nat
  added : Nat
  freed : Nat
  deriving DecidableEq, Repr

def start (w : Wire) : Book := ⟨[],[],w.sent,0,0,0,0⟩

def sound (w : Wire) (b : Book) :=
  b.cash+b.freed=w.sent+b.added ∧ b.payable<b.cash

def matchesCredit (p : Pact) (i : Instruction) (m : Credit) :=
  let d := shift p i
  m.received && m.asset==p.asset && m.sender==d.byWhom &&
    m.recipient==d.forWhom && m.units==d.amount

theorem credit (p i m) : matchesCredit p i m=true ↔
    m.received=true ∧ m.asset=p.asset ∧ m.sender=(shift p i).byWhom ∧
    m.recipient=(shift p i).forWhom ∧ m.units=i.amount := by
  cases h : i.direction <;> simp [matchesCredit,shift,h,and_assoc]

def add (b : Book) (k : Key) (i : Instruction) :=
  match i.direction with
  | .free => {b with raised:=k::b.raised,payable:=b.payable+i.amount}
  | .replenish => {b with raised:=k::b.raised,expected:=b.expected+i.amount}

def posted (b : Book) (k : Key) (i : Instruction) :=
  match i.direction with
  | .free => {b with settled:=k::b.settled,payable:=b.payable-i.amount,freed:=b.freed+i.amount,cash:=b.cash-i.amount}
  | .replenish => {b with settled:=k::b.settled,expected:=b.expected-i.amount,added:=b.added+i.amount,cash:=b.cash+i.amount}

def applyEvent (p : Pact) (f : Policy) (b : Book) (e : Entry) : Option Book :=
  match e.what with
  | .event k => (f k).bind fun i =>
    if k ∉ b.raised ∧ adjustment p i e.time ⟨e.deal,k,e.time⟩=true ∧
        (i.direction=Change.replenish ∨ b.payable+i.amount<b.cash) then
      some (add b k i)
    else none
  | .money k m => (f k).bind fun i =>
    if k ∈ b.raised ∧ k ∉ b.settled ∧ matchesCredit p i m=true ∧
        (if i.direction=Change.free then i.amount≤b.payable else i.amount≤b.expected) then
      some (posted b k i)
    else none

def Allowed (p : Pact) (f : Policy) (b : Book) (e : Entry) (y : Book) :=
  match e.what with
  | .event k => ∃ i : Instruction, f k=some i ∧ k ∉ b.raised ∧
      schedule p (some i) e.time [⟨e.deal,k,e.time⟩]=some (shift p i) ∧
      (i.direction=Change.replenish ∨ b.payable+i.amount<b.cash) ∧ add b k i=y
  | .money k m => ∃ i : Instruction, f k=some i ∧ k ∈ b.raised ∧ k ∉ b.settled ∧
      m.received=true ∧ m.asset=p.asset ∧ m.sender=(shift p i).byWhom ∧
      m.recipient=(shift p i).forWhom ∧ m.units=i.amount ∧
      (if i.direction=Change.free then i.amount≤b.payable else i.amount≤b.expected) ∧ posted b k i=y

theorem exact (p f b e y) : applyEvent p f b e=some y ↔ Allowed p f b e y := by
  cases h : e.what <;> simp [Allowed,applyEvent,h,Option.bind_eq_some,schedule,credit,and_assoc]

theorem created {p f b e y} (h : applyEvent p f b e=some y)
    {k} (u : e.what=.event k) :
    y.cash=b.cash ∧ y.added=b.added ∧ y.freed=b.freed ∧ k ∉ b.raised := by
  have g := (exact ..).mp h
  simp only [Allowed,u] at g
  obtain ⟨i,_,a,_,_,rfl⟩ := g
  cases q : i.direction <;> simp [add,q,a]

theorem paid {p f b e y} (h : applyEvent p f b e=some y)
    (cap : b.payable<b.cash) {k m} (u : e.what=.money k m) :
    k ∈ b.raised ∧ k ∉ b.settled ∧ k ∈ y.settled ∧ m.received=true ∧
    ((m.sender=p.holder ∧ m.recipient=p.giver ∧ y.cash+m.units=b.cash ∧
      y.payable+m.units=b.payable) ∨
    (m.sender=p.giver ∧ m.recipient=p.holder ∧ y.cash=b.cash+m.units ∧
      y.expected+m.units=b.expected)) := by
  have g := (exact ..).mp h
  simp only [Allowed,u] at g
  obtain ⟨i,_,d,a,r,_,s,t,n,w,rfl⟩ := g
  refine ⟨d,a,?_,r,?_⟩
  · cases q : i.direction <;> simp [posted,q]
  · cases q : i.direction
    · left
      simp [shift,posted,q] at w s t ⊢
      exact ⟨s,t,by omega,by omega⟩
    · right
      simp [shift,posted,q] at w s t ⊢
      exact ⟨s,t,by omega,by omega⟩

theorem safe {p f b e y} (h : applyEvent p f b e=some y)
    {w} (a : sound w b) : sound w y := by
  have g := (exact ..).mp h
  cases u : e.what with
  | event k =>
    simp only [Allowed,u] at g
    obtain ⟨i,_,_,_,m,rfl⟩ := g
    cases q : i.direction <;> simp [add,sound,q] at m a ⊢ <;> omega
  | money k m =>
    simp only [Allowed,u] at g
    obtain ⟨i,_,_,_,_,_,_,_,_,v,rfl⟩ := g
    cases q : i.direction <;> simp [posted,sound,q] at v a ⊢ <;> omega
end Dogma.Reserve.Steps
