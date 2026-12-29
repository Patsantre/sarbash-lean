import Dogma.InterestPeriod



set_option autoImplicit false
namespace Dogma.Interest
open Components

def position : List (Item Delivery) → Nat
  | [] => 0
  | e::es => max e.time.pos (position es)

theorem position_covers (xs : List (Item Delivery)) (e : Item Delivery) (h : e ∈ xs) :
    e.time.pos ≤ position xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [position]
    rcases List.mem_cons.mp h with rfl|u
    · omega
    · have c := ih u; omega

theorem close_day (xs : List (Item Delivery)) (e : Item Delivery) (d : Nat) (h : e ∈ xs) :
    e.time.through ⟨d,position xs⟩ = true ↔ e.time.day ≤ d := by
  rw [Moment.through_iff]
  have u := position_covers xs e h
  dsimp only
  omega

structure File where
  c : Relation
  split : Amount.Debt
  instruction : Option Amount.Sequence
  agreement : Option Amount.Agreement
  events : List (Item Delivery)
  deriving Repr, DecidableEq

def atClose (v : Amount.Reading) (f : File) (d : Nat) :=
  Amount.credit v f.c.bond f.agreement f.instruction f.split ⟨d,position f.events⟩ f.events

def outstanding (v : Amount.Reading) (f : File) : Schedule :=
  fun d => (atClose v f d).map Parts.capital

theorem capital_iff (v : Amount.Reading) (f : File) (d n : Nat) :
    outstanding v f d = some n ↔ Trace.Admissible f.events ∧
      f.split.parts.total = f.c.bond.units ∧ (∃ c, f.c.bond.object = .money c) ∧
      f.c.bond.debtor ≠ f.c.bond.creditor ∧ f.c.bond.conduct = .doAct ∧
      ∃ k p x, Amount.Selected v f.c.bond f.agreement k ∧
        Received f.c.bond ⟨d,position f.events⟩ f.events p ∧
        Amount.Applied k f.split.parts p x ∧ f.split.body - x.capital = n := by
  unfold outstanding atClose
  have m (u : Option Parts) :
      u.map Parts.capital = some n ↔ ∃ z, u = some z ∧ z.capital = n := by
    cases u <;> simp
  rw [m]
  simp only [Amount.credit_iff]
  constructor
  · rintro ⟨_,⟨a,b,c,j,y,k,p,x,h,g,t,rfl⟩,u⟩
    exact ⟨a,b,c,j,y,k,p,x,h,g,t,u⟩
  · rintro ⟨a,b,c,j,y,k,p,x,h,g,t,u⟩
    exact ⟨_,⟨a,b,c,j,y,k,p,x,h,g,t,rfl⟩,u⟩

structure Model where
  scope : Scope
  start : Beginning
  order : Amount.Reading
  deriving Repr, DecidableEq

def fee (v : Model) (f : File) (w : Window) (term : Rate) (curve : Schedule) :=
  let a := first f.c w v.start
  if liable (title v.scope f.c) && Trace.ordered f.events &&
      f.split.parts.total == f.c.bond.units && f.c.bond.debtor != f.c.bond.creditor &&
      decide (a ≤ w.untilDay) then
    accrue (outstanding v.order f) (rate curve term) a (w.untilDay-a)
  else none

def Payable (v : Model) (f : File) (w : Window) (term : Rate) (curve : Schedule) (z : Nat) :=
  let a := first f.c w v.start
  Positive v.scope f.c ∧ Trace.Admissible f.events ∧ f.split.parts.total=f.c.bond.units ∧
    f.c.bond.debtor≠f.c.bond.creditor ∧ ∃ days, a + days = w.untilDay ∧
    InterestDue (outstanding v.order f) (rate curve term) a days z

theorem fee_iff (v : Model) (f : File) (w : Window) (term : Rate) (curve : Schedule)
    (z : Nat) : fee v f w term curve = some z ↔ Payable v f w term curve z := by
  simp only [fee,Payable,← accrue_iff]
  constructor
  · intro h
    split at h
    · next g =>
      simp only [Bool.and_eq_true,title_iff,decide_eq_true_eq,Trace.ordered_iff,
        beq_iff_eq,bne_iff_ne,and_assoc] at g
      obtain ⟨i,j,k,l,m⟩ := g
      exact ⟨i,j,k,l,_,Nat.add_sub_of_le m,h⟩
    · cases h
  · rintro ⟨g,j,k,l,n,t,h⟩
    rw [if_pos (by simp [title_iff,g,Trace.ordered_iff,j,k,l,← t]; omega)]
    rwa [show w.untilDay - first f.c w v.start = n by omega]

def standard : Model := ⟨.citation,.receipt,.fixedLast⟩
def later : Model := {standard with start:=.breach}
def exampleWindow : Window := ⟨1,5,8⟩
def lending := {deal with purpose:=.loan}
def line (d : Nat) : Option Nat := if d < 5 then some 1 else some 2

def story (c : Relation) (n : Nat) : File :=
  ⟨{c with bond:={c.bond with units:=n}},⟨0,0,n,0,0,0⟩,none,none,
    [⟨4,17,⟨8,1⟩,⟨17,2,1,.money 1,n⟩⟩]⟩
def paidPart : File :=
  {story deal 100 with events:=[⟨2,17,⟨5,2⟩,⟨17,2,1,.money 1,40⟩⟩,
    ⟨3,17,⟨8,3⟩,⟨17,2,1,.money 1,60⟩⟩]}
def afterJudgment (a : Option Amount.Agreement) : File :=
  ⟨{deal with bond:=Amount.loan 1000},Amount.awarded,none,a,[Amount.event 2 2 600]⟩

theorem periodsMatter :
    situation deal exampleWindow .receipt .citation true 3 = (true,false) ∧
    situation deal exampleWindow .breach .citation true 3 = (false,false) ∧
    situation deal exampleWindow .breach .citation true 6 = (true,true) ∧
    situation deal exampleWindow .receipt .citation false 6 = (true,false) ∧
    situation deal exampleWindow .receipt .citation true 8 = (false,false) ∧
    situation lending exampleWindow .breach .citation true 3 = (true,false) ∧
    situation lending exampleWindow .breach .citation true 6 = (true,true) ∧
    fee standard (story deal 100) exampleWindow .refinancing line = some 1000 ∧
    fee later (story deal 100) exampleWindow .refinancing line = some 600 ∧
    fee later (story lending 100) exampleWindow .refinancing line = some 1000 ∧
    fee standard paidPart exampleWindow .refinancing line = some 760 ∧
    fee standard paidPart exampleWindow (.agreed 0) (fun _ => none) = some 0 ∧
    fee standard paidPart exampleWindow .refinancing (fun _ => none) = none ∧
    fee standard (story kept 100) exampleWindow .refinancing line = none ∧
    fee standard (afterJudgment none) ⟨2,4,3⟩ (.agreed 1) line = some 400 ∧
    fee standard (afterJudgment (some Amount.first)) ⟨2,4,3⟩ (.agreed 1) line = some 0 := by
  repeat' first | apply And.intro | rfl

theorem emptyWindow :
    let broken := {afterJudgment none with events:=[Amount.event 2 2 1,Amount.event 2 3 1]}
    let q := fun x d => fee standard x ⟨1,5,d⟩ .refinancing (fun _ => none)
    q (afterJudgment none) 1=some 0 ∧ q broken 1=none ∧ q broken 2=none ∧
    q {afterJudgment none with split:={Amount.awarded with body:=499}} 1=none ∧
    q {afterJudgment none with c:={deal with bond:={Amount.loan 1000 with creditor:=2}}}
      1=none := by
  repeat' first | apply And.intro | rfl

namespace Archive
def decoded (x : Nat) := if x == 0 then none else some (if x == 1 then 0 else x)

def charge (commercial exclude general fixed : Nat) : Option Nat :=
  let parties := if commercial == 1 then Activity.commercialCompany else Activity.household
  let c := {sale parties with contract:=if exclude == 1 then .excludeFee else .silent}
  let term := ((decoded fixed).map Rate.agreed).getD .refinancing
  if !liable (title .citation c) then some 0
  else (fee standard {story c 2100 with events:=[]} ⟨0,1,1⟩ term (fun _ => decoded general)).bind
    (fun x => roundHalfUp x (365*10000))

theorem edges :
    charge 1 0 0 0 = none ∧ charge 1 0 0 1 = some 0 ∧
    charge 1 0 0 35000 = some 20 ∧ charge 1 0 33892 0 = some 19 ∧
    charge 1 0 33893 0 = some 20 ∧ charge 1 0 35630 0 = some 20 ∧
    charge 1 0 35631 0 = some 21 ∧ charge 0 0 35000 0 = some 0 ∧
    charge 1 1 35000 35000 = some 0 := by
  repeat' first | apply And.intro | rfl

end Archive
end Dogma.Interest
