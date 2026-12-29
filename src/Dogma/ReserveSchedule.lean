import Dogma.ReserveTrials
set_option autoImplicit false
namespace Dogma.Reserve

inductive Change where | free | replenish deriving DecidableEq, Repr
structure Instruction where
  deal : Deal
  signed : Moment
  event : Key
  amount : Nat
  direction : Change
  deriving DecidableEq, Repr
structure Duty where
  byWhom : Person
  forWhom : Person
  amount : Nat
  deriving DecidableEq, Repr
def shift (p : Pact) (x : Instruction) :=
  match x.direction with
  | .free => Duty.mk p.holder p.giver x.amount
  | .replenish => Duty.mk p.giver p.holder x.amount

def adjustment (p : Pact) (x : Instruction) (t : Moment) (e : Trigger) :=
  p.agreed && p.giver != p.holder && admitted p.asset && decide (0<x.amount) &&
    x.deal==p.deal && e.deal==p.deal && e.event==x.event && e.atTime.inside x.signed t &&
    e.atTime.through p.untilDay
def schedule (p : Pact) (a : Option Instruction) (t : Moment) (xs : List Trigger) :=
  a.bind fun x =>
    if xs.any (adjustment p x t) then some (shift p x) else none
theorem schedule_iff (p a t xs d) : schedule p a t xs=some d ↔
    ∃ x, a=some x ∧ (∃ e ∈ xs, p.agreed=true ∧ p.giver≠p.holder ∧
    admitted p.asset=true ∧ 0<x.amount ∧ x.deal=p.deal ∧ e.deal=p.deal ∧ e.event=x.event ∧
    x.signed.through e.atTime=true ∧ e.atTime.through t=true ∧ e.atTime.through p.untilDay=true) ∧ shift p x=d := by
  simp [schedule,Option.bind_eq_some,adjustment,List.any_eq_true,Moment.inside,
    Bool.and_eq_true,and_assoc]
theorem duplicate (p a t xs) : schedule p a t (xs++xs)=schedule p a t xs := by
  cases a <;> simp [schedule,List.any_eq_true,Joint.append]


def estimate (p : Pact) (reserve risk : Nat) := Duty.mk p.holder p.giver (reserve-risk)

structure Parts where
  returned : Nat
  used : Nat
  held : Nat
  deriving DecidableEq, Repr

def releaseFirst (n r d : Nat) : Parts :=
  ⟨min n r,min (n-r) d,n-r-d⟩
def spendFirst (n r d : Nat) : Parts :=
  ⟨min (n-d) r,min n d,n-d-r⟩
theorem split (n r d) :
    let a := releaseFirst n r d
    let b := spendFirst n r d
    a.returned+a.used+a.held=n ∧ b.returned+b.used+b.held=n ∧
    a.returned≤r ∧ b.returned≤r ∧ a.used≤d ∧ b.used≤d ∧ a.held=b.held := by
  simp [releaseFirst,spendFirst]; omega

theorem commute (n r d) : releaseFirst n r d=spendFirst n r d ↔
    n=0 ∨ r=0 ∨ d=0 ∨ r+d≤n := by
  simp [releaseFirst,spendFirst]; omega

def conflict (release maximum : Nat) :=
  let x := releaseFirst 10 release (min 8 maximum)
  let y := spendFirst 10 release (min 8 maximum)
  [x.returned,x.used,y.used,y.returned,(x==y).toNat,x.held,
   x.returned+(if x.used=8 then x.held else 0)]



def pending (r : Reading) (v : Illustration) (x : File) (i : Instruction) (e : Trigger)
    (t : Moment) (u : Option Moment) :=
  (settle r v x e.atTime u .none).bind fun a =>
    if matchClaim x.pact x.due && !a.closed && (i.direction==Change.replenish ||
        (decide (i.amount≤a.held) && decide (i.amount<x.funding.sent))) then
      schedule x.pact (some i) t [e]
    else none

theorem pending_iff (r v x i e t u d) : pending r v x i e t u=some d ↔
    (∃ a, settle r v x e.atTime u .none=some a ∧ matchClaim x.pact x.due=true ∧ a.closed=false ∧
      (i.direction=.replenish ∨ i.amount≤a.held ∧ i.amount<x.funding.sent)) ∧
      adjustment x.pact i t e=true ∧ shift x.pact i=d := by
  cases h : settle r v x e.atTime u .none with
  | none => simp [pending,h]
  | some a =>
    simp [pending,h,schedule]
    split <;> simp_all
    rename_i bad
    intro good still size lower
    have := (bad good still).2 size
    omega

theorem notMore (r v x i e t u d) (ok : pending r v x i e t u=some d)
    (dir : i.direction=.free) :
    d.byWhom=x.pact.holder ∧ d.forWhom=x.pact.giver ∧ 0<d.amount ∧
      d.amount<x.funding.sent ∧
      d.amount+draw r v x (beforeEnd e.atTime u)≤x.funding.sent := by
  obtain ⟨⟨a,z,_,_,c⟩,term,rfl⟩ := (pending_iff ..).mp ok
  have h := no_repeat _ _ _ _ _ _ _ z
  have pos : 0<i.amount := by
    simp only [adjustment,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at term
    exact term.2.2.2.1
  simp [shift,dir,pos] at c ⊢
  omega

namespace Tests
def third := [Trigger.mk 1 8 ⟨3,1⟩]
def table : Instruction := ⟨1,⟨2,0⟩,8,4,.free⟩
theorem actual :
    let due := fun x i u => pending .automatic .independent x i ⟨1,8,⟨3,1⟩⟩ t u
    let openFile := rental 1 2 6
    due openFile table none=some ⟨3,2,4⟩ ∧
    due openFile {table with amount:=200} none=none ∧
    due openFile {table with amount:=10} none=none ∧
    due openFile {table with direction:=.replenish,amount:=11} none=some ⟨2,3,11⟩ ∧
    due openFile table (some ⟨3,0⟩)=none ∧ due openFile table (some ⟨3,1⟩)=none ∧
    due openFile table (some ⟨3,2⟩)=some ⟨3,2,4⟩ ∧
    due {openFile with funding:={payment with time:=⟨3,2⟩}} table none=none ∧
    due (rental 1 7 6) table none=none ∧ due base table none=none ∧
    (spendFirst 10 4 8).returned=2 := by
  repeat' first | apply And.intro | rfl

theorem competing :
    estimate pact 10 6=⟨3,2,4⟩ ∧ schedule pact none t third=none ∧
    schedule {pact with agreed:=false} (some table) t third=none ∧
    schedule {pact with giver:=3} (some table) t third=none ∧
    schedule pact (some table) t [⟨1,8,⟨4,0⟩⟩]=none ∧
    schedule pact (some table) t [⟨1,8,⟨3,9⟩⟩]=some ⟨3,2,4⟩ ∧
    schedule pact (some table) t third=some ⟨3,2,4⟩ ∧
    schedule pact (some table) ⟨3,0⟩ third=none ∧
    schedule pact (some {table with signed:=⟨3,2⟩}) t third=none ∧
    schedule pact (some {table with direction:=.replenish}) t third=some ⟨2,3,4⟩ ∧
    conflict 6 8=[6,4,8,2,0,0,6] ∧ conflict 2 8=[2,8,8,2,1,0,2] ∧
    conflict 0 8=[0,8,8,0,1,2,2] := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Reserve
