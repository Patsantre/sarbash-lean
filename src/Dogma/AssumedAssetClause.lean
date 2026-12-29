import Dogma.AssumedAsset



set_option autoImplicit false
namespace Dogma.Assumption.Protection.Property
open Defence (Time)
open Obligations.ClaimTransfer.Future (later)

inductive Term where | promise | transfer | release
  deriving DecidableEq
structure Position where
  newParty : Option Time
  freedom : Option Time
  continues : Option Bool
  deriving DecidableEq

def change (v : Term) (t : Time) (w : Time) :=
  let d:=later t w
  Position.mk (some (if v=.transfer then d else t)) (some d) (some true)
def decideOn (v : Term) (w : When) (x : Facts) : Option Position :=
  if v=.promise then
    some ⟨some x.ready,some x.ready,maintained .quotation w x.deed x.item x.ready x.cut x.seen⟩
  else match status x with
    | .missing => none
    | .kept => some ⟨if v=.transfer then none else some x.ready,none,some true⟩
    | .passed d => some (change v x.ready d)

theorem laterOf (a b c : Time) :
    later a b=c ↔ (a=c ∨ b=c) ∧ c.before a=false ∧ c.before b=false := by
  cases a; cases b; cases c
  simp only [later]
  split <;> simp_all [Obligations.Surety.Moment.before] <;> omega

def Freedom (x : Facts) (t : Time) :=
  ∃ d,Passed x d ∧ (x.ready=t ∨ d=t) ∧ t.before x.ready=false ∧ t.before d=false

theorem conditional (v w x) (t : Time) (g : Good x) (h : v≠.promise) :
    (∃ p,decideOn v w x=some p ∧ p.freedom=some t) ↔ Freedom x t := by
  simp only [Freedom,←laterOf,←fun d => known x d g]
  cases k : status x <;> simp [decideOn,k,h,change]

theorem whileWaiting (v w x) (h : v≠.promise) :
    (∃ p,decideOn v w x=some p ∧ p.freedom=none) ↔ ¬∃ m,Concerns x m := by
  rw [←retained]
  cases k : status x <;> simp [decideOn,k,h,change]

theorem stages (v w x) (q : Position) (g : Good x) (h : v≠.promise)
    (r : decideOn v w x=some q) :
    q.continues=some true ∧
    (q.newParty=none ↔ v=.transfer ∧ ¬∃ m,Concerns x m) ∧
    (v=.transfer → q.newParty=q.freedom) ∧
    (v=.release → q.newParty=some x.ready) ∧
    (∀ t,q.freedom=some t → Freedom x t) := by
  have ok (t : Time) (k : q.freedom=some t) := (conditional v w x t g h).mp ⟨q,r,k⟩
  rw [←retained]
  refine ⟨?_,?_,?_,?_,ok⟩ <;>
    cases v <;> cases e : status x <;> simp [decideOn,e,change] at h r ⊢ <;> subst q <;> simp

theorem promise (w x) :
    (∃ p,decideOn .promise w x=some p ∧ p.continues=some true) ↔
    fits w x.deed x.item x.ready x.cut x.seen=true ∧
    moved w x.deed.ref x.item x.ready x.cut x.seen x.deed.moves=some true := by
  simp [decideOn,maintained_iff]

theorem uncertain (v w x) (g : Good x) (h : v≠.promise) :
    decideOn v w x=none ↔ (∃ m,Concerns x m) ∧ ¬∃ d,Passed x d := by
  rw [←waiting x g]
  cases b : status x <;> simp [decideOn,b,h]
end Dogma.Assumption.Protection.Property
