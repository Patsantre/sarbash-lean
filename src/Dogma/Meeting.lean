import Dogma.Quality
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Quality.Meeting

structure Pact where
  deal : Deal
  opens : Moment
  ends : Moment
  members : List Person
  plan : List Vote

def answers (p : Pact) (v : Vote) (xs : List (Item Vote)) :=
  xs.filter fun x => x.deal==p.deal && x.what.member==v.member && x.what.agenda==v.agenda &&
    p.opens.through x.time && x.time.through p.ends

def poll (p : Pact) (v : Vote) (xs : List (Item Vote)) :=
  match answers p v xs with
  | [e] => some (cast p.deal v e)
  | _ => none

theorem ballot (p v xs) : poll p v xs=some true ↔
    ∃ e, answers p v xs=[e] ∧ e.deal=p.deal ∧ e.what.member=v.member ∧
      e.what.agenda=v.agenda ∧ e.what.yes=v.yes := by
  unfold poll
  cases answers p v xs with
  | nil => simp
  | cons a t => cases t <;> simp [vote_iff,eq_comm (a:=a)]

def performed (p : Pact) (xs : List (Item Vote)) :=
  decide (p.plan≠[]) && EventKeys.distinct (xs.map Item.uid) &&
  p.plan.all fun v => decide (v.member∈p.members) && poll p v xs==some true

theorem allMembers (p xs) : performed p xs=true ↔
    p.plan≠[] ∧ EventKeys.Unique (xs.map Item.uid) ∧
    ∀ v∈p.plan, v.member∈p.members ∧ (∃ e, answers p v xs=[e] ∧ e.deal=p.deal ∧
      e.what.member=v.member ∧ e.what.agenda=v.agenda ∧ e.what.yes=v.yes) := by
  simp [performed,EventKeys.distinct_iff,List.all_eq_true,ballot,and_assoc]

def pair : Pact := ⟨3,⟨3,0⟩,⟨3,9⟩,[10,20],[⟨10,4,true⟩,⟨20,4,false⟩]⟩
def first : Item Vote := ⟨1,3,⟨3,1⟩,⟨10,4,true⟩⟩
def second : Item Vote := ⟨2,3,⟨3,1⟩,⟨20,4,false⟩⟩
def opposite : Item Vote := {second with uid:=3,what:=Vote.mk 20 4 true}
theorem trial :
    performed pair [first,second]=true ∧ performed pair [second,first]=true ∧
    performed pair [first]=false ∧ poll pair second.what [opposite]=some false ∧
    poll pair second.what [second,opposite]=none ∧
    performed pair [first,second,opposite]=false ∧
    performed pair [first,{second with uid:=1}]=false ∧
    performed pair [first,{second with deal:=5}]=false ∧
    performed pair [first,{second with time:=⟨4,1⟩}]=false ∧
    performed pair [first,{second with what:=⟨20,8,false⟩}]=false ∧
    performed {pair with members:=[10]} [first,second]=false := by decide
end Dogma.Quality.Meeting
