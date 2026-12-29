import Dogma.RiskOrders


set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Indemnify.Ballots

structure Record where
  incident : Incident
  choice : Ballot
  known : Moment
  deriving DecidableEq, Repr

def identified (w : Window) (a : Agreement) (i : Incident) (r : Record) :=
  a.group.kind==.corporate && r.incident==i && i.date.through r.known &&
    r.known.through w.seen && i.target==r.choice.voter &&
    r.choice.linked==a.group.obligor.person && r.choice.voter != a.group.obligor.person &&
    r.choice.voter != a.group.claimant.person &&
    match a.risk with | .vote who _ => who==r.choice.voter | _ => false

def Identified (w : Window) (a : Agreement) (i : Incident) (r : Record) :=
  a.group.kind=.corporate ∧ r.incident=i ∧ i.date.through r.known=true ∧
  r.known.through w.seen=true ∧ i.target=r.choice.voter ∧
  r.choice.linked=a.group.obligor.person ∧ r.choice.voter≠a.group.obligor.person ∧
  r.choice.voter≠a.group.claimant.person ∧ ∃ v, a.risk=.vote r.choice.voter v

theorem identified_iff (w a i r) : identified w a i r=true ↔ Identified w a i r := by
  cases k : a.risk <;> simp [identified,Identified,k,and_assoc]



def result (w : Window) (a : Agreement) (i : Incident) (xs : List Loss) (b : Option Record) :=
  match a.risk with
  | .vote _ _ => do
    let r ← b
    if !(identified w a i r && occurs .both .included a i w.cut && w.cut.through w.seen) then none
    else if upset a r.choice then amount w a i xs .occurrence else some 0
  | _ => obligationAmount .both .included w a i xs .occurrence

theorem vote_iff (w a i xs b n who expected) (h : a.risk=.vote who expected) (pos : 0<n) :
    result w a i xs b=some n ↔
      ∃ r, b=some r ∧ Identified w a i r ∧ occurs .both .included a i w.cut=true ∧
      w.cut.through w.seen=true ∧ r.choice.vote≠expected ∧ amount w a i xs .occurrence=some n := by
  cases b with
  | none => simp [result,h]
  | some r =>
    by_cases k : identified w a i r=true ∧ occurs .both .included a i w.cut=true ∧
      w.cut.through w.seen=true
    · obtain ⟨k,l,m⟩ := k
      have id := (identified_iff ..).mp k
      obtain ⟨_,_,_,_,_,u,v,z,t,d⟩ := id
      rw [h] at d
      cases d
      by_cases x : r.choice.vote=expected <;>
        simp [result,h,k,l,m,← identified_iff,upset,u,v,z,x,Ne.symm (Nat.ne_of_gt pos)]
    · simp [result,h,← identified_iff,Bool.and_eq_true,and_assoc] at *
      split
      · simp; intro j q e; exact Bool.noConfusion ((k j q).symm.trans e)
      · rename_i g; simp at g
        exact Bool.noConfusion ((k g.1.1 g.1.2).symm.trans g.2)

namespace Checks
open Indemnify.Trials
def slip (v : Nat) : Record := ⟨Indemnify.Trials.event vote,⟨6,1,v⟩,day 6⟩
def atVote (b) :=
  result window vote (Indemnify.Trials.event vote) [loss vote 1 40000] b
theorem ballots :
    atVote (some (slip 0))=some 32000 ∧ atVote (some (slip 1))=some 0 ∧
    atVote none=none ∧ atVote (some {slip 0 with choice:=⟨7,1,0⟩})=none ∧
    atVote (some {slip 0 with choice:=⟨6,2,0⟩})=none ∧
    atVote (some {slip 0 with incident:={(slip 0).incident with key:=13}})=none ∧
    atVote (some {slip 0 with incident:={(slip 0).incident with contract:=32}})=none ∧
    atVote (some {slip 0 with incident:={(slip 0).incident with date:=day 4}})=none ∧
    atVote (some {slip 0 with known:=day 4})=none ∧
    atVote (some {slip 0 with known:=day 31})=none := by
  repeat' first | apply And.intro | rfl
end Checks
end Dogma.Indemnify.Ballots
