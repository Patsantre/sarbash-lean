import Dogma.Chapter01
import Dogma.ForfeitWriting


set_option autoImplicit false
namespace Dogma.One.Company
open Priority
open Forfeit (Trigger)
open Forfeit.Writing (Offer Reading Decision)

inductive Role where | member | manages
  deriving Repr, DecidableEq
structure Act where
  role : Role
  members : List Person
  managers : List Person
  actor : Person
  claimant : Person
  task : Object
  units : Nat
  undertaken : Bool
  deriving Repr, DecidableEq

abbrev Source := Item Act

def roster (a : Act) :=
  match a.role with
  | .member => a.members
  | .manages => a.managers

def debt (e : Source) : Bond :=
  ⟨e.uid,e.deal,e.uid,.corporate,e.what.actor,e.what.claimant,.doAct,e.what.task,e.what.units⟩

def accepted (e : Source) :=
  e.what.undertaken && decide (e.what.actor∈roster e.what) &&
    e.what.actor != e.what.claimant && decide (0<e.what.units)

def Grounded (e : Source) :=
  e.what.undertaken=true ∧
    ((e.what.role=.member ∧ e.what.actor∈e.what.members) ∨
    (e.what.role=.manages ∧ e.what.actor∈e.what.managers)) ∧
    e.what.actor≠e.what.claimant ∧ 0<e.what.units

theorem grounded (e : Source) : accepted e=true ↔ Grounded e := by
  cases h : e.what.role <;> simp [Grounded,accepted,roster,h,and_assoc]

def ask (e : Source) (q : Inquiry) (i : Issue) (t : Moment) :=
  if accepted e && e.time.through t then some (debt e,consideration .corporate i q)
  else none

theorem applies (e q i t b) :
    ask e q i t=some (b,.consider (.reached .obligation (.resolved (standard i)))) ↔
      Grounded e ∧ e.time.through t=true ∧ debt e=b ∧
      q.needed=true ∧ q.specific=.missing ∧ q.otherLaw=.missing ∧ q.clashWithNature=false := by
  have a : consideration .corporate i q=.consider (.reached .obligation (.resolved (standard i))) ↔
      q.needed=true ∧ q.specific=.missing ∧ q.otherLaw=.missing ∧ q.clashWithNature=false := by
    rw [← beq_iff_eq,← accesses,accesses_iff]
    simp [Subsidiary,layer,special_free,and_assoc]
  cases h : accepted e <;> cases u : e.time.through t <;> simp [ask,←grounded,h,u,a]

def consult (e : Source) (q : Inquiry) (t : Moment) :=
  accepted e && e.time.through t && accesses .corporate .penalty q

def test (e : Source) (q : Inquiry) (t : Moment) (g : Trigger)
    (v : Reading) (a : Offer) (p : Evidence) :=
  if consult e q t && Forfeit.Writing.samePaper a then
    some (Forfeit.Writing.rule v a (debt e) g p) else none

theorem written (e q t g v a p) : test e q t g v a p=some Decision.effective ↔
    Grounded e ∧ e.time.through t=true ∧ Subsidiary .corporate q ∧
    Forfeit.Writing.samePaper a=true ∧ Forfeit.Writing.Assented a (debt e) g ∧
    a.form≠.oral ∧ a.other=true ∧ p=.yes := by
  have base (u : Bool) (j : Decision) :
      (if u then some j else none)=some .effective ↔ u=true ∧ j=.effective := by
    cases u <;> simp
  rw [test,base,Forfeit.Writing.effective]
  simp [consult,grounded,accesses_iff,Forfeit.Writing.Valid,and_assoc]

def fromCash (c : Item Compact) : Source :=
  ⟨c.uid,c.deal,c.time,⟨.member,c.what.members,[],c.what.issuer,c.what.claimant,
    .money 1,c.what.sum,c.what.undertakes⟩⟩

theorem earlier (c : Item Compact) (q : Inquiry) :
    clause c q=true ↔ consult (fromCash c) q c.time=true ∧ c.what.penaltyClause=true := by
  simp [clause_iff,consult,fromCash,accepted,roster,Moment.through,accesses_iff,
    and_assoc,and_left_comm,and_comm]

theorem cash (c) : undertaken c=if accepted (fromCash c) then some (debt (fromCash c)) else none := by
  simp [undertaken,accepted,roster,fromCash,debt,List.any_eq_true]
end Dogma.One.Company
