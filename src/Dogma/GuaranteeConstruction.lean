import Dogma.GuaranteeProject
import Dogma.EventKeys
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Guarantee.Settlement.Construction
open Guarantee.Call Guarantee.Ledger Guarantee.Review

structure Job where
  p : File
  work : Bond
  owed : Bond
  advance : Item Delivery
  repayment : Bond
  valid : Bool
  choice : Nomination
  requested : Order
  sent : Request
  event : Key
  credits : List (Item Delivery)



def date (j : Job) := point j.sent.main.sent
def delivered (j : Job) := j.credits.filter fun e => e.time.through (date j)
def returned (j : Job) := volume j.repayment (date j) (delivered j)
def site (j : Job) : Site :=
  ⟨j.work,j.owed,j.advance,⟨j.repayment,j.advance.what.units,returned j,j.valid⟩⟩
def ask (j : Job) : Demand :=
  ⟨j.sent.main.guarantee,j.sent.main.fromParty,j.sent.main.toParty,j.sent.subject,
    j.sent.ground,j.sent.requested⟩
def receipts (j : Job) :=
  Trace.ordered (delivered j) &&
  EventKeys.distinct (j.advance.uid::j.sent.main.demand::(delivered j).map Item.uid) &&
  (delivered j).all (fun e => j.advance.time.earlier e.time && e.time.earlier (date j))
def ground (j : Job) :=
  receipts j && j.advance.time.earlier (date j) && issuedFor j.p j.sent &&
    j.p.original.quantity==Obligations.IndependentGuarantee.Quantity.fixed j.advance.what.units &&
    applied j.choice j.p.original (site j) j.requested (ask j) j.event silent (date j)

theorem required (j) :
    ground j=true ↔
    Trace.Admissible (delivered j) ∧
    EventKeys.Unique (j.advance.uid::j.sent.main.demand::(delivered j).map Item.uid) ∧
    (∀ e ∈ delivered j, j.advance.time.earlier e.time=true ∧ e.time.earlier (date j)=true) ∧
    j.advance.time.earlier (date j)=true ∧ issuedFor j.p j.sent=true ∧
    j.p.original.quantity=.fixed j.advance.what.units ∧
    SameSite (site j) j.requested (date j) ∧
    issue j.choice j.p.original j.repayment j.requested=true ∧
    returned j<j.advance.what.units ∧ called j.p.original (ask j)=true ∧
    j.sent.ground=j.event ∧ Received j.repayment (date j) (delivered j) 0 ∧
    j.sent.requested=j.advance.what.units ∧ j.repayment.conduct=.doAct ∧
    j.repayment.units=j.advance.what.units ∧
    (∃ c,j.repayment.object=.money c ∧ j.p.original.object=.money c) ∧
    j.p.original.issued.through (date j)=true ∧ (date j).day≤j.p.original.last ∧
    Calculates silent (date j).day j.p.original.quantity j.advance.what.units := by
  simp only [ground,receipts,Bool.and_eq_true,Trace.ordered_iff,EventKeys.distinct_iff,
    List.all_eq_true,beq_iff_eq,applied_iff,← received_iff,site,ask,returned,and_assoc]

def statement (j : Job) (e : Item Payment) (t : Moment) :=
  (ground j,report j.p j.sent e t silent (fun _ => false))
theorem invariant (j valid e t) :
    statement {j with valid:=valid} e t=statement j e t := rfl

def ordinary (j : Job) (e : Item Payment) (t : Moment) :=
  if ground j && e.uid != j.sent.main.demand && e.uid != j.advance.uid &&
      (delivered j).all (fun u => u.uid != e.uid) then
    (run j.p j.sent e t silent (fun _ => false)).toOption
  else none

theorem same (j e t z) :
    ordinary j e t=some z ↔ ground j=true ∧ e.uid≠j.sent.main.demand ∧ e.uid≠j.advance.uid ∧
      (∀ u ∈ delivered j, u.uid≠e.uid) ∧ Logged j.p j.sent e t silent (fun _ => false) z := by
  rw [← run_iff]
  unfold ordinary
  cases run j.p j.sent e t silent (fun _ => false) <;>
    simp [Except.toOption,List.all_eq_true,and_assoc]

theorem allDifferent (j e t z) (h : ordinary j e t=some z) :
    EventKeys.Unique (e.uid::j.advance.uid::j.sent.main.demand::(delivered j).map Item.uid) := by
  obtain ⟨g,d,a,f,_⟩ := (same ..).mp h
  refine .add ?_ ((required ..).mp g).2.1
  simp only [List.mem_cons,List.mem_map]
  rintro (k|k|⟨u,m,k⟩)
  · exact a k
  · exact d k
  · exact f u m k

theorem separate (j valid e t) :
    ordinary {j with valid:=valid} e t=ordinary j e t := rfl
end Dogma.Guarantee.Settlement.Construction
