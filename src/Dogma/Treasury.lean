import Dogma.RevivalExport
import Dogma.Redress
set_option autoImplicit false
namespace Dogma.Edict.Treasury
open Revival
open Redress.Delay (openAt)

inductive Reading where | judgment | alsoRepeal
  deriving Repr, DecidableEq
inductive Head where | storage | otherExpense | priceReceived
  deriving Repr, DecidableEq

structure Claim where
  caseFile : File
  shippedGoods : List (Item Shipment)
  index : Nat
  claimant : Person
  respondent : Person
  allegesViolation : Bool
  head : Head
  cost : Redress.Loss
  revival : Logic
  interval : Rule
  deriving Repr, DecidableEq

def orderOf (a : Claim) := a.caseFile.events.g
def endOf (a : Claim) := a.caseFile.events.liftedBy
def chapter (a : Claim) (t : Moment) :=
  let g := orderOf a
  valid g && g.target==a.caseFile.debt && g.binding && g.issued.through t &&
    (a.claimant==g.target.debtor || a.claimant==g.target.creditor) && a.allegesViolation

theorem challenge (a t) :
    chapter a t=true ↔
    valid (orderOf a)=true ∧ (orderOf a).target=a.caseFile.debt ∧ (orderOf a).binding=true ∧
    (orderOf a).issued.through t=true ∧
    (a.claimant=(orderOf a).target.debtor ∨ a.claimant=(orderOf a).target.creditor) ∧
    a.allegesViolation=true := by simp [chapter,and_assoc]

theorem presumption (b g xs t) (d : Bool) :
    reaches .inForce b {g with challenged:=d} xs t=reaches .inForce b g xs t := by
  simp [reaches,valid,noExit,bars]

def positions (a : Claim) (t : Moment) :=
  Trace.snapshot a.shippedGoods a.caseFile.debt.deal t
def decided (a : Claim) (c t : Moment) :=
  result a.revival a.interval a.caseFile c t
def restrictions (a : Claim) (t k : Moment) :=
  [Effect.mk (orderOf a).scope (decided a k t)]

def history (a : Claim) (t : Moment) :=
  let f := a.caseFile
  let g := orderOf a
  let es := positions a t
  coherent f.events && acceptable f.debt f.due (restrictions a t) es &&
  g.scope.covers a.index &&
  openAt (calendar f.debt f.due es) a.index g.starts

theorem permittedShipment (a t) (h : history a t=true) (p : Item Shipment)
    (member : p ∈ positions a t) (i : Nat)
    (low : p.what.part.lo≤i) (high : i<p.what.part.hi)
    (gl : (orderOf a).scope.lo≤i) (gh : i<(orderOf a).scope.hi) :
    (result a.revival a.interval a.caseFile p.time t).canShip=true := by
  simp only [history,Bool.and_eq_true] at h
  have trip := (((shipped ..).mp h.1.1.2).2 p member).2 i low high
  have k := ((position ..).mp trip).2.2
  exact k _ (List.mem_cons_self _ _) gl gh

def relief (v : Reading) (a : Claim) (t : Moment) :=
  lifted (orderOf a) (endOf a) t && (v== .alsoRepeal || (endOf a).result== .invalidity)



def gates (a : Claim) (t : Moment) (unlawful other : Bool) :=
  let g := orderOf a
  chapter a t && unlawful && other &&
    reaches .inForce a.caseFile.debt g a.caseFile.ways g.starts &&
    history a t && a.respondent==g.fromWho.treasury && a.respondent != g.fromWho.organ &&
    a.claimant != a.respondent && a.cost.atTime.earlier (endOf a).since &&
    a.head != .priceReceived && a.cost.id != g.target.key && g.id != g.target.key

def Leads (a : Claim) (t : Moment) (unlawful other : Bool) :=
  let g := orderOf a
  chapter a t=true ∧ unlawful=true ∧ other=true ∧
    PublicBar .inForce a.caseFile.debt g a.caseFile.ways g.starts ∧
    history a t=true ∧ a.respondent=g.fromWho.treasury ∧ a.respondent≠g.fromWho.organ ∧
    a.claimant≠a.respondent ∧ a.cost.atTime.earlier (endOf a).since=true ∧
    a.head≠.priceReceived ∧ a.cost.id≠g.target.key ∧ g.id≠g.target.key

theorem base (a t u y) : gates a t u y=true ↔ Leads a t u y := by
  simp [gates,Leads,reach,and_assoc]



def event (a : Claim) : Redress.Incident :=
  let g := orderOf a
  ⟨⟨g.id,g.target.deal,g.target.key,.derived g.target.key,g.fromWho.treasury,
      a.claimant,.doAct,g.target.object,g.scope.hi-g.scope.lo⟩,g.starts,.forbidden⟩

def claim (v : Reading) (a : Claim) (t : Moment) (u y : Bool) :=
  Redress.consequence (event a) t a.cost (gates a t u y && relief v a t)

theorem ground (v a t u y b) :
    claim v a t u y=some b ↔
    Leads a t u y ∧ lifted (orderOf a) (endOf a) t=true ∧
    (v=.alsoRepeal ∨ (endOf a).result=.invalidity) ∧
    Redress.Interest (event a) t a.cost ∧ a.cost.id≠(orderOf a).id ∧
    Redress.newDuty (event a) a.cost=b := by
  simp only [claim,Redress.cause,Bool.and_eq_true,base,relief, Bool.or_eq_true,beq_iff_eq]
  exact ⟨fun ⟨i,⟨g,l,r⟩,n,e⟩ => ⟨g,l,r,i,n,e⟩,fun ⟨g,l,r,i,n,e⟩ => ⟨i,⟨g,l,r⟩,n,e⟩⟩

theorem against (v a t u y b) (h : claim v a t u y=some b) :
    b.debtor=(orderOf a).fromWho.treasury ∧ b.debtor≠(orderOf a).fromWho.organ ∧
    b.creditor=a.claimant ∧ b.source=(orderOf a).id ∧ b.key≠(orderOf a).target.key := by
  obtain ⟨⟨_,_,_,_,_,e,n,_,_,_,d,_⟩,_,_,_,_,rfl⟩ := (ground ..).mp h
  exact ⟨rfl,fun p => n (e.trans p),rfl,rfl,d⟩

theorem gap (a t u y) :
    claim .alsoRepeal a t u y≠claim .judgment a t u y ↔
    Leads a t u y ∧ lifted (orderOf a) (endOf a) t=true ∧ (endOf a).result=.repeal ∧
    Redress.Interest (event a) t a.cost ∧ a.cost.id≠(orderOf a).id := by
  cases h : (endOf a).result with
  | repeal =>
    simp [claim,Redress.consequence,relief,h,Redress.relevant_iff,base,event,and_assoc]
    simp only [and_comm,and_assoc,and_left_comm]
  | invalidity =>
    have e : relief .alsoRepeal a t=relief .judgment a t := by
      unfold relief; rw [h]; rfl
    simp [claim,h,e]

end Dogma.Edict.Treasury
