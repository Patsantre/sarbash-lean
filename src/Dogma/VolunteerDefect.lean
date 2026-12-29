import Dogma.HarmedStock
import Dogma.InitiativeDefect
import Dogma.OrderWork


set_option autoImplicit false
namespace Dogma.Defects.Volunteer
open Actor Stock

inductive Reason where | assumesOrder | wantsClaim
  deriving Repr, DecidableEq
structure Purpose where
  about : Bond
  delivery : Item Delivery
  why : Reason
  noted : Moment
  deriving Repr, DecidableEq

def supported (c : Case) (p : Purpose) :=
  c.frame.principal.debtor != c.frame.principal.creditor &&
  p.about==c.frame.principal && p.delivery==c.frame.proposal &&
  p.noted.through p.delivery.time && c.frame.proposal.time.through c.asOf

def evaluate (v c complete p) :=
  if supported c p then report v c complete else none

theorem motive (v c complete p a) :
    evaluate v c complete {p with why:=a}=evaluate v c complete p := rfl

theorem independentDuty (v c complete p r) (h : evaluate v c complete p=some r) :
    complete=true ∧ p.about=c.frame.principal ∧ p.delivery=c.frame.proposal ∧
    ¬Commissioned c.frame ∧ r.1≠some c.frame.principal.debtor ∧
    (∀ k, r.1=some k ↔ Bad c ∧ k=c.frame.proposal.what.giver) ∧
    (∀ k, r.2=some k ↔ c.separateLapse=true ∧ c.deadline.earlier c.asOf=true ∧
      c.frame.principal.debtor=k) := by
  rw [evaluate,if_result] at h
  obtain ⟨full,_,_,no,_,_⟩ := (initiative_iff ..).mp h.2
  have d := h.1
  simp only [supported,Bool.and_eq_true,beq_iff_eq,and_assoc] at d
  subst complete
  obtain ⟨link,ex,late⟩ := own_act_only v c r h.2
  exact ⟨rfl,d.2.1,d.2.2.1,no,ex,link,fun k => by rw [late,delay_iff]⟩

def lossAt (v c complete) (p : Purpose) (x y z) :=
  if p.why==Reason.assumesOrder && matchesLot c x y z then
    (evaluate v c complete p).bind Prod.fst else none

theorem damage (v c complete p x y z k) (h : lossAt v c complete p x y z=some k) :
    p.why=.assumesOrder ∧ complete=true ∧ Whole c x y z ∧
    ¬Commissioned c.frame ∧ k=c.frame.proposal.what.giver ∧ k≠c.frame.principal.debtor := by
  rw [lossAt,if_result,Bool.and_eq_true,beq_iff_eq,stock_iff,Option.bind_eq_some] at h
  obtain ⟨⟨a,d⟩,r,u,i⟩ := h
  obtain ⟨ok,_,_,f,ex,l,_⟩ := independentDuty _ _ _ _ _ u
  exact ⟨a,ok,d,f,((l k).mp i).2,by intro w; exact ex (w ▸ i)⟩

def explain (c : Case) (why : Reason) : Purpose := ⟨c.frame.principal,c.frame.proposal,why,⟨6,0⟩⟩
def mistaken := explain supply .assumesOrder
def aim := explain supply .wantsClaim

theorem episodes :
    lossAt .context supply true mistaken lot history harm=some 30 ∧
    lossAt .context supply false mistaken lot history harm=none ∧
    lossAt .context supply true mistaken lot history {harm with lost:=14}=none ∧
    lossAt .context supply true {mistaken with noted:=⟨6,2⟩} lot history harm=none ∧
    evaluate .context supply true aim=some (some 30,some 10) ∧
    evaluate .literal {supply with asOf:=⟨8,9⟩} true aim=some (some 30,none) ∧
    evaluate .literal {supply with asOf:=⟨8,10⟩} true aim=some (some 30,some 10) ∧
    evaluate .context {supply with defect:=false} true aim=some (none,some 10) ∧
    evaluate .context {supply with frame:={supply.frame with directions:=[instruction true false]}}
      true aim=none ∧
    evaluate .literal supply true {aim with about:={aim.about with source:=100}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Defects.Volunteer
