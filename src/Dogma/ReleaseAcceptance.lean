import Dogma.ReleaseTests
import Dogma.ExchangeClosing
set_option autoImplicit false
namespace Dogma.Redress.Release
open Accepted (TypeOfSum entries parts total assessed agrees)
def awardKey (f : Accepted.File) (k : TypeOfSum) :=
  f.order.claim.key + (if k=.penalty then 16 else 17)

def chargeOf (f : Accepted.File) (k : TypeOfSum) := assessed (parts f f.decision.time k)
def saleWithFault (f : Accepted.File) : File :=
  ⟨f.order.claim,⟨f.order.claim,f.goods.act.time,.defective⟩,.usual,awardKey f .penalty,
    awardKey f .damages,1,chargeOf f .penalty,chargeOf f .damages,.yes⟩



private def convert (f : Accepted.File) (a : Item Accepted.Sum) : Item Delivery :=
  ⟨a.uid,a.deal,a.time,⟨awardKey f a.what.name,a.what.payer,
    a.what.recipient,.money 1,a.what.paid⟩⟩
def intoLedger (f : Accepted.File) :=
  (entries f f.decision.time).map (convert f)
def agreedCharges (f : Accepted.File) :=
  agrees (parts f f.decision.time .penalty) && agrees (parts f f.decision.time .damages)

def leg (f : Accepted.File) (k : TypeOfSum) :=
  component (saleWithFault f) (awardKey f k) (chargeOf f k)

private theorem projected (f : Accepted.File) (k : TypeOfSum)
    (es : List (Item Accepted.Sum))
    (ok : ∀ e ∈ es, Accepted.relevant f f.decision.time e=true) :
    volume (leg f k) f.decision.time
      ((es.map (convert f)).filter fun e => f.goods.act.time.through e.time) =
    total (es.filter (fun e => e.what.name == k)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := ok e (by simp)
    simp only [Accepted.relevant,Bool.and_eq_true,beq_iff_eq,and_assoc] at he
    obtain ⟨a,_,c,d,u,v⟩ := he
    have q : f.goods.act.time.through (convert f e).time=true := by
      simp [convert,Moment.through,u]
    have rest := ih (fun w m => ok w (by simp [m]))
    simp only [List.map_cons,List.filter_cons,q,if_true,volume,rest]
    cases k <;> cases r : e.what.name <;>
      by_cases n : e.what.paid=0 <;>
      simp [convert,leg,component,saleWithFault,awardKey,Bond.direct,total,a,c,d,r,v,n,
        Nat.pos_of_ne_zero,Bool.and_eq_true] <;> split <;> omega

theorem sameAmounts (f : Accepted.File) :
    ledger (saleWithFault f) f.decision.time (intoLedger f) =
      ⟨chargeOf f .penalty,chargeOf f .damages,total (parts f f.decision.time .penalty),
        total (parts f f.decision.time .damages)⟩ := by
  have ok : ∀ e ∈ entries f f.decision.time, Accepted.relevant f f.decision.time e=true :=
    fun _ m => (List.mem_filter.mp m).2
  unfold ledger
  exact congr (congrArg (Ledger.mk (chargeOf f .penalty) (chargeOf f .damages))
    (projected f .penalty _ ok)) (projected f .damages _ ok)

theorem bothFromLedger (f : Accepted.File) (h : Trace.Admissible f.awards)
    (agree : agreedCharges f=true) :
    Accepted.bothBefore f=true ↔ 0 < chargeOf f .penalty ∧ 0 < chargeOf f .damages ∧
      whole .both .distinct (ledger (saleWithFault f) f.decision.time (intoLedger f))=true := by
  rw [sameAmounts]
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp agree
  simp [Accepted.bothBefore,Accepted.met,Trace.ordered_iff,h,a,b,whole,paid,chargeOf]
  omega

def result (v : Accepted.View) (f : Accepted.File) (t : Moment) :=
  if !f.decision.time.through t then ([],Evidence.unknown)
  else if Accepted.entered f t && agreedCharges f && f.faulty then
    let w := released .both .distinct (saleWithFault f) f.decision.time (intoLedger f)
    ((Accepted.answers v f t).map fun z => response v f z.finalReceipt (w.allows true),w)
  else if Accepted.entered f t && !f.faulty && f.awards.isEmpty then
    ((Accepted.answers v f t).map fun z => response v f z.finalReceipt false,Evidence.no)
  else ([], Evidence.conflict)

inductive ReturnSource where | compensationOnly | separateTitle | absent deriving Repr, DecidableEq
def redelivery (why : ReturnSource) (f : Accepted.File) :=
  f.goods.received && why==ReturnSource.separateTitle

theorem noTitle (f : Accepted.File) :
    redelivery .compensationOnly f=false ∧
    (∀ es, redelivery .compensationOnly {f with awards:=es}=false) := by simp [redelivery]

theorem consistent (f : Accepted.File) (a : f.otherGround=false) (h : f.faulty=false) :
    Accepted.classify .acceptance f true=.ended ∧
    Accepted.classify .qualitySurvives f true=.ended := by
  simp [Accepted.end_iff,Accepted.Ended,a,h]

theorem sameEvidence :
    ledger (saleWithFault Accepted.accepted) Accepted.t (intoLedger Accepted.accepted)=
      ⟨2,3,2,3⟩ ∧
    result .acceptance Accepted.accepted Accepted.t=([some .acceptance],.no) ∧
    result .qualitySurvives Accepted.accepted Accepted.t=([some .neither],.no) ∧
    result .qualitySurvives Accepted.delayed Accepted.t=([some .acceptance],.no) ∧
    result .acceptance (Accepted.file 2 true .unknown) Accepted.t=([some .neither,some .acceptance],.no) ∧
    redelivery .compensationOnly Accepted.accepted=false ∧ redelivery .separateTitle Accepted.accepted=true := by
  repeat' first | apply And.intro | rfl

namespace InstalmentChecks
open Accepted (accepted fine loss t bothBefore outcome)
def unit (pos : Nat) : Item Accepted.Sum :=
  {fine with uid:=pos+20,time:=⟨5,pos⟩,what:={fine.what with paid:=1}}
def splitFine (a b : Item Accepted.Sum) := {accepted with awards:=[unit 3,a,b]}
def splitBill := splitFine (unit 4) loss
def foreignLoss := {loss with what:={loss.what with debt:=97}}
def conflict := splitFine {unit 4 with what:={(unit 4).what with fullAmount:=1}} loss
def receipts (f : Accepted.File) := ledger (saleWithFault f) f.decision.time (intoLedger f)
theorem byParts :
    bothBefore splitBill=true ∧ receipts splitBill=⟨2,3,2,3⟩ ∧
    result .qualitySurvives splitBill t=([some .neither],.no) ∧
    result .acceptance splitBill t=([some .acceptance],.no) ∧
    result .acceptance splitBill ⟨5,5⟩=([],.unknown) ∧
    outcome .qualitySurvives splitBill=[.remains] ∧
    outcome .qualitySurvives {accepted with awards:=[unit 3,loss]}=[.noConclusion] ∧
    receipts (splitFine (unit 4) foreignLoss)=⟨2,0,2,0⟩ ∧
    bothBefore (splitFine (unit 4) foreignLoss)=false ∧
    bothBefore (splitFine (unit 4) {loss with what:={loss.what with payer:=99}})=false ∧
    bothBefore (splitFine (unit 4) {loss with deal:=99})=false ∧
    bothBefore (splitFine (unit 4) {loss with time:=⟨5,7⟩})=false ∧
    bothBefore conflict=false ∧ result .qualitySurvives conflict t=([],.conflict) ∧
    bothBefore (splitFine (unit 3) loss)=false ∧
    result .qualitySurvives (splitFine (unit 3) loss) t=([],.conflict) ∧
    result .qualitySurvives (splitFine {unit 4 with uid:=23} loss) t=([],.conflict) ∧
    redelivery .compensationOnly splitBill=false := by
  repeat' first | apply And.intro | rfl
end InstalmentChecks
end Dogma.Redress.Release
