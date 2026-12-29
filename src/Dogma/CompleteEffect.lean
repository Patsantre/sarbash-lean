import Dogma.CompleteShop
import Dogma.CompleteAct
set_option autoImplicit false
namespace Dogma.Fulfilment

inductive History where
  | doAct (p : Positive)
  | abstain (debt : Bond) (w : Ban)

inductive Reason where
  | full (debt : Bond)
  | kept (debt : Bond) (clock : Clock) (last : Moment)
  deriving Repr, DecidableEq

def resolve (v : Standard.Reading) (t : Moment) : History → Option Reason
  | .doAct p => if performance v p t then some (.full p.terms.claim) else none
  | .abstain b w => if progress b w t==some .completed then some (.kept b w.clock w.finish) else none



def effect (v : Standard.Reading) (t : Moment) (h : History) :=
  if (resolve v t h).isSome then Accepted.State.ended else .noConclusion

def Executed (v : Standard.Reading) (t : Moment) : History → Prop
  | .doAct p => Proper v p t
  | .abstain b w =>
    Ready b w t ∧ ¬Breach b w t ∧ w.complete=true ∧
      reaches w.clock w.start t=true ∧ reaches w.clock w.finish t=true

theorem authority (v t h) : effect v t h=.ended ↔ Executed v t h := by
  cases h with
  | doAct p =>
    cases e : performance v p t <;> simp [effect,resolve,Executed,←proper_iff,e]
  | abstain b w =>
    have e := progress_iff b w t .completed
    change progress b w t=some .completed ↔ Executed v t (.abstain b w) at e
    rw [←e]
    simp [effect,resolve]
    split <;> simp_all

theorem rightReason (v t h p) :
    resolve v t h=some p ↔
    Executed v t h ∧ p=(match h with
      | .doAct x => .full x.terms.claim
      | .abstain b w => .kept b w.clock w.finish) := by
  rw [←authority]
  cases h <;> simp only [effect,resolve] <;> split <;> simp [eq_comm]

theorem notConverse (v t h) : effect v t h≠.remains := by
  unfold effect; split <;> decide

theorem banEnds (v t b w) :
    effect v t (.abstain b w)=.ended ↔ progress b w t=some .completed := by
  rw [authority,progress_iff]; rfl

theorem shop (r : Shop.Record) (v) (ok : Shop.valid r=true) :
    effect v (close (CommonFrame.district r))
      (.abstain (Shop.restraint r.terms) (period (CommonFrame.district r)))=.ended ↔
      ¬Shop.Infringement r ∧ r.complete=true ∧ r.terms.last≤r.throughDay := by
  rw [banEnds,shops r ok]
  have u := ((Shop.ready_iff r).mp ok).2.1
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h =>
    ⟨h.1,h.2.1,Nat.le_trans u h.2.2,h.2.2⟩⟩

def one (f : Accepted.File) : Positive :=
  ⟨f.order,false,true,[⟨f.goods,Evidence.ofOption (some (!f.faulty))⟩]⟩

theorem simple (f : Accepted.File) (t) :
    Proper .alternative (one f) t ↔ f.order.claim.debtor≠f.order.claim.creditor ∧
      f.goods.act.time.through t=true ∧ Accepted.Proper f := by
  cases a : f.goods.act.time.through t <;> cases b : f.goods.received <;>
    cases c : f.faulty <;>
    simp [Proper,one,entries,delivered,List.filter,Good,Accepted.Proper,
      paper,a,b,c,Evidence.ofOption,←Trace.ordered_iff,Trace.ordered,
      Quality.Exact,←received_iff,volume,←Moment.through_iff,direct_iff,and_assoc]
  intro _
  constructor
  · rintro ⟨_,_,r,k,q,e⟩
    rw [if_pos ⟨a,(direct_iff ..).mpr r⟩] at e
    exact ⟨r,e,k,q⟩
  · rintro ⟨r,e,k,q⟩
    refine ⟨r.2.2.1.2.2.1,e ▸ r.2.2.2,r,k,q,?_⟩
    rw [if_pos ⟨a,(direct_iff ..).mpr r⟩]; exact e

theorem earlier (f : Accepted.File) (t) (u : f.otherGround=false)
    (d : f.order.claim.debtor≠f.order.claim.creditor) :
    effect .alternative t (.doAct (one f))=.ended ↔
    Accepted.State.ended ∈ Accepted.Completion.read .delivery f t := by
  simp only [authority,Executed,simple,Accepted.Completion.direct]
  simp [u,d]

end Dogma.Fulfilment
