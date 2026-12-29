import Dogma.GuaranteeCostInventory
import Dogma.GuaranteeClosing
import Dogma.GuaranteePauseFile
set_option autoImplicit false
namespace Dogma.Guarantee.Cost.Audit
open Guarantee.End.Accord (Case text money)
open Guarantee.Ledger (Payment allowed)
open Review.Numbered (Record size)

theorem indexed (v x ds p c n) (yes : recover v x ds p c=some n)
    (e : Item Payment) (m : e ∈ money x) (a : allowed (text x) x.cut e=true)
    (f : Call.Request) (mem : f ∈ x.requests) (key : f.main.demand=e.what.call) :
    0<e.what.units ∧ Call.Bundle.Fits x.dispatch.filing.required f.main.annexes ∧
    ∃ u, Review.arrived f=some u ∧ (Review.point u).earlier e.time=true ∧
    ∀ b ∈ f.main.annexes, b.conforms=some true ∧ Record (folder x ds f u) .demand f b.kind := by
  obtain ⟨r,_,_,uniq,u,z,w,g⟩ := documents _ _ _ _ _ _ yes e m a
  have eq := uniq f mem key
  subst r
  obtain ⟨_,h,i⟩ := (examined_iff ..).mp g
  have positive : 0<e.what.units := of_decide_eq_true ((Bool.and_eq_true ..).mp a).2
  exact ⟨positive,((Review.Numbered.inspect_iff ..).mp h).2.1,u,z,w,
    (Review.Numbered.all_iff ..).mp i⟩

theorem copies (v x ds p c n) (yes : recover v x ds p c=some n)
    (e : Item Payment) (m : e ∈ money x) (a : allowed (text x) x.cut e=true)
    (f : Call.Request) (mem : f ∈ x.requests) (key : f.main.demand=e.what.call)
    (b : Call.Annexure) (mb : b ∈ f.main.annexes) (i : Nat)
    (pos : i<(f.main.annexes.filter (fun (w : Call.Annexure) => w.kind==b.kind)).length) :
    ∃ s ∈ ds, s.guarantee=f.main.guarantee ∧ s.filedWith=true ∧
      s.demand=e.what.call ∧ s.exhibit=b.kind ∧ s.slot=i ∧ s.form=true ∧
      s.contents=true ∧ s.particulars=true ∧ s.dated≤f.main.sent.day ∧
      ∀ d, x.dispatch.since=some d → d≤s.dated := by
  obtain ⟨_,_,u,_,_,all⟩ := indexed _ _ _ _ _ _ yes e m a f mem key
  obtain ⟨s,ms,sel,kind,slot,w,z,l,t,k⟩ := Review.Numbered.individual _ _ _ _ (all b mb).2 i pos
  simp [Review.selected,key,and_assoc] at sel
  exact ⟨s,ms,sel.1,sel.2.1,sel.2.2,kind,slot,w,z,l,t,k⟩

theorem inPayment {r x y n hs} (h : End.Accord.Closing.report r x=some (y,n,hs))
    (e : Item Payment) (m : e ∈ money (End.Accord.Closing.used r x))
    (a : allowed (text x.source) x.source.cut e=true) :
    ∃ f ∈ x.source.requests, f.main.demand=e.what.call ∧
      Call.Bundle.Fits x.source.dispatch.filing.required f.main.annexes ∧
      x.source.dispatch.filing.required.length≤f.main.annexes.length := by
  obtain ⟨f,j,k,v,_⟩ := End.Accord.Closing.behind h e m a
  have fit := k.2.2.2.2.2.2
  exact ⟨f,j,v,fit,Call.Bundle.count _ _ fit⟩

theorem inPause {x r n} (h : Pause.Docket.assess x=some (r,n)) :
    Call.Bundle.Fits x.p.required x.f.main.annexes ∧
    x.p.required.length≤x.f.main.annexes.length := by
  obtain ⟨_,_,_,z,g,_⟩ := (Pause.Docket.assessed ..).mp h
  have fit := (((Register.discharge_iff ..).mp g).1.2.2.1 x.f (.head _)).2.2.2.2.2.2
  exact ⟨fit,Call.Bundle.count _ _ fit⟩

end Dogma.Guarantee.Cost.Audit
