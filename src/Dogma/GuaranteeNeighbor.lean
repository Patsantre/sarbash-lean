import Dogma.GuaranteeDiscovery
import Dogma.GuaranteeCostAudit



set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Scrutiny.Neighbor
open Maturity (File docket)
open Guarantee.End.Accord (paid money text admission Original)
open Cost.Audit (complete Checked)
structure Case where
  source : File
  others : Register.Docket
  stamps : List Review.Appearance

def stop (x : Case) (v : EndView) := cutoff v (Docket.suspension (docket x.source))
def record (x : Case) (v : EndView) : End.Accord.Case :=
  let a := x.source
  ⟨a.copy.sent,(Reliance.copy a.copy).text.returnRequired,a.copy.signed,a.face,x.others,
    a.paid.filter (fun e => decide (0<e.what.units)),none,[],stop x v⟩

def free (x : Case) (v : EndView) :=
  let a := record x v
  let n := x.source.request.main.demand
  x.others.all (fun f => f.main.demand != n) &&
    (money a).all (fun e => e.uid != n && x.others.all (fun f => f.main.demand != e.uid))

def independent (x : Case) (v : EndView) :=
  let a := record x v
  let n := x.source.request.main.demand
  (∀ f ∈ x.others,f.main.demand≠n) ∧
    ∀ e ∈ money a,e.uid≠n ∧ ∀ f ∈ x.others,f.main.demand≠e.uid

def accepted (x : Case) (v : EndView) :=
  let z := record x v
  free x v && End.Accord.admitted z && complete .demand z x.stamps

def Fit (x : Case) (v : EndView) :=
  let z := record x v
  independent x v ∧ Original z ∧ Checked .demand z x.stamps

theorem fit_iff (x v) : accepted x v=true ↔ Fit x v := by
  simp [accepted,Fit,independent,free,admission,Cost.Audit.all_iff,List.all_eq_true,and_assoc]

def disputed (x : Case) := {x.source with paid:=[]}
def report (x : Case) (r : Reason) (k b : Moment) (a : Span) (v : EndView) (u : Closure) :=
  if accepted x v then
    some (x.source.face-paid (record x v),found (disputed x) r k b a v u)
  else none

theorem assessment (x r k b a v u n q) :
    report x r k b a v u=some (n,q) ↔
      Fit x v ∧ n+paid (record x v)=x.source.face ∧ found (disputed x) r k b a v u=q := by
  cases h : accepted x v
  · simp [report,←fit_iff,h]
  have ok := (fit_iff ..).mp h
  have w : paid (record x v)≤x.source.face := ok.2.1.2.2.2.2.2.2.1.2.2.2.1
  have eq : x.source.face-paid (record x v)=n ↔ n+paid (record x v)=x.source.face := by omega
  simp [report,h,ok,eq]

theorem belongs {x r k b a v u n q}
    (h : report x r k b a v u=some (n,q)) (e : Item Ledger.Payment)
    (m : e ∈ x.source.paid) (z : 0<e.what.units)
    (y : Ledger.allowed x.source.copy.sent.text (stop x v) e=true) :
    e.what.call≠x.source.request.main.demand ∧
      ∃ f ∈ x.others, f.main.demand=e.what.call ∧
        (∀ g ∈ x.others,g.main.demand=e.what.call → g=f) ∧
        ∃ t, Review.arrived f=some t ∧ (Review.point t).earlier e.time=true ∧
          Cost.Audit.examined (Cost.Audit.folder (record x v) x.stamps f t) f .demand=true := by
  have fit := ((assessment ..).mp h).1
  have p : e ∈ money (record x v) := by
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨m,decide_eq_true z⟩,((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp y).1).2⟩
  obtain ⟨f,hf,d,t⟩ := fit.2.2 e p y
  have unique := fit.2.1.2.2.2.2.2.2.1.2.1
  exact ⟨d ▸ fit.1.1 f hf,f,hf,d,fun g mg l => Register.identity unique mg hf (l.trans d.symm),t⟩

theorem balance {x r k b a v u n}
    (h : report x r k b a v u=some (n,true)) :
    n≤x.source.face ∧ ((reasons x.source).any (fun rs => decide (r∈rs)))=true ∧
    (∃ i ∈ x.source.signs, Docket.Reasonable (docket x.source) i) := by
  obtain ⟨_,w,f⟩ := (assessment ..).mp h
  refine ⟨by omega,?_⟩
  have e := refusedFor (disputed x) r k b a v u f
  exact e

end Dogma.Guarantee.Pause.Scrutiny.Neighbor
