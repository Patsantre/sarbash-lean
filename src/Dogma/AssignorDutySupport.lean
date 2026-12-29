import Dogma.AssignorDutyTests





set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Cession.AssignorDuty
open Warranty.Behaviour

def supported (a : Sale) (proof : Option Moment) (t v : Moment) (f : File) :=
  match reviewShown a proof t v f with
  | none => []
  | some y => if y.effective then y.sources else []

def Related (a : Sale) (proof : Option Moment) (t v : Moment) (f : File)
    (x : EvidenceOfAction) :=
  ∃ o, shown a proof t v = some o ∧
    (∃ z, f.filing = some z ∧ Filed o f.issue z t ∧ f.issue.plea.learned.through z.time=true ∧
      Available o f.issue f.mail f.reading z.time) ∧
    sound a.move t v f.records = true ∧
    Available o f.issue f.mail f.reading t ∧
    (∃ r ∈ f.rules, r.objection = f.issue.objection ∧ x ∈ possible a.move r f.records t v) ∧
    f.issue.about = a.move ∧ f.issue.origin = some (act x) ∧
    x.time.through f.issue.plea.arisen = true

theorem link (a proof t v f x) :
    x ∈ supported a proof t v f ↔
    ∃ y, reviewShown a proof t v f=some y ∧ y.effective=true ∧ x∈y.sources := by
  cases e : reviewShown a proof t v f with
  | none => simp [supported,e]
  | some y => cases h : y.effective <;> simp [supported,e,h]

theorem supported_iff (a proof t v f x) :
    x ∈ supported a proof t v f ↔ Related a proof t v f x := by
  rw [link]
  constructor
  · rintro ⟨y,k,g,m⟩
    obtain ⟨h,s,d⟩ := (reviewShown_iff ..).mp k
    obtain ⟨o,b⟩ := (review_iff ..).mp h
    have act : effective y.order f.issue f.mail f.reading f.filing t=true := by
      rw [← g]
      exact (congrArg Report.effective b).symm
    exact ⟨y.order,(shown_iff ..).mpr ⟨o,s,d⟩,(effective_iff ..).mp act,
      (source_iff h x).mp m⟩
  rintro ⟨o,c,g,h⟩
  have m : reviewShown a proof t v f=some (answer a t v f o) := by simp [reviewShown,c]
  have z := ((reviewShown_iff ..).mp m).1
  exact ⟨_,m,(effective_iff ..).mpr g,(source_iff z x).mpr h⟩

theorem reliable {a proof t v f x} (m : x∈supported a proof t v f) :
    (∃ y, reviewShown a proof t v f=some y ∧ y.breach=.yes ∧
      y.effective=true ∧ x∈y.sources) ∧
    Fits a.move t v f.records f.complete (sample a.move t v f.records) ∧
    ∀ ws, Fits a.move t v f.records f.complete ws →
      broken a f.rules t ws=true := by
  obtain ⟨y,c,e,g⟩ := (link ..).mp m
  have h := ((reviewShown_iff ..).mp c).1
  obtain ⟨o,j⟩ := (review_iff ..).mp h
  obtain ⟨s,_,⟨r,b,_,p⟩,_⟩ := (source_iff h x).mp g
  have hit := (hits_iff a f.rules t v f.records x).mpr ⟨⟨y.order,o⟩,r,b,p⟩
  have yes : y.breach=.yes :=
    (congrArg Report.breach j).trans ((positive_iff ..).mpr ⟨s,x,hit⟩)
  refine ⟨⟨y,c,yes,e,g⟩,minimal s f.complete,?_⟩
  intro ws k
  have w := (report_iff h (broken a f.rules t ws)).mpr ⟨ws,k,rfl⟩
  rw [yes] at w
  cases eq : broken a f.rules t ws <;> rw [eq] at w <;> first | rfl | contradiction

namespace Tests
def supportedIds (p : Option Moment) (f : File) (v := 6) :=
  (supported sale p (at5 6) (at5 v) f).map EvidenceOfAction.id

theorem provedCause :
    supportedIds (some (at5 5)) brief = [44] ∧
    supportedIds none brief = [] ∧
    supportedIds (some (at5 0)) brief = [] ∧
    supportedIds (some (at5 7)) brief = [] ∧
    supportedIds (some (at5 5)) brief 5 = [] ∧
    supportedIds (some (at5 5)) {brief with issue:={issue with origin:=none}}=[] ∧
    supportedIds (some (at5 5)) {brief with filing:=none}=[] ∧
    supportedIds (some (at5 5)) {brief with records:=[],complete:=true}=[] ∧
    snap {brief with records:=[],complete:=true}=some (.no,true,true,true,[]) ∧
    snap brief 6 4=some (.conflict,true,true,true,[]) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Cession.AssignorDuty
