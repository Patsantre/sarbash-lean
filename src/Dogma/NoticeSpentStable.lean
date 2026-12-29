import Dogma.NoticeSpentCover
set_option autoImplicit false
namespace Dogma.SuretyNoticePart.Funded
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety
open Obligations.DebtAssumption



theorem dispatch (h p m w v q t) (g : Good h q)
    (ord : (Exact.sent h.course).through t = true) :
    decideCase h p m ⟨.dispatch,w⟩ v = decideCase (h.serve t) p m ⟨.dispatch,w⟩ v := by
  have g' : Good (h.serve t) q := by
    obtain ⟨a,b,c,⟨i,j,_,k⟩,d⟩ := g
    exact ⟨a,b,c,⟨i,j,ord,k⟩,d⟩
  have s := SendThenReply.dispatch_stable m w h.course h.cut h.post
    h.papers.early h.papers.later t g.2.2.2.1 g'.2.2.2.1
  have ep : evaluatePhase m ⟨.dispatch,w⟩ h = evaluatePhase m ⟨.dispatch,w⟩ (h.serve t) := by
    simp only [evaluatePhase,History.serve,History.course,History.cut,History.post] at s ⊢
    rw [s]
    rfl
  let c := context h p m ⟨.dispatch,w⟩ v
  let c' := context (h.serve t) p m ⟨.dispatch,w⟩ v
  have ie : Funding.inScope c = Funding.inScope c' := by funext; rfl
  have ae : early c = early c' := by funext; rfl
  have te : trace c=trace c' := by
    unfold trace
    cases e : Backup.current c.file with
    | ok z =>
      rcases z with ⟨s,d⟩
      have e' : Backup.current c'.file=.ok (s,d) := e
      simp [e,e',ie,ae]
      <;> rfl
    | error x =>
      have e' : Backup.current c'.file=.error x := e
      simp [e,e']
  have ff : finish c = finish c' := by funext rs o; rfl
  have idn : Funding.identified c=Funding.identified c' := by rfl
  simp only [decideCase,(entry_iff ..).mpr g,(entry_iff ..).mpr g',ep,
    ← show c=context h p m ⟨.dispatch,w⟩ v from rfl,idn,te,ff]
  <;> rfl

theorem noTravel (h : History) (p m r v t) (order : (Exact.sent h.course).through t = false) :
    decideCase (h.serve t) p m r v = none := by
  cases a : decideCase (h.serve t) p m r v with
  | none => rfl
  | some z =>
    rcases z with ⟨⟨q,y⟩,b⟩
    obtain ⟨_,⟨g,_⟩,_⟩ := (assess_iff ..).mp a
    have e : (Exact.sent h.course).through t = true := g.2.2.2.1.2.2.1
    simp [order] at e

theorem needsTime (h p m r v q) :
    (∃ a,decideCase h p m r v = some (⟨q,.needTerm⟩,a)) ↔
    (∃ rs,Basis h (context h p m r v) q rs) ∧ h.term=.unknown ∧ ¬ Prior m h := by
  simp only [assess_iff]
  cases e : h.term <;> simp [Reason,e]
  constructor
  · rintro ⟨_,rs,d,w,_⟩
    exact ⟨⟨rs,d⟩,w⟩
  · rintro ⟨⟨rs,d⟩,w⟩
    exact ⟨_,rs,d,w,rfl⟩
end Dogma.SuretyNoticePart.Funded
