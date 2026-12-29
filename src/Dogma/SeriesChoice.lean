import Dogma.LiveDuty
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Common
open Life Life.Ledger Mixed Revision Integrated

theorem full_iff (h : History) :
    h.filedFully=true ↔ h.e.act=.yes ∧
      ∃ r ∈ h.file.documents, r.valid .checkBalance=true ∧ r.filing.amount=h.e.claim.limit := by
  simp [History.filedFully,FilingReview.Report.fullFiling,List.any_eq_true,Bool.and_eq_true]

theorem binding (h : History) (q : Plan) (p : Rights)
    (policy : q.election=.fullDocument) (doc : h.filedFully=true)
    (possible : assess h q p ≠ .incompatible) :
    h.pick q.election=some .repeatRegress ∧ h.cash.fromCreditor=0 ∧ p.regress=true := by
  have paid : h.permitted q.election p=true := by
    unfold assess at possible
    split at possible
    · assumption
    contradiction
  have chosen : h.pick q.election=some .repeatRegress := by
    cases k : h.recorded with
    | none => simp [History.pick,policy,doc,k]
    | some a =>
      cases a <;> simp [History.permitted,History.pick,policy,doc,k] at paid ⊢
  obtain ⟨_,yes,ok⟩ := (validPayment _ _ _ chosen).mp paid
  refine ⟨chosen,?_,yes⟩
  rcases ok with nothing|⟨_,eq,_⟩|⟨_,_,n,_,_,eq⟩
  · simp [nothing]
  · contradiction
  · simp [eq]

theorem localOnly (h : History) (p : Rights) (r : Repeat.Reading) (t : FilingReview.Reading)
    (doc : h.filedFully=true) (later : h.recorded=some .refund) :
    assess h ⟨r,.fullDocument,t⟩ p = .incompatible ∧
    assess h ⟨r,.whenSilent,t⟩ p = assess h ⟨r,.recorded,t⟩ p := by
  simp [assess,History.permitted,History.pick,later,doc]

namespace Series

theorem fileBinds (f : File) (hs : List History) (u : Version) (b : u ∈ versions f hs)
    (x : Entry) (m : x ∈ u.course)
    (plan : f.plan.election=.fullDocument) (doc : x.history.filedFully=true) :
    picked f x=some .repeatRegress ∧ x.history.cash.fromCreditor=0 ∧ x.row.rights.regress=true := by
  obtain ⟨_,h,_⟩ := (versions_iff ..).mp b
  obtain ⟨_,_,_,v,e⟩ := memberValid _ _ h _ m
  exact binding _ _ _ plan doc (by rw [v];exact e)

theorem allBound (f : File) (hs : List History) (u : Version) (b : u ∈ versions f hs)
    (x : Entry) (m : x ∈ u.course)
    (plan : f.plan.election=.fullDocument) (doc : x.history.filedFully=true) (one : f.unit=.together)
    (y : Entry) (mem : y ∈ u.course) (k : Path) (has : picked f y=some k) :
    k=.repeatRegress := by
  have fixed := (fileBinds _ _ _ b _ m plan doc).1
  exact onePath _ _ ((versions_iff ..).mp b).2.1 one y x mem m _ _ has fixed

end Series
end Dogma.Repeat.Common
