import Dogma.SecondaryReviewTimeline
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


variable {i : Integrated.Request} {r : Integrated.Report}

private theorem step {x : PlanCheck.Issue} (z : Revision.Answer) (xs : List Ledger.Line) :
    x ∈ xs.filterMap (PlanCheck.inspect z) ↔
      ∃ a ∈ xs, PlanCheck.inspect z a=some x := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons y ys ih =>
    have splitList : (∃ a ∈ y::ys, PlanCheck.inspect z a=some x) ↔
        PlanCheck.inspect z y=some x ∨ (∃ a ∈ ys, PlanCheck.inspect z a=some x) := by
      simp only [List.mem_cons]
      constructor
      · rintro ⟨a,h,p⟩
        rcases h with rfl|e
        · exact .inl p
        · exact .inr ⟨a,e,p⟩
      · rintro (p|⟨a,e,p⟩)
        · exact ⟨y,.inl rfl,p⟩
        · exact ⟨a,.inr e,p⟩
    rw [splitList,←ih]
    cases t : PlanCheck.inspect z y <;> simp [List.filterMap,t,eq_comm]




theorem eachIssue (h : Primary i r) (x : PlanCheck.Issue) :
    x ∈ r.planIssues ↔ PlanCheck.Unconfirmed r.answer x := by
  rw [h.problems,PlanCheck.diagnose,step]
  constructor
  · rintro ⟨a,m,s⟩
    unfold PlanCheck.inspect at s
    split at s
    · next j path who why flow =>
      split at s
      · next credit =>
        split at s
        · contradiction
        next source lookup =>
          dsimp only at s
          split at s
          · contradiction
          next unsupported =>
            cases Option.some.inj s
            obtain ⟨_,y,n,_,_,_,_,pay,_⟩ := (established h).actual a m j path who why flow
            have amount : a.amount=n := by simp [Ledger.Line.amount,pay.event]
            exact ⟨a,m,who,y,why,flow,rfl,by simpa only [amount] using pay.event,
              amount.symm ▸ pay.size,credit,source,lookup,rfl,unsupported⟩
      · contradiction
    · contradiction
  · rintro ⟨a,m,d,y,why,flow,id,paid,_,cr,src,hit,status,bad⟩
    exact ⟨a,m,by simp [PlanCheck.inspect,flow,cr,hit,status,bad,id,Ledger.Line.amount,paid]⟩

theorem clean (h : Primary i r) :
    Coherent i r ↔ ∀ x, ¬ PlanCheck.Unconfirmed r.answer x := by
  rw [← plan h,List.eq_nil_iff_forall_not_mem]
  simp only [eachIssue h]

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
