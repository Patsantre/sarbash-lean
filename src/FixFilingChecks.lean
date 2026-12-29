import FixFiling

set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed

variable {i : Input} {z : Answer} {a : Audit} {fs : List Filing} {r : Row}
  {j : EventId} {l : Line} {c : Claim} {e : Event} {m : Mode} {f : Filing}

theorem run_iff :
    run i fs = .ok a ↔ evaluate i = .ok a.answer ∧ a = audit i a.answer fs := by
  cases h : evaluate i with
  | error err => simp [run,h,Except.map]
  | ok out =>
    simp only [run,h,Except.map,Except.ok.injEq]
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,same⟩
      exact same.symm

theorem attached (ok : evaluate i = .ok z) (fs : List Filing) :
    run i fs = .ok (onAccepted i z ok fs) := by
  rw [run,ok]; rfl



theorem visible_rows (ok : run i fs = .ok a) :
    a.rows.map Row.filing = visibleFilings i.story.raw.asOf fs := by
  rw [(run_iff.mp ok).2]
  simp only [audit,List.map_map]
  exact List.map_id _

theorem mem_rows (ok : run i fs = .ok a) :
    r ∈ a.rows ↔ r.filing ∈ fs ∧ r.filing.day ≤ i.story.raw.asOf ∧
      r.origin = basis a.answer.principal r.filing.source ∧
      r.previous = prior i r.filing.source r.filing.day r.filing.order ∧
      r.collision = conflict a.answer.events (visibleFilings i.story.raw.asOf fs) r.filing := by
  have rows := congrArg Audit.rows (run_iff.mp ok).2
  rw [rows]
  simp only [audit,List.mem_map,visibleFilings,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨g,⟨member,day⟩,rfl⟩
    exact ⟨member,day,rfl,rfl,rfl⟩
  · rintro ⟨member,day,b,p,h⟩
    exact ⟨r.filing,⟨member,day⟩,by rw [row,← b,← h]; unfold prior at p; rw [← p]⟩

theorem mem_documents :
    r ∈ (a.report j).documents ↔ r ∈ a.rows ∧ r.filing.source = j := by
  simp [Audit.report,List.mem_filter]

theorem visible_document (ok : run i fs = .ok a) :
    (∃ r ∈ (a.report j).documents, r.filing = f) ↔
      f ∈ fs ∧ f.day ≤ i.story.raw.asOf ∧ f.source = j := by
  constructor
  · rintro ⟨s,mem,rfl⟩
    obtain ⟨h,id⟩ := mem_documents.mp mem
    obtain ⟨orig,day,_⟩ := (mem_rows ok).mp h
    exact ⟨orig,day,id⟩
  · rintro ⟨orig,day,id⟩
    have here : f ∈ a.rows.map Row.filing := by
      rw [visible_rows ok]
      exact List.mem_filter.mpr ⟨orig,decide_eq_true day⟩
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp here
    exact ⟨s,mem_documents.mpr ⟨h,id⟩,rfl⟩

theorem basis_iff {u : Model.Answer} :
    basis u j = .eligible e c ↔ ∃ l, u.book.lookup j = some l ∧
      l.event = e ∧ candidate u j .repeatRegress = .ok c := by
  cases hit : u.book.lookup j <;> cases can : candidate u j .repeatRegress <;>
    simp [basis,hit,can]



theorem form_iff : form f (.eligible e c) = none ↔ f.valid e c = true := by
  have decideTime : (e.day < f.day || (e.day == f.day && e.order < f.order)) =
      earlier f.day f.order e := rfl
  simp only [form,Filing.valid,decideTime,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,Bool.not_eq_true,and_assoc]
  clear decideTime
  cases earlier f.day f.order e <;> (repeat' split) <;> simp_all [Nat.pos_iff_ne_zero]

theorem journal_iff :
    r.valid .journal = true ↔
      ∃ e c, r.origin = .eligible e c ∧ r.filing.valid e c = true ∧ r.collision = none := by
  simp only [Row.valid,Option.isNone_iff_eq_none,Row.problem]
  cases r.origin with
  | missing => simp [form]
  | ineligible => simp [form]
  | eligible e c =>
    simp only [Basis.eligible.injEq,and_assoc,exists_eq_left',exists_and_left]
    cases hf : form r.filing (.eligible e c) <;>
      cases r.collision <;> simp [← form_iff,hf]

theorem strict_iff :
    r.valid .checkBalance = true ↔
      ∃ e c, r.origin = .eligible e c ∧ r.filing.valid e c = true ∧ r.collision = none ∧
        r.spent + r.filing.amount ≤ c.limit := by
  have base : r.valid .checkBalance = true ↔
      r.valid .journal = true ∧ ∀ left, r.available = some left → r.filing.amount ≤ left := by
    unfold Row.valid Row.problem
    cases form r.filing r.origin <;> cases r.collision <;> cases r.available <;> simp
    split <;> simp_all
  rw [base,journal_iff]
  constructor
  · rintro ⟨⟨e,c,b,v,col⟩,le⟩
    have bound := le _ (show r.available = some (c.limit - r.spent) by rw [Row.available,b])
    have pos : 0 < r.filing.amount := by simp [Filing.valid] at v;exact v.1.2
    refine ⟨e,c,b,v,col,?_⟩
    simp only [Money] at *
    omega
  · rintro ⟨e,c,b,v,col,le⟩
    refine ⟨⟨e,c,b,v,col⟩,?_⟩
    simp only [Row.available,b,Option.some.injEq]
    rintro _ rfl
    simp only [Money] at *
    omega

theorem check_iff :
    a.check .checkBalance = .ok () ↔ ∀ r ∈ a.rows, r.valid .checkBalance = true := by
  have pass : a.check .checkBalance = .ok () ↔ a.errors .checkBalance = [] := by
    cases err : a.errors .checkBalance <;> simp [Audit.check,err]
  rw [pass]
  simp [Audit.errors,List.filter_eq_nil]

theorem mem_errors :
    r ∈ a.errors m ↔ r ∈ a.rows ∧ ∃ p, r.problem m = some p := by
  cases h : r.problem m <;> simp [Audit.errors,List.mem_filter,Row.valid,h]

theorem refuse_empty (valid : r.valid .journal = true) (closed : r.available = some 0) :
    r.problem .checkBalance = some (.aboveBalance 0) := by
  obtain ⟨e,c,b,v,h⟩ := journal_iff.mp valid
  have pos : 0 < r.filing.amount := by simp [Filing.valid] at v; exact v.1.2
  simp [Row.problem,b,form_iff.mpr v,h,closed,pos]

end Revision.FilingReview
