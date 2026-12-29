import Dogma.FineJudgment
set_option autoImplicit false
namespace Dogma.Forfeit.Court.Bench
open Law.File
open Law.File.Fine

theorem identified (c q) : sameDemand c q=true ↔
    c.principal=c.page.calendar.debt ∧ c.missed=c.page.calendar.due ∧
    c.penalty≠c.principal.key ∧ c.original=(subject c q).amount ∧ c.origin=(subject c q).source := by
  simp [sameDemand,and_assoc]

theorem accrued (v k c e n) (h : common v k c e n=true) :
    unanimous c.page=some (.owed c.original) ∧ n≤c.original := by
  obtain ⟨ne,all⟩ := (every ..).mp h
  have each (r) (m : r ∈ fileRows c.page) :
      item c.page r=some (.owed c.original) ∧ n≤c.original := by
    obtain ⟨_,q,g,j,i,p,_,o⟩ := all r m
    obtain ⟨_,_,_,d,_⟩ := (identified ..).mp i
    obtain ⟨_,_,b,_,t,f⟩ := (offered ..).mp g
    rw [d]
    refine ⟨(positive ..).mpr ⟨q,?_,g,p,rfl⟩,?_⟩
    · exact (printed ..).mpr ⟨b,j,j ▸ t,f⟩
    · rcases (orders_iff ..).mp o with w|⟨_,w,_⟩ <;> omega
  refine ⟨(allRows ..).mpr ⟨ne,fun a m => (each a m).1⟩,?_⟩
  cases eq : fileRows c.page with
  | nil => exact False.elim (ne eq)
  | cons a t => exact (each a (by simp [eq])).2

theorem lower (v k c e n) (h : common v k c e n=true) (lt : n<c.original) :
    ∃ q ∈ options c.page, sameDemand c q=true ∧ Can v (subject c q) (record c e) ∧
    c.page.asOf=e.heard ∧ c.page.calendar.due.earlier c.filed=true ∧
    c.filed.through e.heard=true := by
  obtain ⟨ne,all⟩ := (every ..).mp h
  cases eq : fileRows c.page with
  | nil => exact False.elim (ne eq)
  | cons a t =>
    obtain ⟨d,q,g,_,i,_,_,o⟩ := all a (by simp [eq])
    have price := ((identified ..).mp i).2.2.2.1
    rw [price] at lt
    rcases (orders_iff ..).mp o with w|⟨ok,_⟩
    · omega
    simp [timed,and_assoc] at d
    exact ⟨q,g,i,ok,d⟩

theorem petition (k c e n) (h : common text k c e n=true) (lt : n<c.original)
    (biz : c.page.incident.file.facts.businessPerson=true) :
    ∃ m ∈ e.requests, m.sender=c.page.calendar.debt.debtor ∧ m.docket=c.docket ∧
      m.penalty=c.penalty ∧ m.seeksReduction=true ∧ m.filed.inside c.filed e.heard=true := by
  obtain ⟨q,_,_,⟨_,_,w⟩,_⟩ := lower _ _ _ _ _ h lt
  obtain ⟨m,l,d,a,p,u,f⟩ := (w biz).1
  obtain ⟨g,b⟩ := List.mem_filter.mp l
  exact ⟨m,g,f.resolve_right (by decide),d,a,p,(Bool.and_eq_true ..).mpr ⟨b,u⟩⟩

theorem residual (v k c e n damage) (h : common v k c e n=true) (lt : n<c.original) :
    unanimous c.page=some (.owed c.original) ∧
    (damage-c.original<damage-n ↔ n<damage) ∧
    (damage-n=damage-c.original ↔ damage≤n) :=
  ⟨(accrued _ _ _ _ _ h).1,(Total.change _ _ _ lt).1,(Total.change _ _ _ lt).2.1⟩
end Dogma.Forfeit.Court.Bench
