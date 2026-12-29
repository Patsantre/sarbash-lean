import Dogma.CeilingIntent
set_option autoImplicit false
namespace Dogma.Redress.Cap.Intent

theorem earlier (x r v risk b n)
    (h : result x r b true n ∈ views x r v risk)
    (prior : x.terms.signed.earlier x.entry.incident.event=true) :
    n=statutory x.entry x.statute := by
  obtain ⟨ok,_,_,a⟩ := (views_iff ..).mp h
  have q := (amount _ _ _ _ _ a).2.2.2
  have same : parties x.entry.incident.debt x.terms=true := by
    simp only [agrees,Bool.and_eq_true] at ok
    exact ok.1.1
  rw [← q]
  cases u : x.terms.intent <;>
    simp [due,barred,void401,adjusted,parties,prior,u] <;> simp [parties] at same <;> simp_all

theorem split (x r v risk b i n)
    (h : result x r b i n ∈ views x r v risk)
    (signed : void401 x.entry x.terms=true) (smaller : n<statutory x.entry x.statute) :
    v=.part ∧ i=false ∧ n=x.terms.cap := by
  obtain ⟨_,_,_,a⟩ := (views_iff ..).mp h
  have q := (amount _ _ _ _ _ a).2.2.2
  obtain ⟨_,_,u,k,w⟩ := (reduced _ _ _ _ _ _ smaller).mp q
  refine ⟨?_,?_,w.symm⟩
  · cases v <;> simp [adjusted,signed] at k ⊢
  · cases i with
    | false => rfl
    | true =>
      have before : x.terms.signed.earlier x.entry.incident.event=true :=
        ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp signed).1).2
      have p := earlier _ _ _ _ _ _ h before
      omega

theorem ordinary (x r v risk b i n)
    (h : result x r b i n ∈ views x r v risk)
    (block : void400 r x.entry x.statute x.terms=true) :
    n=statutory x.entry x.statute := by
  obtain ⟨_,_,_,a⟩ := (views_iff ..).mp h
  have q := (amount _ _ _ _ _ a).2.2.2
  have bar : void400 r x.entry x.statute (adjusted x v i)=true := block
  rw [← q]
  simp [due,barred,bar]

theorem later (x r v risk b i n)
    (h : result x r b i n ∈ views x r v risk)
    (afterEvent : x.entry.incident.event.earlier x.terms.signed=true)
    (free : x.terms.otherBar=false) (scope : i=true → x.terms.intent=true) :
    n=min (statutory x.entry x.statute) x.terms.cap := by
  obtain ⟨ok,_,_,a⟩ := (views_iff ..).mp h
  obtain ⟨time,kind,_⟩ := eventRequired a
  have q := (amount _ _ _ _ _ a).2.2.2
  have past : x.entry.incident.event.through x.terms.signed=true := by
    rw [Moment.through_iff]
    rw [Moment.before_iff] at afterEvent
    omega
  have no : x.terms.signed.earlier x.entry.incident.event=false := by
    rw [← Bool.not_eq_true,Moment.before_iff]
    rw [Moment.before_iff] at afterEvent
    omega
  simp only [agrees,Bool.and_eq_true] at ok
  have valid : effective x.entry (adjusted x v i) x.cut=true := by
    have same : parties x.entry.incident.debt (adjusted x v i)=true := ok.1.1
    simp [effective,addresses,time,same,kind,show (adjusted x v i).signed.through x.cut=true from ok.1.2]
  have allow : (adjusted x v i).otherBar=false := by
    cases i <;> simp [adjusted,void401,no,free] at scope ⊢
    exact scope
  rw [← q]
  exact after _ _ _ _ _ past valid allow

end Dogma.Redress.Cap.Intent
