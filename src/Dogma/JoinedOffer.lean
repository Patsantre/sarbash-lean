import Dogma.JoinedDebit
set_option autoImplicit false

namespace Dogma.Joined.Events
open Offset
theorem opportunity (f : Events) (h : f.Admissible) (p : Plan)
    (a : f.Qualified p f.letter f.testAt) :
    f.Qualified p (f.proposed p) f.testAt := by
  obtain ⟨oa,ob,_,_,_,_,_,_,_,_⟩ := f.identity p _ _ a
  obtain ⟨_,r,t,_,_,_,_,_,co,currency,x,y,_,_,u,v,clear⟩ := a
  have d : f.letter.what.received=some x := y
  cases Option.some.inj (r.symm.trans d)
  have prev : f.sale.date.through f.testAt=true := by
    have g := f.testDate h
    have m := h.1.2.2.2.2.2.2.1
    simp only [Moment.through_iff,Moment.before_iff] at m g ⊢
    omega
  have same : f.testAt.through f.testAt=true := by simp [Moment.through]
  have w := f.parties h
  refine ⟨⟨oa,ob,rfl,rfl,rfl,rfl,rfl,rfl,rfl,prev⟩,rfl,t,rfl,rfl,fun _ => rfl,
    ⟨rfl,oa.symm,rfl,rfl,rfl,w.1,w.1,Ne.symm w.2.2.2.2.2.2.1,rfl,rfl,(f.face h).2.2.1⟩,
    ?_,co,currency,f.testAt,rfl,same,same,u,v,?_⟩
  · exact ⟨ob,.inl oa⟩
  · exact clear

theorem anyOpportunity (f : Events) (h : f.Admissible) (p : Plan)
    (a : f.Permitted p f.letter f.testAt) :
    f.Permitted p (f.proposed p) f.testAt := by
  rcases a with a|a
  · exact Or.inl (f.opportunity h p a)
  obtain ⟨u,v,c,b,_,_,_,_,_,_,_,_,_,born,term⟩ := a
  have prev : f.sale.date.through f.testAt=true := by
    have g := f.testDate h
    have m := h.1.2.2.2.2.2.2.1
    simp only [Moment.through_iff,Moment.before_iff] at m g ⊢
    omega
  have same : f.testAt.through f.testAt=true := by simp [Moment.through]
  exact Or.inr ⟨u,v,c,b,rfl,rfl,rfl,rfl,rfl,(f.face h).2.2.1,prev,rfl,same,born,term⟩

theorem ceiling (f : Events) (h : f.Admissible) (p : Plan) :
    f.actual p≤f.possible p ∧ f.possible p≤f.afterCash ∧ f.possible p≤f.other.amount := by
  have l := f.debitLimit p (f.proposed p)
  refine ⟨?_,l.1,l.2.1⟩
  by_cases pos : 0<f.actual p
  · have g := f.anyOpportunity h p ((f.posted h p).mp pos).1
    have a := (canPost_iff f h p (f.proposed p) f.testAt (f.testDate h)).mpr g
    have cap : (f.proposed p).what.amount=f.other.amount := rfl
    have i : f.actual p≤f.afterCash := (f.debitLimit p f.letter).1
    have j : f.actual p≤f.other.amount := (f.debitLimit p f.letter).2.1
    simp only [possible,amount,debit,a,ite_true,cap,Nat.le_min]
    exact ⟨⟨i,j⟩,j⟩
  · omega

theorem counterfactual (f : Events) (h : f.Admissible) (p : Plan)
    (noneYet : f.letter.what.received=none) :
    f.actual p=0 ∧ f.afterCash-f.actual p=f.principal.amount-f.paid ∧
    f.other.amount-f.actual p=f.other.amount := by
  have a : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
  rw [f.noReceipt h p noneYet]
  omega

end Dogma.Joined.Events
