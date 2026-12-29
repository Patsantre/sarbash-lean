import Dogma.LateNeed
set_option autoImplicit false
namespace Dogma.Redress.Delay.Need
open Injury.Replace (NewDeal Contract Report Timing)

def named : Why → Option NewDeal
  | .date _ _ => none
  | .agreement d | .receipt d _ _ => some d



def applies (x : History) (c : Contract) (d : NewDeal) (t : Moment) :=
  x.plan.debt==c.duty && x.money==c.currency && named x.why==some d &&
  refuses x t && x.letter.any (fun r => c.stopped==r.received) &&
  c.incident.any (fun u => covers x.plan ⟨0,c.duty.units⟩ u && u.through d.agreed)

def request (m : Timing) : Injury.Replace.Request := ⟨.quotation,m,.full,.deals,.group⟩
def amounts (x : History) (c : Contract) (d : NewDeal) (t : Moment) (m : Timing) :=
  if applies x c d t then Injury.Replace.run (request m) c t t (.agreed d) [] none else []

def Both (x : History) (c : Contract) (d : NewDeal) (t : Moment) :=
  x.plan.debt=c.duty ∧ x.money=c.currency ∧ named x.why=some d ∧
  refuses x t=true ∧ (∃ r, x.letter=some r ∧ c.stopped=r.received) ∧
  ∃ u, c.incident=some u ∧ covers x.plan ⟨0,c.duty.units⟩ u=true ∧ u.through d.agreed=true

theorem applies_iff (x c d t) : applies x c d t=true ↔ Both x c d t := by
  cases u : x.letter <;> cases w : c.incident <;> simp [applies,Both,u,w,Option.any,and_assoc]

theorem justified (x c d t m z) :
    z ∈ amounts x c d t m ↔ Both x c d t ∧
    Injury.Replace.justified (request m) c t t (.agreed d) [] none z := by
  cases a : applies x c d t <;> simp [amounts,a,←applies_iff,Injury.Replace.run_iff]

theorem separately (x c d t m z) (h : z ∈ amounts x c d t m) :
    option x t=true ∧ refuses x t=true ∧ c.early=true ∧ c.caused=.yes ∧
    Injury.Replace.whenMade m c d=true ∧ z.indexed=0 := by
  obtain ⟨⟨q,_,e,f,_⟩,k⟩ := (justified ..).mp h
  have cost := (Injury.Replace.run_iff ..).mpr k
  obtain ⟨j,y,_⟩ := Injury.Replace.causal (request m) _ _ _ _ _ _ _ rfl cost
  obtain ⟨_,_,_,_,g,_⟩ := k
  obtain ⟨_,_,a⟩ := (show Injury.Replace.test c=true ∧ (request m).plan≠.spotOnly ∧
      Injury.Replace.alternative m c d t t=true from by
    rcases (Injury.Replace.covers ..).mp g with p|⟨d',l,p,b,w,_⟩
    · cases p.1
    · cases l; exact ⟨p,b,w⟩)
  have time := ((Injury.Replace.concrete ..).mp a).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have u := (action ..).mp f
  have proof := (acquired ..).mp u.1
  have purchaseD : purchase x d=true := by
    have k := proof.1
    cases w : x.why <;> simp [named,w] at e
    · subst d; simpa [evidence,w] using k
    · subst d; simp only [evidence,w,Bool.and_eq_true] at k
      exact k.1.1.1.1
  have qty : d.qty=c.duty.units := by
    simp only [purchase,Bool.and_eq_true,beq_iff_eq] at purchaseD
    rw [← q]
    exact purchaseD.1.1.1.1.1.1.1.1.2
  exact ⟨u.1,f,j,y,time,Injury.Replace.unit _ _ _ _ _ _ _ qty _ cost⟩

theorem prior (x c d t z) (h : d.agreed.earlier c.stopped=true) :
    z ∉ amounts x c d t .subsequent := by
  intro w
  have u : c.stopped.through d.agreed=true := (separately _ _ _ _ _ _ w).2.2.2.2.1
  rw [Moment.through_iff] at u
  rw [Moment.before_iff] at h
  omega
end Dogma.Redress.Delay.Need
