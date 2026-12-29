import Dogma.RiskGroupFile


set_option autoImplicit false
namespace Dogma.Indemnify.Dossier.Group.SaleFile
def causeFile (f : File) : Causes.File :=
  ⟨f.facts.terms,f.facts.base,f.facts.incident,f.facts.report,rows f,f.date,none⟩

private theorem unchanged {α : Type} (ys : List α) (p : α → Bool)
    (m : ∀ y ∈ ys, p y=true) : ys.filter p=ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have k := m y (by simp)
    have q := ih (fun z h => m z (List.mem_cons_of_mem _ h))
    simp [List.filter,k,q]

theorem sameTotal (w : Window) (a i xs n)
    (p : ∀ l ∈ xs, matching w.attribution a i l=true ∧
       mature w.cut w.extending l=true ∧ l.known.through w.seen=true)
    (k : amount w a i xs .afterReturns=some n) :
    Measure.quote .requireMethod a none (total .afterReturns xs) true=some n := by
  have r : relevant w a i xs=xs := unchanged xs (fun x =>
    matching w.attribution a i x && mature w.cut w.extending x) (fun x m => by
      simp [(p x m).1,(p x m).2.1])
  have d : documented w xs=xs := unchanged xs _ (fun x m => (p x m).2.2)
  have j : ready w xs=true := List.all_eq_true.mpr fun x m => (p x m).2.2
  have l : method a .afterReturns=.afterReturns := by cases e : a.rate <;> simp [method,e]
  simp only [amount,r,d,j,l,Defects.if_result] at k
  cases e : a.rate <;> simp [Measure.quote,Measure.methodOf,Measure.read,Measure.known,
    settled,e,measure] at k ⊢ <;> exact k.2

theorem sameValue (f d x n rs) (h : run f d x=some (n,rs)) (g k z)
    (l : (g,k,some z) ∈ rs) (u : 0<z.granted) :
    Causes.Allocation (causeFile f).rows g ∧
    Causes.value .requireMethod (causeFile f) g=some z.granted := by
  obtain ⟨_,_,p,b,_⟩ := standing _ _ _ _ _ h _ _ _ l u
  obtain ⟨_,_,_,_,t⟩ := (Group.positive f.terms f.facts.base f.facts.incident
    f.date f.facts.report f.evidence g.covered _ u).mp b
  obtain ⟨_,m,_⟩ := consistent _ _ _ _ _ h
  rw [m] at t
  refine ⟨p,sameTotal _ _ _ _ _ ?_ t⟩
  intro v q
  have mem := (Causes.accounted _ _ p v).mpr (.inl q)
  simp [rows,Causes.losses] at mem
  subst v
  cases r : admissible f <;> simp [run,r] at h
  simp only [admissible,Bool.and_eq_true,and_assoc] at r
  obtain ⟨_,_,_,_,_,_,a,_,_,b,_⟩ := r
  simp only [Sale.eligibleLoss,supported,Bool.and_eq_true,and_assoc] at a
  exact ⟨b,a.2.2.2.2.2.2.1,a.2.2.2.2.1⟩
end Dogma.Indemnify.Dossier.Group.SaleFile
