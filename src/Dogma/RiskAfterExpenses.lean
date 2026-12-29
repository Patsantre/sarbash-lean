import Dogma.RiskAfterPurchase




set_option autoImplicit false
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation
open Sale.Document (account)
open Reading (status common)

def next (f : File) (l : Loss) : File :=
  {f with facts:={f.facts with loss:=l},recovery:=⟨.yes,[]⟩}

def buyer (f : File) :=
  match f.terms.text.subject with
  | .own _ => true
  | _ => false

def ready (f : File) (xs : List Loss) :=
  admissible f && buyer f && f.fromBreach==Evidence.no &&
  xs.all (fun l => admissible (next f l)) && oneLedger (f.facts.loss::xs)

def owing (f : File) (xs : List Loss) (x : Survival.Exception) (k : Survival.Status) :=
  if f.terms.text.ownValid && Survival.effect x k then
    consolidated .both .included f.date f.terms.text f.facts.incident (f.facts.loss::xs) .afterReturns
  else some 0

def bill (f : File) (xs : List Loss) (d : Option Survival.Resolution) (x : Survival.Exception) :=
  if ready f xs then
    some (paid f,status f,(Survival.states f.facts.terms f.date d).map fun k =>
      (k,(common (status f) (owing f xs x k)).map (account (paid f))))
  else none

theorem inspected (f xs) :
    ready f xs=true ↔ admissible f=true ∧ buyer f=true ∧ f.fromBreach=.no ∧
      (∀ l ∈ xs, admissible (next f l)=true) ∧
      Many.Distinct ((f.facts.loss::xs).map Loss.id) ∧
      Many.Distinct ((f.facts.loss::xs).map Loss.unit) := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,oneLedger,
    Many.distinct_iff,and_assoc]

theorem allRows (f xs d x n s rs) :
    bill f xs d x=some (n,s,rs) ↔ ready f xs=true ∧ paid f=n ∧ status f=s ∧
      rs=(Survival.states f.facts.terms f.date d).map fun k =>
        (k,(common s (owing f xs x k)).map (account n)) := by
  cases h : ready f xs
  · simp [bill,h]
  simp only [bill,h,if_true,Option.some.injEq,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

theorem byClaim (f xs d x n s rs k t)
    (h : bill f xs d x=some (n,s,rs)) :
    (k,some (account n t)) ∈ rs ↔ k ∈ Survival.states f.facts.terms f.date d ∧
     (∃ b, s.allows b=true) ∧
     ∀ b, s.allows b=true → (if b then owing f xs x k else some 0)=some t := by
  obtain ⟨_,_,_,rfl⟩ := (allRows _ _ _ _ _ _ _).mp h
  rw [← Reading.all]
  simp only [List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hv,rfl,hv'⟩
    refine ⟨hv,?_⟩
    cases p : common s (owing f xs x v) <;> simp [p,account] at hv' ⊢
    exact hv'.1
  · rintro ⟨hv,w⟩
    exact ⟨k,hv,rfl,by rw [w];rfl⟩

theorem due (f xs x k t) (p : 0<t) :
    common (status f) (owing f xs x k)=some t ↔
      status f=.yes ∧ f.terms.text.ownValid=true ∧ Survival.effect x k=true ∧
      oneLedger (f.facts.loss::xs)=true ∧
      occurs .both .included f.terms.text f.facts.incident f.date.cut=true ∧
      amount f.date f.terms.text f.facts.incident (f.facts.loss::xs) .afterReturns=some t := by
  cases status f <;> cases u : f.terms.text.ownValid <;> cases a : Survival.effect x k <;>
    simp [common,owing,u,a,consolidated,Indemnify.positive _ _ _ _ _ _ _ _ p,
      Nat.ne_of_gt p,Ne.symm (Nat.ne_of_gt p),Defects.if_result] <;>
    split <;> simp_all

end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation
