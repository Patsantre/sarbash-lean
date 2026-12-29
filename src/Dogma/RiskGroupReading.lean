import Dogma.RiskGroupAmount



set_option autoImplicit false
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Reading
open Sale.Document (account)

def common (s : Evidence) (ifHolder : Option Nat) :=
  match s with
  | .conflict => none
  | .yes => ifHolder
  | .no => some 0
  | .unknown => if ifHolder=some 0 then some 0 else none

theorem all (s y n) :
    common s y=some n ↔ (∃ b, s.allows b=true) ∧
      ∀ b, s.allows b=true → (if b then y else some 0)=some n := by
  have e (p : Bool → Prop) : (∃ b, p b) ↔ p false ∨ p true := by
    constructor
    · rintro ⟨b,h⟩;cases b <;> simp [h]
    rintro (h|h)
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  have u (p : Bool → Prop) : (∀ b, p b) ↔ p false ∧ p true := by
    exact ⟨fun h => ⟨h false,h true⟩,fun h b => by cases b;exact h.1;exact h.2⟩
  cases s <;> simp [e,u,common,Evidence.allows]
  by_cases k : 0=n <;> simp_all

def status (f : File) := selected f.terms f.date f.facts.report f.evidence

def ifHeld (f : File) (g : Causes.Groups) (x : Survival.Exception) (k : Survival.Status) :=
  if f.terms.text.ownValid && Survival.effect x k then
    consolidated .both .included f.date f.terms.text f.facts.incident g.covered .afterReturns
  else some 0

def amountAt (f g x k) := common (status f) (ifHeld f g x k)

def read (f : File) (d : Option Survival.Resolution) (x : Survival.Exception) :=
  if admissible f then
    some (paid f,status f,(allowed f d x).map fun r =>
      (r.1,r.2.1,(amountAt f r.1 x r.2.1).map (account (paid f))))
  else none

theorem oneRecord (f d x n s rs) (h : read f d x=some (n,s,rs)) :
    paid f=n ∧ status f=s ∧
    ∀ g k z, (g,k,z) ∈ rs ↔ Causes.Allocation (rows f) g ∧
      k ∈ Survival.states f.facts.terms f.date d ∧
      z=(amountAt f g x k).map (account n) := by
  cases a : admissible f <;> simp [read,a] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨rfl,rfl,?_⟩
  intro g k z
  simp only [allowed,List.mem_map,Joint.collect,Causes.every,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨y,u,t,v,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨u,v,rfl⟩
  rintro ⟨u,v,rfl⟩
  exact ⟨_,⟨g,u,k,v,rfl⟩,rfl,rfl,rfl⟩

theorem exclusion (f g x k) (s : status f≠.conflict)
    (j : f.terms.text.ownValid=false ∨ Survival.effect x k=false) :
    amountAt f g x k=some 0 := by
  have h : ifHeld f g x k=some 0 := by rcases j with p|p <;> simp [ifHeld,p]
  unfold amountAt
  rw [h]
  cases u : status f <;> simp_all [common]

theorem positive (f g x k n) (h : 0<n) :
    amountAt f g x k=some n ↔
    status f=.yes ∧ f.terms.text.ownValid=true ∧ Survival.effect x k=true ∧
    consolidated .both .included f.date f.terms.text f.facts.incident g.covered .afterReturns=some n := by
  have p := Nat.ne_of_gt h
  cases a : status f <;> cases b : f.terms.text.ownValid <;> cases c : Survival.effect x k <;>
    simp [amountAt,common,ifHeld,a,b,c,p,Ne.symm p]

theorem noNewGrant (f g x k n) (a : admissible f=true) (h : 0<n)
    (p : amountAt f g x k=some n) :
    Survival.effect x k=true ∧ claimValue f g=some n := by
  obtain ⟨s,_,e,b⟩ := (positive _ _ _ _ _ h).mp p
  simp only [admissible,Bool.and_eq_true,and_assoc] at a
  obtain ⟨_,_,_,_,_,t,_⟩ := a
  have m : oneLedger g.covered=true := by
    cases l : oneLedger g.covered
    · simp [consolidated,l] at b
    rfl
  unfold status at s
  exact ⟨e,by simp [claimValue,decideOn,s,t,m,b]⟩
end Dogma.Indemnify.Dossier.Group.SaleFile.Reading
