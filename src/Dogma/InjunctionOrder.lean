import Dogma.InjunctionBasis


set_option autoImplicit false
namespace Dogma.Injury.Restraint.Decision

inductive Need where | atFiling | continuing deriving Repr, DecidableEq

def ready (r : Need) (x : Case) (s : Signal) (procedure : Evidence) :=
  combine (wants x s) (combine procedure
    (if r==.atFiling || present x s x.heard then .yes else .no))

structure Order where
  title : Bond
  filed : Moment
  content : Demand
  deriving DecidableEq, Repr

def model (x : Case) : Order := ⟨x.title,x.filed,x.title.answer⟩

def decision (r : Need) (x : Case) (s : Signal) (procedure : Evidence) :=
  if ready r x s procedure == .yes then some (model x) else none

theorem grant (r x s p a) : decision r x s p=some a ↔
    x.title.answer=x.claimed ∧ basis x s=.yes ∧ p=.yes ∧
    (r=.atFiling ∨ present x s x.heard=true) ∧ model x=a := by
  have q : ready r x s p=.yes ↔ wants x s=.yes ∧ p=.yes ∧
      (r=.atFiling ∨ present x s x.heard=true) := by
    cases r <;> cases h : present x s x.heard <;> simp [ready,h,both]
  simp [decision,q,request,and_assoc]

theorem disagreement (x s p a) :
    decision .atFiling x s p=some a ∧ decision .continuing x s p=none ↔
    wants x s=.yes ∧ p=.yes ∧ present x s x.heard=false ∧ model x=a := by
  cases h : present x s x.heard <;> cases w : wants x s <;> cases z : p <;>
    simp [decision,ready,h,w,combine,z]

def matchesOrder (x : Case) (e : Item Order) :=
  e.deal==x.title.deal && e.time==x.heard && e.what==model x

def recorded (x : Case) (es : List (Item Order)) :=
  if Trace.ordered es then some (es.filter (matchesOrder x)) else none

theorem record (x es e) : (∃ rs, recorded x es=some rs ∧ e ∈ rs) ↔
    Trace.Admissible es ∧ e ∈ es ∧ e.deal=x.title.deal ∧
    e.time=x.heard ∧ e.what=model x := by
  cases h : Trace.ordered es <;>
    simp [recorded,← Trace.ordered_iff,h,List.mem_filter,matchesOrder,and_assoc]

theorem one (x es rs) (h : recorded x es=some rs) :
    ∀ a ∈ rs, ∀ b ∈ rs, a=b := by
  intro a ha b hb
  obtain ⟨ok,u,_,f,_⟩ := (record x es a).mp ⟨rs,h,ha⟩
  obtain ⟨_,v,_,g,_⟩ := (record x es b).mp ⟨rs,h,hb⟩
  have aux (ys : List (Item Order)) (d : Trace.Admissible ys) (i : a ∈ ys) (j : b ∈ ys) : a=b := by
    induction d with
    | nil => contradiction
    | cons z zs _ sep ih =>
      rcases List.mem_cons.mp i with k|k <;> rcases List.mem_cons.mp j with l|l
      · exact k.trans l.symm
      · have t := (sep _ l).2
        rw [← k,f,g] at t
        omega
      · have t := (sep _ k).2
        rw [← l,f,g] at t
        omega
      · exact ih k l
  exact aux es ok u v

theorem separated (r x s p) :
    (∃ es, recorded x es=some []) ∧
    (∃ es a, recorded x es=some [a]) ∧
    (∀ a, decision r x s p=some a → a.content=x.claimed) := by
  refine ⟨⟨[],rfl⟩,?_,?_⟩
  · let t : Item Order := ⟨1,x.title.deal,x.heard,model x⟩
    exact ⟨[t],t,by simp [recorded,Trace.ordered,t,matchesOrder]⟩
  · intro a ha
    obtain ⟨e,_,_,_,rfl⟩ := (grant ..).mp ha
    exact e
end Dogma.Injury.Restraint.Decision
