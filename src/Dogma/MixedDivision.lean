import Dogma.MixedPowers




set_option autoImplicit false
namespace Dogma.Redress.Shared.Division

structure Limits where
  degree : Option Scale
  avoidable : Option Nat
  deriving Repr, DecidableEq
def openLimits : Limits := ⟨none,none⟩

structure Cut where
  joint : Nat
  later : Nat
  overlap : Nat
  prior : Nat
  repeated : Nat
  deriving Repr, DecidableEq
def covered (c : Cut) := c.joint+c.later-c.overlap
def removed (c : Cut) := c.prior+covered c-c.repeated
def remainder (b : Nat) (c : Cut) := b-removed c

def matchesShare (l : Limits) (b n : Nat) :=
  l.degree.all fun s => n==0 || s.exact b==some n
def Fraction (l : Limits) (b n : Nat) :=
  ∀ s,l.degree=some s → 0<n → 0<s.denominator ∧ n*s.denominator=b*s.numerator
theorem fraction (l b n) : matchesShare l b n=true ↔ Fraction l b n := by
  cases a : l.degree <;> cases n <;> simp [matchesShare,Fraction,a,Option.all,Scale.exact_iff]

def applicable (q : Powers) (l : Limits) (b : Nat) (c : Cut) :=
  decide (c.joint<b) && (q.jointAct != Motion.must || decide (0<c.joint)) &&
  (q.jointAct != Motion.neither || c.joint==0) && matchesShare l b c.joint &&
  (c.later==0 || q.growth || q.mitigation) && l.avoidable.all (fun n => decide (c.later≤n)) &&
  decide (c.overlap≤c.joint ∧ c.overlap≤c.later ∧ c.repeated≤c.prior ∧
    c.repeated≤covered c ∧ removed c≤b) &&
  (q.jointAct != Motion.must || decide (removed c<b))

def DivisionOf (q : Powers) (l : Limits) (b : Nat) (c : Cut) :=
  c.joint<b ∧ (q.jointAct=.must → 0<c.joint) ∧
  (q.jointAct=.neither → c.joint=0) ∧ Fraction l b c.joint ∧
  (c.later=0 ∨ q.growth=true ∨ q.mitigation=true) ∧
  (∀ n,l.avoidable=some n → c.later≤n) ∧
  c.overlap≤c.joint ∧ c.overlap≤c.later ∧ c.repeated≤c.prior ∧
  c.repeated≤covered c ∧ removed c≤b ∧ (q.jointAct=.must → removed c<b)

theorem limited (q l b c) : applicable q l b c=true ↔ DivisionOf q l b c := by
  cases k : q.jointAct <;> cases a : l.avoidable <;>
    simp [applicable,DivisionOf,k,a,Option.all,fraction,and_assoc,or_assoc]

theorem reconciliation (q l b c) (h : DivisionOf q l b c) :
    covered c+c.overlap=c.joint+c.later ∧
    removed c+c.repeated=c.prior+covered c ∧
    removed c+remainder b c=b ∧ c.prior≤removed c ∧
    c.joint≤removed c ∧ c.later≤removed c := by
  obtain ⟨_,_,_,_,_,_,s,t,u,p,v,_⟩ := h
  unfold remainder removed covered at *
  omega

theorem scalar (q l b c) (h : DivisionOf q l b c) :
    Valid (overall q) b c.prior (remainder b c) := by
  obtain ⟨w,j,g,r,s,_⟩ := reconciliation _ _ _ _ h
  obtain ⟨_,m,n,_,k,_,_,_,_,_,_,z⟩ := h
  unfold Valid
  refine ⟨by omega,?_,?_⟩
  · intro a
    have d : q.jointAct=.neither ∧ q.growth=false ∧ q.mitigation=false := by
      cases o : q.jointAct <;> cases x : q.growth <;> cases y : q.mitigation <;>
        simp [overall,o,x,y] at a ⊢
    have f := n d.1
    simp [d.2.1,d.2.2] at k
    omega
  intro a
  have d : q.jointAct=.must := by
    cases o : q.jointAct <;> simp [overall,o] at a ⊢ <;> split at a <;> contradiction
  have f := m d
  have y := z d
  omega

theorem corresponding (q l b c s) (h : DivisionOf q l b c)
    (m : q.jointAct=.must) (k : l.degree=some s) :
    apportioned s b=some (b-c.joint) := by
  have p := h.2.1 m
  have w := h.2.2.2.1 s k p
  exact (share ..).mpr ⟨c.joint,w.1,w.2,p,h.1,by have := h.1;omega⟩
end Dogma.Redress.Shared.Division
