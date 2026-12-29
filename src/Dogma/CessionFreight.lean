import Dogma.CessionApprovalTrials
set_option autoImplicit false
namespace Dogma.Cession.Votes.Freight




structure Estimate where
  about : Move
  object : Key
  quantity : Nat
  unit : Key
  toOld : Nat
  toNew : Nat
  significant : Evidence

structure Clause where
  prohibition : Bool
  priorCost : Bool
  lawBars : Bool
  deriving Repr, DecidableEq

def due (d : Estimate) (k : Clause) :=
  if k.priorCost then d.toNew-d.toOld else 0
def facts (k : Clause) (sig : List Approval) (heavy : Bool) : Facts :=
  {ban:=k.lawBars,approvals:=sig,burden:=heavy}
def clause (k : Clause) (q : Nat) : Ban.Situation :=
  ⟨k.prohibition,false,q,⟨false,false⟩,none,⟨false,false⟩⟩

def judgment (r : Right) (m : Move) (c : Bargain) (d : Estimate) (k : Clause)
    (sig : List Approval) (q : Nat) :=
  Evidence.conclude d.significant.options fun heavy =>
    allowed r m m.date c (facts k sig heavy) (clause k q)
theorem alternatives (r m c d k sig q y) : (judgment r m c d k sig q).allows y=true ↔
    ∃ v, d.significant.allows v=true ∧
      allowed r m m.date c (facts k sig v) (clause k q)=y := by
  simp only [judgment,Evidence.conclude_iff,Evidence.option_iff]

def review (r : Right) (m : Move) (c : Bargain) (d : Estimate) (k : Clause)
    (sig : List Approval) (xs : List (Item Delivery)) : Option (Nat × Evidence) := do
  guard (d.about=m ∧ r.b.object=.thing d.object ∧ r.b.conduct=.doAct ∧
    c.quantity=r.b.units ∧ d.quantity=c.quantity ∧ xs.all (fun x => x.uid != m.id)=true)
  let q ← Ban.shortfall m sig d.unit (due d k) xs
  return (q,judgment r m c d k sig q)

theorem balance (r m c d k sig xs q v) : review r m c d k sig xs=some (q,v) ↔
    d.about=m ∧ r.b.object=.thing d.object ∧ r.b.conduct=.doAct ∧
    c.quantity=r.b.units ∧ d.quantity=c.quantity ∧ (∀ p ∈ xs, p.uid≠m.id) ∧
    Trace.Admissible xs ∧
    (∃ n, Ban.Amount m d.unit xs n ∧ (if Ban.waived m sig then 0 else due d k-n)=q) ∧
    v=judgment r m c d k sig q := by
  have h : Ban.shortfall m sig d.unit (due d k) xs=some q ↔
    Trace.Admissible xs ∧ (∃ n, Ban.Amount m d.unit xs n ∧
      (if Ban.waived m sig then 0 else due d k-n)=q) := Ban.short_iff ..
  have e : (∃ n, Ban.shortfall m sig d.unit (due d k) xs=some n ∧
      (n,judgment r m c d k sig n)=(q,v)) ↔
      (Trace.Admissible xs ∧ (∃ n, Ban.Amount m d.unit xs n ∧
      (if Ban.waived m sig then 0 else due d k-n)=q)) ∧ v=judgment r m c d k sig q := by
    rw [← h]
    constructor
    · rintro ⟨a,u,p⟩
      cases p
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩;exact ⟨q,u,rfl⟩
  simp only [review,guard,Option.bind_eq_some,Option.some.injEq,bind,pure]
  split
  · next g =>
    obtain ⟨g1,g2,g3,g4,g5,g6⟩ := g
    simp only [List.all_eq_true,bne_iff_ne] at g6
    simp [g1,g2,g3,g4,g5]
    rw [and_iff_right g6]
    simpa [and_assoc] using e
  · next g =>
    simp only [List.all_eq_true,bne_iff_ne] at g
    apply iff_of_false (by simp)
    rintro ⟨i,j,l,u,x,y,_⟩
    exact g ⟨i,j,l,u,x,y⟩

theorem duties {r m c d k sig xs q v} (h : review r m c d k sig xs=some (q,v))
    (yes_ : v.allows true=true) :
    q=0 ∧ k.lawBars=false ∧
    (yes m m.debtor m.date sig=true ∨ (k.prohibition=false ∧ d.significant.allows false=true)) := by
  obtain ⟨_,obj,_,_,_,_,_,_,rfl⟩ := (balance ..).mp h
  obtain ⟨e,b,w⟩ := (alternatives ..).mp yes_
  obtain ⟨_,_,_,_,_,_,_,_,⟨l,p,_⟩,f,u⟩ := (approval_iff ..).mp w
  refine ⟨u,l,?_⟩
  by_cases g : yes m m.debtor m.date sig=true
  · exact Or.inl g
  · have e0 : e=false := by
      simpa [permission,facts,g,Foreign.cashBond,Foreign.money,obj] using p
    subst e
    exact .inr ⟨f.resolve_right g,b⟩
end Dogma.Cession.Votes.Freight
