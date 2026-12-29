import Dogma.Conditions
import Dogma.CreditPrice




set_option autoImplicit false
namespace Dogma.Conditions.Loan
open Interest.Deferred (RateSpan rates chosen)

structure Text where
  principal : Bond
  signedDay : Nat
  indexDay : Nat
  price : Nat
  track : Bool
  onLoss : Bool
  deriving DecidableEq, Repr

structure File where
  term : Text
  signatures : List (Person × Text)
  list : List RateSpan
  citizen : Bool
  mortgage : Bool
  initial : Nat
  deriving DecidableEq, Repr

def valid (f : File) :=
  let a := f.term
  monetary a.principal && decide ((a.principal.debtor,a) ∈ f.signatures) &&
    decide ((a.principal.creditor,a) ∈ f.signatures)

def Agreed (f : File) :=
  let a := f.term
  monetary a.principal=true ∧ (a.principal.debtor,a) ∈ f.signatures ∧
    (a.principal.creditor,a) ∈ f.signatures

theorem signed (f) : valid f=true ↔ Agreed f := by simp [valid,Agreed,and_assoc]

def change (f : File) (today : Nat) : Option Scale := do
  let a := f.term
  if valid f && a.track && decide (a.signedDay<a.indexDay ∧ a.indexDay≤today) then
    let old ← rates f.list a.signedDay
    let now ← rates f.list a.indexDay
    if now<old then some ⟨a.price*now,old⟩ else none
  else none

def Quote (f : File) (d v : Nat) :=
  ∃ x, f.list.filter (fun r => r.kind==.refinancing &&
    decide (r.since≤d ∧ d<r.before))=[x] ∧ x.value=v

def Lower (f : File) (t old now : Nat) :=
  Agreed f ∧ f.term.track=true ∧ f.term.signedDay<f.term.indexDay ∧
    f.term.indexDay≤t ∧ Quote f f.term.signedDay old ∧ Quote f f.term.indexDay now ∧ now<old

theorem difference (f t s) : change f t=some s ↔
    ∃ old now, Lower f t old now ∧ s=⟨f.term.price*now,old⟩ := by
  unfold change
  dsimp only
  split
  · rename_i k
    simp only [Bool.and_eq_true,decide_eq_true_eq,signed] at k
    obtain ⟨⟨a,b⟩,c,d⟩ := k
    simp only [Lower,Quote,←chosen,a,b,c,d,true_and]
    cases _r : rates f.list f.term.signedDay <;> cases _u : rates f.list f.term.indexDay <;>
      simp [bind,Option.bind]
    constructor
    · rintro ⟨lo,eq⟩
      exact ⟨_,_,⟨rfl,rfl,lo⟩,eq.symm⟩
    · rintro ⟨_,_,⟨rfl,rfl,lo⟩,eq⟩
      exact ⟨lo,eq.symm⟩
  · rename_i k
    simp only [Bool.and_eq_true,decide_eq_true_eq,signed] at k
    exact iff_of_false (by simp) (fun ⟨_,_,⟨a,b,c,d,_⟩,_⟩ => k ⟨⟨a,b⟩,c,d⟩)

theorem original (f t s old now) (h : Lower f t old now) (p : change f t=some s) :
    0<s.denominator ∧ s.numerator=f.term.price*now ∧ s.denominator=old ∧
    ∀ n, s.exact 1=some n ↔ fallingRate old now f.term.price=some n := by
  obtain ⟨i,j,⟨_,_,_,_,a,b,_⟩,rfl⟩ := (difference ..).mp p
  obtain ⟨_,_,_,_,c,d,e⟩ := h
  unfold Quote at a b c d
  rw [←chosen] at a b c d
  have g := Option.some.inj (a.symm.trans c)
  have r := Option.some.inj (b.symm.trans d)
  subst i; subst j
  simp [Scale.exact_iff,decline_iff,e,show 0<old by omega]

def trigger (f : File) (value : Nat) : Acceleration :=
  ⟨f.citizen,f.mortgage,f.term.onLoss,f.initial,value⟩

inductive Review where | excluded | outside | noClause
  deriving Repr, DecidableEq

def acceleration (f : File) (today value : Nat) :=
  if !valid f || today<f.term.signedDay then none
  else if !f.term.onLoss then some Review.noClause
  else if challenged (trigger f value) then some .excluded else some .outside

theorem veto (f t p) : acceleration f t p=some .excluded ↔
    Agreed f ∧ f.term.signedDay≤t ∧ f.term.onLoss=true ∧ f.citizen=true ∧ f.mortgage=true := by
  cases a : valid f <;> cases b : f.term.onLoss <;> by_cases g : t<f.term.signedDay <;>
    simp [acceleration,a,b,g,←signed,challenged,trigger,Nat.not_le.mpr,Nat.le_of_not_gt,and_assoc] <;>
    first | omega | split <;> simp_all

theorem both (f t p s) (a : acceleration f t p=some .excluded) (h : change f t=some s) :
    ∀ v, acceleration f t v=some .excluded ∧ byLoss (trigger f v)=false ∧
    ∃ old now, Lower f t old now ∧ s=⟨f.term.price*now,old⟩ := by
  intro v
  have e := (veto ..).mp a
  exact ⟨(veto ..).mpr e,by simp [byLoss,challenged,trigger,e.2.2.1,e.2.2.2.1,e.2.2.2.2],
    (difference ..).mp h⟩

end Dogma.Conditions.Loan
