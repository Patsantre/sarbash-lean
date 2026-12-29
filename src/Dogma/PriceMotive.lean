import Dogma.CreditPriceTests




set_option autoImplicit false
namespace Dogma.Interest.Deferred.Motive
open Tests (full edit)

structure Alternative where
  object : Nat
  seller : Person
  buyer : Person
  currency : Nat
  cash : Nat
  method : Strategy
  deriving Repr, DecidableEq

def same (s : Story) (x : Alternative) :=
  let t := s.project.terms
  t.thing==x.object && t.seller==x.seller && t.buyer==x.buyer &&
    t.currency==x.currency && decide (0<x.cash)

def overlap (s : Story) (x : Alternative) (den : Nat) : Option (Nat × Nat × Bool × Bool) := do
  if same s x && decide (0<den) then
    let (_,num) ← estimate s .citation .received
    let additional ← Scale.exact ⟨1,den⟩ num
    let flags := priceRisk x.method x.cash s.project.terms.price additional
    return (s.project.terms.price-x.cash,additional,flags.1,flags.2)
  else none

theorem twoPayments (s x den a b t) :
    overlap s x den=some (a,b,true,t) ↔
    same s x=true ∧ 0<den ∧ (∃ day n, estimate s .citation .received=some (day,n) ∧
      b*den=n) ∧ a=s.project.terms.price-x.cash ∧
      x.method=.builtIn ∧ x.cash<s.project.terms.price ∧ 0<b ∧ t=false := by
  have y (n : Nat) : (Scale.mk 1 den).exact n=some b ↔ 0<den ∧ b*den=n := by
    simp [Scale.exact_iff]
  unfold overlap
  split
  · rename_i h
    obtain ⟨m,p⟩ := (Bool.and_eq_true ..).mp h
    have k := of_decide_eq_true p
    cases q : estimate s .citation .received with
    | none => simp
    | some j =>
      obtain ⟨u,v⟩ := j
      have z := y v
      cases r : (Scale.mk 1 den).exact v with
      | none => simp [r,k] at z; simp [r,z]
      | some w =>
        simp [r,k] at z
        cases e : x.method <;> simp [r,m,k,priceRisk,← z,e,and_assoc]
        constructor
        · rintro ⟨rfl,rfl,a,b,rfl⟩
          exact ⟨rfl,rfl,a,b,rfl⟩
        · rintro ⟨rfl,rfl,a,b,rfl⟩
          exact ⟨rfl,rfl,a,b,rfl⟩
  · rename_i h
    simp [Bool.and_eq_true] at h
    constructor
    · intro e; cases e
    rintro ⟨yes,pos,_⟩
    exact (Nat.ne_of_gt pos) (h yes)

def now : Alternative := ⟨6,10,20,1,100,.builtIn⟩
def dear :=
  let p := {full.project with terms:={full.project.terms with price:=110}}
  {edit full p with payments:=[Tests.pay 3 110 8]}

theorem secondCharge :
    overlap dear now 100=some (10,11,true,false) ∧
    overlap dear {now with method:=.normal} 100=some (10,11,false,false) ∧
    overlap dear {now with method:=.attracts} 100=some (10,11,false,true) ∧
    overlap full {now with method:=.attracts} 100=some (0,10,false,true) ∧
    overlap dear {now with object:=7} 100=none ∧
    overlap dear {now with currency:=2} 100=none ∧
    overlap dear now 300=none ∧
    overlap (edit dear {dear.project with onCredit:=.excludeFee}) now 100=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Interest.Deferred.Motive
