import Dogma.RubleFraction
set_option autoImplicit false
namespace Dogma.Currency.Fraction




structure Terms where
  key : Key
  deal : Deal
  debtor : Person
  creditor : Person
  measure : Unit
  unitsDue : Scale
  law : Clause
  pact : Clause
  perRuble : Nat
  deriving Repr, DecidableEq

def link (c : Terms) (n : Nat) : Bond :=
  ⟨c.key,c.deal,c.key,.agreement,c.debtor,c.creditor,.doAct,.money 1,n⟩

def payment (i : Interpretation) (t : Table) (c : Terms) (e : Item Delivery) := do
  let (k,s,q) ← value i c.measure e.time.day c.unitsDue c.law c.pact t
  let n ← units q c.perRuble
  if 0 < n ∧ c.debtor ≠ c.creditor ∧ (link c n).direct e = true then
    some (k,s,q,n,settle n e.what.units)
  else none

theorem payment_iff (i t c e k s q n z) :
    payment i t c e = some (k,s,q,n,z) ↔
    Priced i c.measure e.time.day c.unitsDue c.law c.pact t k s q ∧
    0 < c.perRuble ∧ 0 < q.denominator ∧ n*q.denominator = c.perRuble*q.numerator ∧
    0 < n ∧ c.debtor ≠ c.creditor ∧ Qualifies (link c n) e ∧ Balances n e.what.units z := by
  simp only [payment,bind,Option.bind_eq_some,←value_iff,←direct_iff,←settle_iff]
  constructor
  · rintro ⟨⟨a,b,d⟩,h,w,g,r⟩
    split at r
    · rename_i ok
      cases r
      obtain ⟨p,den,eq⟩ := (units_iff ..).mp g
      exact ⟨h,p,den,eq,ok.1,ok.2.1,ok.2.2,rfl⟩
    · cases r
  · rintro ⟨h,p,d,r,w,l,b,e⟩
    exact ⟨_,h,n,(units_iff ..).mpr ⟨p,d,r⟩,by simp [w,l,b,e]⟩

def fixedRate (a b : Nat) : Table := fun _ => some ⟨a,b⟩
def eleven : Terms := ⟨7,7,20,10,.account 0,⟨11,1⟩,{},{},100⟩
def bill (c : Terms) (e : Item Delivery) := payment .fields (fixedRate 3 2) c e

theorem inCoins :
    units ⟨33,2⟩ 1 = none ∧ units ⟨33,2⟩ 100 = some 1650 ∧
    units ⟨1,3⟩ 100 = none ∧ units ⟨1,3⟩ 300 = some 100 ∧
    value .fields x 9 ⟨1,3⟩ {} {} (fixedRate 1 1) =
      some (⟨x,.official,9⟩,⟨1,1⟩,⟨1,3⟩) ∧
    bill eleven (entry 1 1650 9) =
      some (⟨.account 0,.official,9⟩,⟨3,2⟩,⟨33,2⟩,1650,settle 1650 1650) ∧
    bill eleven (entry 1 1600 9) =
      some (⟨.account 0,.official,9⟩,⟨3,2⟩,⟨33,2⟩,1650,settle 1650 1600) ∧
    bill eleven (entry 2 1650 9) = none ∧
    bill eleven {entry 1 1650 9 with what:={(entry 1 1650 9).what with recipient:=21}} = none ∧
    bill {eleven with perRuble:=1} (entry 1 16 9) = none ∧
    bill {eleven with perRuble:=1} (entry 1 17 9) = none ∧
    bill {eleven with unitsDue:=⟨11,2⟩} (entry 1 825 8) =
      some (⟨.account 0,.official,8⟩,⟨3,2⟩,⟨33,4⟩,825,settle 825 825) := by
  repeat' first | apply And.intro | rfl

end Dogma.Currency.Fraction
