import Dogma.Chapter01
set_option autoImplicit false

namespace Dogma.Faith.Particular



structure Role where
  deal : Deal
  bearer : Person
  beneficiary : Person
  reason : Scene
  deriving Repr, DecidableEq

def forRole (r : Reading) (a : Role) (f : File) :=
  if a.deal == f.pair.deal && a.bearer == f.who && a.beneficiary == f.other && a.reason == f.scene
  then some (review r f) else none

theorem relevant (r : Reading) (a : Role) (f : File) (j : Decision) :
    forRole r a f = some j ↔
      a.deal=f.pair.deal ∧ a.bearer=f.who ∧ a.beneficiary=f.other ∧ a.reason=f.scene ∧
      Justified r f j := by simp [forRole,review_iff,and_assoc]

def professional : Role := ⟨7,10,20,crane⟩
def back : Item Conduct := ⟨1,7,⟨3,1⟩,⟨20,10,.warn⟩⟩

theorem message :
    forRole writer professional (episode crane [back]) = some .deviates ∧
    forRole writer professional {episode crane [back] with who:=20,other:=10} = none ∧
    forRole writer professional (episode crane [evidence .warn]) = some .followsExample := by
  decide




structure Call where
  debt : Key
  beneficiary : Person
  bank : Person
  principal : Person
  independent : Bool
  enrichment : Bool
  deriving Repr, DecidableEq

def matchesDebt (b : Bond) (p : Item Delivery) (c : Item Call) :=
  b.direct p && p.what.units == b.units && b.debtor != b.creditor &&
    c.what.principal == b.debtor && c.what.beneficiary == b.creditor &&
    c.what.bank != b.debtor && c.what.bank != b.creditor &&
    c.what.debt == b.key && c.deal != b.deal &&
    p.uid != c.uid && p.time.earlier c.time

def abuse (b : Bond) (p : Item Delivery) (c : Item Call) (t : Moment) :=
  matchesDebt b p c && c.time.through t && c.what.independent && c.what.enrichment

theorem abuse_iff (b : Bond) (p : Item Delivery) (c : Item Call) (t : Moment) :
    abuse b p c t=true ↔ Qualifies b p ∧ p.what.units=b.units ∧ b.debtor≠b.creditor ∧
    c.what.principal=b.debtor ∧ c.what.beneficiary=b.creditor ∧
    c.what.bank≠b.debtor ∧ c.what.bank≠b.creditor ∧
    c.what.debt=b.key ∧ c.deal≠b.deal ∧ p.uid≠c.uid ∧ p.time.earlier c.time=true ∧
    c.time.through t=true ∧ c.what.independent=true ∧ c.what.enrichment=true := by
  simp [abuse,matchesDebt,direct_iff,and_assoc]

def paid : Item Delivery := ⟨4,7,⟨3,1⟩,⟨3,10,20,.money 1,4⟩⟩
def call : Item Call := ⟨5,8,⟨3,2⟩,⟨3,20,30,10,true,true⟩⟩

theorem ordered :
    abuse Origin.b paid call ⟨3,2⟩=true ∧
    abuse Origin.b paid {call with time:=⟨3,0⟩} ⟨3,2⟩=false ∧
    abuse Origin.b paid {call with what:={call.what with debt:=4}} ⟨3,2⟩=false ∧
    abuse Origin.b paid {call with what:={call.what with beneficiary:=40}} ⟨3,2⟩=false ∧
    abuse Origin.b paid call ⟨3,1⟩=false := by decide

end Dogma.Faith.Particular

namespace Dogma.One.History
open Priority

structure Pact where
  receipt : Key
  first : Person
  second : Person
  accord : Accord
  deriving Repr, DecidableEq




def connected (x : Item Delivery) (a : Item Pact) (y : Item Delivery) (t : Moment) :=
  x.uid != a.uid && a.uid != y.uid && x.uid != y.uid && a.deal == x.deal &&
    a.what.receipt == x.uid && a.what.first == x.what.giver &&
    a.what.second == x.what.recipient && x.time.earlier a.time &&
    a.time.through y.time && y.time.through t

def settle (x : Item Delivery) (q : Inquiry) (a : Item Pact) (y : Item Delivery) (t : Moment) :=
  if connected x a y t then alternative x q a.what.accord (some y) else none

theorem result (x : Item Delivery) (q : Inquiry) (a : Item Pact) (y : Item Delivery)
    (t : Moment) (proper : x.what.giver ≠ x.what.recipient) (n : 0<x.what.units) :
    settle x q a y t=some 0 ↔
      x.uid≠a.uid ∧ a.uid≠y.uid ∧ x.uid≠y.uid ∧ a.deal=x.deal ∧
      a.what.receipt=x.uid ∧ a.what.first=x.what.giver ∧ a.what.second=x.what.recipient ∧
      x.time.earlier a.time=true ∧ a.time.through y.time=true ∧ y.time.through t=true ∧
      Replaced (Gain.restore x) q a.what.accord (some y) := by
  unfold settle
  have h := substitution x q a.what.accord (some y) proper n
  rw [← h]
  have gate : connected x a y t=true ↔
      x.uid≠a.uid ∧ a.uid≠y.uid ∧ x.uid≠y.uid ∧ a.deal=x.deal ∧
      a.what.receipt=x.uid ∧ a.what.first=x.what.giver ∧ a.what.second=x.what.recipient ∧
      x.time.earlier a.time=true ∧ a.time.through y.time=true ∧ y.time.through t=true := by
    simp [connected,and_assoc]
  have select (p : Bool) (z : Option Nat) :
      (if p then z else none) = some 0 ↔ p=true ∧ z=some 0 := by cases p <;> simp
  rw [select,gate]
  simp only [and_assoc]

def pact : Item Pact := ⟨4,7,⟨2,1⟩,⟨3,20,10,agreement⟩⟩

theorem limits :
    settle Gain.right gap pact inLieu ⟨5,1⟩ = some 0 ∧
    settle Gain.right gap pact {inLieu with uid:=Gain.right.uid} ⟨5,1⟩=none ∧
    settle Gain.right gap pact {inLieu with time:=⟨1,2⟩} ⟨5,1⟩=none ∧
    settle Gain.right gap pact inLieu ⟨5,0⟩=none ∧
    settle Gain.right gap {pact with what:={pact.what with receipt:=8}} inLieu ⟨5,1⟩=none ∧
    settle Gain.right gap {pact with what:={pact.what with
      accord:={agreement with harmsOthers:=true}}} inLieu ⟨5,1⟩=some 6 := by decide

end Dogma.One.History
