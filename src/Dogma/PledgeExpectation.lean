import Dogma.PledgeIdentityTests
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 13000
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance



structure Expectation where
  instrument : Key
  holder : Person
  loan : Key
  deal : Key
  security : Key
  forDate : Moment
  confirmed : Moment
  amount : Nat
  deriving Repr, DecidableEq

def matchesInput (i : Input) (x : Expectation) :=
  let f := i.facts
  x.instrument==i.file.payment.i.id && f.citizen==i.file.payment.i.citizen &&
  x.holder == f.p && x.loan == f.b.key && x.deal == f.b.deal &&
  x.security == f.pledge && x.forDate == f.signed && f.signed.through x.confirmed &&
  x.confirmed.through i.file.cut

def Addresses (i : Input) (x : Expectation) :=
  let f := i.facts
  x.instrument=i.file.payment.i.id ∧ f.citizen=i.file.payment.i.citizen ∧
  x.holder=f.p ∧ x.loan=f.b.key ∧ x.deal=f.b.deal ∧ x.security=f.pledge ∧
  x.forDate=f.signed ∧ f.signed.through x.confirmed=true ∧ x.confirmed.through i.file.cut=true

theorem address_iff (i x) : matchesInput i x=true ↔ Addresses i x := by
  simp [matchesInput,Addresses,and_assoc]

inductive Measure where
  | shortfall | damage
  deriving Repr, DecidableEq

def measured (m : Measure) (n old now : Nat) :=
  match m with
  | .shortfall => min n old - min n now
  | .damage => min n (old-now)

theorem range (m n old now) :
    measured m n old now ≤ n ∧ measured m n old now ≤ old-now ∧
      (measured m n old now > 0 → measured m n old now + now ≤ old) := by
  cases m <;> simp only [measured] <;> omega

theorem strict (n old now) :
    measured .shortfall n old now < measured .damage n old now ↔
      0<n ∧ n<old ∧ 0<now ∧ now<old := by
  simp only [measured];omega

theorem ordered (n old now) :
    measured .shortfall n old now ≤ measured .damage n old now := by
  simp only [measured];omega

theorem lifted (m n old now) (k : old≤n) : measured m n old now=old-now := by
  cases m <;> simp only [measured] <;> omega

theorem vanished (m n old) : measured m n old 0=min n old := by
  cases m <;> simp [measured]

def adjust (m : Measure) (n : Nat) (y : ResultLine) : Nat :=
  if y.qualifies then measured m n y.before.toNew y.after.toNew else 0

theorem atMost (w l i v y) (h : y ∈ compare w l i v) (m n) :
    adjust m n y ≤ n ∧ adjust m n y ≤ y.reduction ∧
    y.after.toNew + adjust m n y ≤ Inheritance.cap i.file ∧
    adjust m n y + (Inheritance.cap i.file-adjust m n y)=Inheritance.cap i.file := by
  obtain ⟨_,_,_,a,_⟩ := (compare_iff ..).mp h
  have u := limit _ _ _ _ _ h
  have r := range m n y.before.toNew y.after.toNew
  cases e : y.qualifies <;> simp only [adjust,e,Bool.false_eq_true,if_false,if_true] at a ⊢ <;> omega

theorem entire (w l i v y) (h : y ∈ compare w l i v) (m n) (big : y.before.toNew≤n) :
    adjust m n y=y.reduction ∧ Inheritance.cap i.file-adjust m n y=y.payable := by
  obtain ⟨_,_,_,a,_⟩ := (compare_iff ..).mp h
  have u := limit _ _ _ _ _ h
  have x : adjust m n y=y.reduction := by rw [a,adjust,lifted _ _ _ _ big]
  exact ⟨x,by omega⟩

theorem signature (i : Input)
    (h : Current.Ledger.Defense.Tender.Attached i .signing) :
    Current.Ledger.Defense.Tender.Attached i .start := by
  obtain ⟨b,p,s,a,l,k,o,d,g,n,c,u,r,t,m,f,j,y,q,v,e⟩ := h
  have z : i.facts.since.through i.facts.starts=true := by
    simp only [since,Moment.through_iff] at u y ⊢
    omega
  exact ⟨b,p,s,a,l,k,o,d,g,n,c,u,r,t,m,f,j,z,q,v,e⟩

end Dogma.Personal.Transfer.Collateral.Damage.Reliance
