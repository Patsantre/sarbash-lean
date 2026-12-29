import Dogma.PledgeAgreement
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 13000
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance



inductive Term where
  | unchanged | cap (n : Nat) | separate (key : Key)
  deriving DecidableEq, Repr

structure Decision where
  previous : ResultLine
  byLaw : Nat
  applies : Effect Term
  reduction : Option Nat
  payable : Option Nat
  deriving Repr, DecidableEq

def amount (v : Effect Term) (n : Nat) :=
  match v with
  | .ordinary | .void => some n
  | .agreed .unchanged => some 0
  | .agreed (.cap u) => some (min u n)
  | .agreed (.separate _) => none

def judgment (i : Input) (m : Measure) (n : Nat) (v : Effect Term) (y : ResultLine) :=
  let d := adjust m n y
  let r := amount v d
  Decision.mk y d v r (r.map fun a => Inheritance.cap i.file-a)

def Verdict (i : Input) (m : Measure) (n : Nat) (v : Effect Term) (d : Decision) :=
  d.byLaw=adjust m n d.previous ∧ d.applies=v ∧
    d.reduction=amount v d.byLaw ∧
    d.payable=d.reduction.map (fun a => Inheritance.cap i.file-a)

theorem judgment_iff (i m n v y d) :
    judgment i m n v y=d ↔ d.previous=y ∧ Verdict i m n v d := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · cases d
    simp only [Verdict]
    rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl

def output (i : Input) (x : Expectation) (l : Lost.Reading) (m : Measure)
    (a : Option (Amendment Term)) (y : ResultLine) :=
  judgment i m x.amount (effect l i.facts a) y



def binding (i : Input) (x : Expectation) (a : Option (Amendment Term)) :=
  matchesInput i x && (match a with
    | none => true
    | some u => u.instrument==i.file.payment.i.id)

def BoundTo (i : Input) (x : Expectation) (a : Option (Amendment Term)) :=
  Addresses i x ∧ ∀ u, a=some u → u.instrument=i.file.payment.i.id

theorem binding_iff (i x a) : binding i x a=true ↔ BoundTo i x a := by
  cases a <;> simp [binding,BoundTo,address_iff]

def review (w : From) (l : Lost.Reading) (i : Input) (x : Expectation)
    (a : Option (Amendment Term)) (m : Measure) :=
  if binding i x a && !i.facts.waived then
    let g := output i x l m a
    (readings w l i).map fun z => (g z.1,g z.2)
  else []

def Supported (w : From) (l : Lost.Reading) (i : Input) (x : Expectation)
    (a : Option (Amendment Term)) (m : Measure) (d e : Decision) :=
  BoundTo i x a ∧ i.facts.waived=false ∧
  d.previous ∈ compare w l i .allClaims ∧ e.previous ∈ compare w l i .securedOnly ∧
  d.previous.before.interest=e.previous.before.interest ∧
  d.previous.after.interest=e.previous.after.interest ∧
  Verdict i m x.amount (effect l i.facts a) d ∧
  Verdict i m x.amount (effect l i.facts a) e

theorem review_iff (w l i x a m d e) :
    (d,e) ∈ review w l i x a m ↔ Supported w l i x a m d e := by
  simp only [review,Bool.and_eq_true,binding_iff,Bool.not_eq_true',Supported]
  split
  · next z =>
    simp only [Bool.and_eq_true,binding_iff,Bool.not_eq_true'] at z
    simp only [List.mem_map,Prod.mk.injEq,output,judgment_iff]
    constructor
    · rintro ⟨⟨r,s⟩,h,⟨g,t⟩,u,v⟩
      obtain ⟨p,q,c,f⟩ := (readings_iff ..).mp h
      simp only at g u
      subst r;subst s
      exact ⟨z.1,z.2,p,q,c,f,t,v⟩
    rintro ⟨_,_,p,q,c,f,t,v⟩
    exact ⟨(d.previous,e.previous),(readings_iff ..).mpr ⟨p,q,c,f⟩,⟨rfl,t⟩,rfl,v⟩
  · next z =>
    simp only [Bool.and_eq_true,binding_iff,Bool.not_eq_true'] at z
    exact iff_of_false (by simp) (fun y => z ⟨y.1,y.2.1⟩)

theorem bounded (w l i z y m n v d)
    (h : y ∈ compare w l i z) (ok : judgment i m n v y=d)
    (a) (r : d.reduction=some a) :
    a≤n ∧ a≤y.reduction ∧ y.after.toNew+a≤Inheritance.cap i.file ∧
    ∃ p, d.payable=some p ∧ p+a=Inheritance.cap i.file := by
  subst d
  obtain ⟨u,b,c,g⟩ := atMost _ _ _ _ _ h m n
  change amount v (adjust m n y)=some a at r
  have max : a ≤ adjust m n y := by
    cases v with
    | agreed t => cases t <;> simp [amount] at r <;> omega
    | _ => simp [amount] at r; omega
  exact ⟨by omega,by omega, by omega,Inheritance.cap i.file-a,by simp [judgment,r],by omega⟩



def willing (n expectation tolerance : Nat) := decide (n-expectation ≤ tolerance)

theorem decisive (n expectation tolerance) :
    willing n expectation tolerance=true ∧ willing n 0 tolerance=false ↔
      tolerance<n ∧ n≤expectation+tolerance := by
  simp [willing];omega

end Dogma.Personal.Transfer.Collateral.Damage.Reliance
