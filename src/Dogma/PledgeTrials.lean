import Dogma.PledgeReview
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral

structure Finding where
  right : Option Result
  status : Status
  sales : List Sale
  deriving Repr, DecidableEq

def inspect (b : Case) (g : Scope) (v : Test) (n : Nat) : Finding :=
  ⟨titleOf b,verdict b g,quotes b g v n⟩

theorem shows (b g v n) :
    let d := inspect b g v n
    d.right=Papers.convey b.reading b.payment b.claim b.paid b.clauses b.cut ∧
    (d.status=.resolved ↔ ∃ r, r ∈ d.sales) ∧
    ∀ r, r ∈ d.sales ↔ ∃ z, d.right=some z ∧ clause b .security=some true ∧ other b g=true ∧
      Covered z g r.interest ∧ Feasible v z n r :=
  ⟨rfl,accepts ..,quoted b g v n⟩

namespace Trial
def matter (d limit paid : Nat) : Case :=
  let f := credit paid
  let s := {f with
    i:={f.i with totalPaymentLimit:=some limit}
    primary:={f.primary with b:={f.primary.b with units:=d}}}
  ⟨.literal,s,⟨d,0,0,0,0⟩,⟨paid,0,0,0,0⟩,[],whenPaid⟩
def ten := matter 10 5 5
def collateral (n : Nat) (x : Option Nat := none) : Scope := ⟨⟨9,7,3⟩,n,x⟩
def cash (b : Case) (g : Scope) (n : Nat) (v : Test := .allClaims) :=
  (inspect b g v n).sales.map (fun x => (x.toOld,x.toNew,x.unused))
def summary (b : Case) (g : Scope) :=
  let r := inspect b g .allClaims 6
  (r.right.map (fun z => z.successor.units),r.status,r.sales.length)
def altered (q : Exceptions.Issue) (p : Evidence) :=
  {ten with clauses:=[⟨100,.statute,q,true,p⟩]}

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
theorem six :
    [0,4,5,6,10,12].map (fun n => cash ten (collateral 10) n)=
      [[(0,0,0)],[(4,0,0)],[(5,0,0)],[(5,1,0)],[(5,5,0)],[(5,5,2)]] ∧
    cash ten (collateral 10) 6 .securedOnly=[(5,1,0)] ∧
    Rank.field .proportional .free ⟨5,5⟩ 6=[⟨3,3⟩] ∧
    cash ten ⟨⟨9,7,0⟩,10,none⟩ 6=[(5,1,0)] ∧
    summary ten (collateral 6)=(some 5,.resolved,5) := by
  repeat' first | apply And.intro | rfl

theorem grantor :
    summary ten ⟨⟨9,7,2⟩,10,none⟩=(some 5,.sameParty,0) ∧
    summary ten ⟨⟨9,7,1⟩,10,none⟩=(some 5,.sameParty,0) ∧
    summary ten ⟨⟨9,7,0⟩,10,none⟩=(some 5,.resolved,1) ∧
    summary ten ⟨⟨9,7,3⟩,10,none⟩=(some 5,.resolved,1) ∧
    cash (matter 1 1 1) ⟨⟨9,7,2⟩,1,none⟩ 1=[] ∧
    cash (matter 1 1 1) ⟨⟨9,7,3⟩,1,none⟩ 1=[(0,1,0)] := by
  repeat' first | apply And.intro | rfl

theorem divided :
    summary (matter 100 100 40) (collateral 60)=(some 40,.resolved,41) ∧
    cash (matter 100 100 40) (collateral 60 (some 0)) 60=[(60,0,0)] ∧
    cash (matter 100 100 40) (collateral 60 (some 40)) 60=[(20,0,40)] ∧
    cash (matter 100 100 40) (collateral 60 (some 40)) 60 .securedOnly=[(20,40,0)] ∧
    summary (matter 100 100 40) (collateral 60 (some 41))=(some 40,.impossible,0) ∧
    cash (matter 100 100 100) (collateral 60) 100=[(0,60,40)] := by
  repeat' first | apply And.intro | rfl

theorem limits :
    summary ten (collateral 10)=(some 5,.resolved,1) ∧
    summary ten (collateral 11)=(some 5,.outside,0) ∧
    summary ten ⟨⟨8,7,3⟩,10,none⟩=(some 5,.different,0) ∧
    summary ten ⟨⟨9,8,3⟩,10,none⟩=(some 5,.different,0) ∧
    summary (altered .security .unknown) (collateral 10)=(some 5,.unclear,0) ∧
    summary (altered .security .yes) (collateral 10)=(some 5,.otherTerms,0) ∧
    summary (altered .title .unknown) (collateral 10)=(none,.unclear,0) ∧
    summary (altered .title .yes) (collateral 10)=(none,.noTitle,0) ∧
    summary (matter 10 4 5) (collateral 10)=(none,.noTitle,0) := by
  repeat' first | apply And.intro | rfl

end Trial
end Dogma.Personal.Transfer.Collateral
