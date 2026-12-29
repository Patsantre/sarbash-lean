import Dogma.AssumedProtection
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

namespace Dogma.Assumption.Protection.Tests
open Obligations.DebtAssumption Defence.Tests

def collateral (assent : Bool) (byK:=true) (group:=7) : SecurityFile Key Person :=
  let r := (file .release).agreement.ref
  {ref:=r,id:=9,provider:=10,asset:=some 11,validFrom:=⟨0,0⟩,
    instrument:={securedId:=21,method:=.pledge,effective:=true,principalLimit:=some 70},
    permissions:=if assent then [⟨9,r,10,1,some [group],⟨1,0⟩,⟨1,0⟩,byK⟩] else []}
def cover (cl : Clause) (c : SecurityFile Key Person) :=
  (file cl).securityAt c ⟨4,0⟩ ⟨4,0⟩
def compare (release approve value senior : Nat) : Option (List Nat) := do
  let c := collateral (approve=1)
  let a := if release=1 then Clause.release else .ordinary
  let .ok u := cover a c | none
  let .ok p := (file a).pledgeProceeds c 11 ⟨value,senior⟩ ⟨4,0⟩ ⟨4,0⟩ | none
  return [(u.status== .original || u.status== .both).toNat,
          (u.status== .incoming || u.status== .both).toNat,u.principal,p]
def movement (asset day : Nat) :=
  AssetMove.mk (collateral false).ref asset 6 7 ⟨day,0⟩ ⟨5,0⟩
def pass (asset day seen : Nat) : Option (List Nat) :=
  let c := {collateral false with provider:=6,moves:=[movement asset day]}
  match (file .release).securityAt c ⟨4,0⟩ ⟨seen,0⟩ with
  | .ok v => some [if v.status== .incoming then 1 else if v.status== .ended then 2 else 0,
                    v.provider,v.principal]
  | .error .evidence => some [3,0,0]
  | _ => none

def recognized (when_ : When) (asset day seen : Nat) :=
  moved when_ (collateral false).ref 11 ⟨2,0⟩ ⟨4,0⟩ ⟨seen,0⟩ [movement asset day]

def guarantee (b : Bool) :=
  let c := collateral b
  cover .release {c with asset:=none,instrument:={c.instrument with method:=.independentGuarantee}}
def terms : Endings := ⟨false,false,false,false⟩

theorem warranty :
    guarantee false=.ok ⟨.independentTerms,10,0⟩ ∧
    guarantee true=.ok ⟨.independentTerms,10,0⟩ ∧
    third .general .independent true false terms=false ∧
    third .autonomy .independent true false terms=true ∧
    third .general .independent true true terms=true ∧
    third .autonomy .independent true true {terms with waived:=true}=false := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    compare 0 0 90 30 = some [1,0,70,60] ∧
    compare 0 1 150 30 = some [1,1,70,70] ∧
    compare 1 1 90 30 = some [0,1,70,60] ∧
    compare 1 0 90 30 = some [0,0,0,0] ∧
    cover .release (collateral true false)=.ok ⟨.ended,10,0⟩ ∧
    cover .release (collateral true true 8)=.ok ⟨.ended,10,0⟩ ∧
    third .general .accessory true true terms=true ∧
    cover .release {collateral true with provider:=6}=.ok ⟨.ended,6,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem timing :
    pass 11 2 4=some [3,0,0] ∧ recognized .atRelease 11 2 4=none ∧
    pass 11 2 5=some [1,7,70] ∧ recognized .atRelease 11 2 5=some true ∧
    pass 12 2 5=some [2,6,0] ∧ recognized .atRelease 12 2 5=some false ∧
    pass 11 3 5=some [2,6,0] ∧ recognized .atRelease 11 3 5=some false ∧
    recognized .byHearing 11 3 5=some true ∧
    cover .release {collateral false with provider:=6}=.ok ⟨.ended,6,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem amount (b c : Bool) (p s : Nat) :
    compare b.toNat c.toNat p s =
      some [(!b).toNat,c.toNat,if b && !c then 0 else 70,
            min (if b && !c then 0 else 70) (p-s)] := by
  cases b <;> cases c <;> rfl
def asOwner (group:=7) (signed:=true) (onDay:=1) (known:=1) : SecurityFile Key Person :=
  let c := collateral false
  {c with provider:=6,permissions:=[⟨9,c.ref,6,1,some [group],⟨onDay,0⟩,⟨known,0⟩,signed⟩]}

def result (v : PledgeView) (c : SecurityFile Key Person) (w := When.atRelease) :=
  released v w c 11 ⟨2,0⟩ ⟨4,0⟩ ⟨5,0⟩

theorem samePledge :
    cover .release (asOwner 7)=.ok ⟨.incoming,6,70⟩ ∧
    result .quotation (asOwner 7)=.ceased ∧ result .additionalPact (asOwner 7)=.agreement ∧
    result .additionalPact (asOwner 8)=.ceased ∧
    result .additionalPact (asOwner 7 false)=.ceased ∧
    result .additionalPact (asOwner 7 true 3 3)=.ceased ∧
    result .additionalPact (asOwner 7 true 1 6)=.unknown ∧
    result .additionalPact (asOwner 7 true 2 1)=.outside ∧
    result .quotation {asOwner 7 with moves:=[movement 11 2]}=.property ∧
    result .additionalPact {asOwner 7 with moves:=[movement 11 2]}=.property ∧
    result .quotation {asOwner 7 with moves:=[movement 12 2]}=.ceased ∧
    result .quotation {asOwner 7 with moves:=[movement 11 3]}=.ceased ∧
    result .quotation {asOwner 7 with moves:=[movement 11 3]} .byHearing=.property ∧
    result .quotation {asOwner 7 with moves:=[{movement 11 2 with known:=⟨6,0⟩}]}=.unknown ∧
    result .quotation {asOwner 7 with moves:=[{movement 11 2 with known:=⟨1,0⟩}]}=.outside ∧
    (file .release).pledgeProceeds (asOwner 7) 11 ⟨90,30⟩ ⟨4,0⟩ ⟨4,0⟩=.ok 60 := by
  repeat' first | apply And.intro | rfl
def encumbered (d : Nat) :=
  {asOwner 7 with validFrom:=⟨1,0⟩,moves:=[movement 11 d]}

theorem tooEarly :
    result .quotation (encumbered 0)=.outside ∧ result .additionalPact (encumbered 0)=.outside ∧
    result .quotation (encumbered 1)=.property ∧ result .additionalPact (encumbered 2)=.property ∧
    result .quotation (encumbered 3)=.ceased ∧ result .additionalPact (encumbered 3)=.agreement ∧
    result .quotation (encumbered 3) .byHearing=.property ∧
    (file .release).securityAt (encumbered 0) ⟨4,0⟩ ⟨5,0⟩=.ok ⟨.incoming,7,70⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Protection.Tests
