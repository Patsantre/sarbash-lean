import Dogma.GuaranteeIssuer
import Dogma.OffsetRoles



set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy
open Offset.Veto.Roles

inductive Origin where | main | internal | outside | own deriving Repr, DecidableEq
inductive Reading where | text | strictOrigin | borrowed deriving Repr, DecidableEq
structure Objection where
  fact : Key
  source : Origin
  occurred : Evidence
  reference : Bool
  clause : List Key
  principalPlea : Bool

def eligible (v : Reading) (o : Objection) :=
  let own := decide (o.fact ∈ o.clause)
  match v with
  | .text => own
  | .strictOrigin => own && o.source == Origin.own
  | .borrowed => own || (o.source == Origin.main && o.reference && o.principalPlea)

def outcomes (v : Reading) (o : Objection) (due : Nat) :=
  o.occurred.options.map fun yes => (o.principalPlea, if eligible v o && yes then 0 else due)

theorem joint (v o due answer) : answer ∈ outcomes v o due ↔
    ∃ yes, o.occurred.allows yes=true ∧ answer.1=o.principalPlea ∧
      ((eligible v o=true ∧ yes=true ∧ answer.2=0) ∨
        ((eligible v o=false ∨ yes=false) ∧ answer.2=due)) := by
  obtain ⟨b,x⟩ := answer
  simp only [outcomes,List.mem_map,Evidence.option_iff]
  apply exists_congr;intro r
  cases h : eligible v o <;> cases r <;> simp [h] <;>
    exact fun _ => ⟨fun ⟨l,j⟩ => ⟨l.symm,j.symm⟩,fun ⟨l,j⟩ => ⟨l.symm,j.symm⟩⟩

theorem unchanged (a b : Objection) (due : Nat) (u : a.fact=b.fact)
    (w : a.clause=b.clause) (k : a.occurred=b.occurred) :
    (outcomes .text a due).map Prod.snd=(outcomes .text b due).map Prod.snd := by
  simp [outcomes,List.map_map,Function.comp_def,eligible,u,w,k]

def docs : Objection := ⟨11,.main,.yes,true,[],true⟩
def owed : Objection := ⟨12,.internal,.yes,true,[],false⟩
theorem conflict :
    outcomes .text docs 60=[(true,60)] ∧ outcomes .borrowed docs 60=[(true,0)] ∧
    outcomes .text {docs with clause:=[11]} 60=[(true,0)] ∧
    outcomes .text {docs with clause:=[12]} 60=[(true,60)] ∧
    outcomes .text owed 100=[(false,100)] ∧
    outcomes .text {owed with clause:=[12]} 100=[(false,0)] ∧
    outcomes .strictOrigin {owed with clause:=[12]} 100=[(false,100)] ∧
    outcomes .text {owed with clause:=[12],occurred:=.unknown} 100=[(false,100),(false,0)] ∧
    outcomes .text {owed with clause:=[12],occurred:=.conflict} 100=[] := by
  repeat' first | apply And.intro | rfl

def books (back fee basis n : Nat) :=
  (if basis=2 then 1 else 0,if basis=1 then 10-back else 0,fee,min 20 (25-n))
theorem separate (paid fee ground paid' fee' ground' index : Nat) :
    (books paid fee ground index).2.2.2=(books paid' fee' ground' index).2.2.2 := rfl

def received (day throughDay : Nat) : Evidence :=
  if day=0 then (if throughDay<14 then .unknown else .yes) else if day≤14 then .no else .yes
def autonomy (named day extra throughDay : Nat) :=
  let r := {docs with clause:=if named=1 then [11] else [],occurred:=received day throughDay, reference:=extra==1}
  let vs := (outcomes .text r 400).map Prod.snd
  if 400 ∈ vs then (if 0 ∈ vs then [3,0] else [1,400]) else [2,0]

theorem unheard (named day a b throughDay : Nat) :
    autonomy named day a throughDay=autonomy named day b throughDay := rfl

structure Consent where
  guarantee : Key
  signer : Person
  beneficiary : Person
  claim : Key
  effective : Moment
def clause (g : Undertaking) (id : Key) (t : Moment) (c : Consent) :=
  c.guarantee==g.id && c.signer==g.parties.guarantor && c.beneficiary==g.parties.named &&
  c.claim==id && c.effective.through t

def rights (g : Undertaking) (id : Key) (t : Moment) (writtenTerms : List Key)
    (ps : List Consent) (acceptsCession : Bool) : Permission :=
  ⟨true,decide (id ∈ writtenTerms),ps.any (clause g id t),acceptsCession⟩

theorem offset_iff (g id t xs ps b) :
    refused .quoted (rights g id t xs ps b)=false ↔
      id ∈ xs ∨ ∃ c ∈ ps, c.guarantee=g.id ∧ c.signer=g.parties.guarantor ∧
        c.beneficiary=g.parties.named ∧ c.claim=id ∧ c.effective.through t=true := by
  by_cases u : id ∈ xs <;> simp [rights,refused,clause,List.any_eq_true,and_assoc,u]

def net (v : Version) (p : Permission) (ready : Bool) (guaranteed counter : Nat) :=
  let n := if !refused v p && ready then min guaranteed counter else 0
  (n,guaranteed-n,counter-n)
theorem reduced (v p ready a b) :
    let z := net v p ready a b
    z.1+z.2.1=a ∧ z.1+z.2.2=b ∧ (z.1>0 ↔
      refused v p=false ∧ ready=true ∧ a>0 ∧ b>0) := by
  simp only [net,Bool.and_eq_true,Bool.not_eq_true']
  split
  · next h => simp [h.1,h.2];omega
  · next h => simp; intro x y;exact False.elim (h ⟨x,y⟩)

def grant : Consent := ⟨5,3,1,8,⟨16,1⟩⟩
def test (v : Version) (cs : List Consent) (transfer : Bool) (ready:=true) :=
  net v (rights bank 8 ⟨16,2⟩ [] cs transfer) ready 100 20

theorem transfer :
    test .quoted [] true=(0,100,20) ∧ test .explanation [] true=(20,80,0) ∧
    test .quoted [grant] false=(20,80,0) ∧ test .quoted [grant] false false=(0,100,20) ∧
    test .quoted [{grant with effective:=⟨16,3⟩}] false=(0,100,20) ∧
    test .quoted [{grant with beneficiary:=9}] false=(0,100,20) ∧
    test .quoted [{grant with claim:=9}] true=(0,100,20) := by
  repeat' first | apply And.intro | rfl

def prior (direct onDay rightParty rightClaim : Nat) :=
  let c := {grant with effective:=⟨onDay,1⟩,beneficiary:=if rightParty=1 then 1 else 9, claim:=if rightClaim=1 then 8 else 9}
  let p := rights bank 8 ⟨16,2⟩ (if direct=1 then [8] else []) (if onDay=0 then [] else [c]) false
  let z := net .quoted p true 400 25
  [(!refused .quoted p).toNat,z.1,z.2.1,z.2.2]

end Dogma.Guarantee.Autonomy
