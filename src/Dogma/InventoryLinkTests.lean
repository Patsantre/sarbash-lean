import Dogma.InventoryLinkBundle
import Dogma.BareSecurityTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Dogma.BareSecurity.Ordinary.InventoryLink.Trials
open Cession.Bundle
open Guarantee.Assignee.Tests (pack control posted cut)

def first : Item Delivery := ⟨30,7,⟨13,4⟩,⟨11,2,1,.money 1,12⟩⟩
def rest : Item Delivery := ⟨31,7,⟨14,1⟩,⟨11,2,1,.money 1,13⟩⟩
def initial : Cession.Right := ⟨Guarantee.builder,.ordinary,⟨⟨7,1⟩,none,none⟩⟩
def file (ref : Option Key := none) : File :=
  let x := {initial with terms:={initial.terms with security:=ref}}
  ⟨⟨x,[first,rest],.yes⟩,{x with b:={x.b with units:=75}},⟨1,7,11,2,1,4,⟨14,2⟩⟩⟩
def sell : Sale := ⟨⟨1,4,true,true,75⟩,true⟩
def collateral (k : Nat) : Satellite :=
  {term:={key:=k},deal:=7,primaryKey:=11,holder:=1,kind:=.collateral,
   since:=⟨3,1⟩,amount:=some 50}
def alone : Inventory := ⟨collateral 5,[],true,initial.b,2,.no⟩
def two := {alone with other:=[collateral 9]}
def call (f : File) (i := alone) (r := Source.inventory) :=
  (applyTo f i r .together (.security .yes),applyTo f i r .together (.main sell))
def ok := (some Finding.isolated,some Finding.together)
def missing : Option Finding × Option Finding := (none,none)

theorem again :
    Ordinary.assess file alone .together (.security .yes)=none ∧
    (bundle file alone .together sell false).map (fun x =>
      (x.1.b.units,x.1.terms.security,x.2.map (·.term.key)))=some (75,none,[5]) ∧
    call file=ok ∧ call (file (some 5))=ok ∧ call (file (some 9))=missing ∧
    call file two=missing ∧ call file two (.written 5)=ok ∧
    call file two (.written 9)=missing ∧ call (file (some 9)) two (.written 5)=missing ∧
    call file {alone with complete:=false}=missing ∧
    call file {alone with provider:=4}=missing ∧
    call file {alone with focus:={alone.focus with since:=⟨14,3⟩}}=missing ∧
    call file {two with other:=[{collateral 9 with ended:=some ⟨14,2⟩}]}=ok := by
  repeat' first | apply And.intro | rfl

def bank (f : File) :=
  (Independent.paired f Tests.bank sell control (pack 4) (posted 4 41) cut).map Prod.snd

theorem guarded :
    bank file=some (4,59,59,41) ∧ bank (file (some 5))=bank file ∧
    bank (file (some 9))=none ∧
    (Guarantee.Match.Title.Spec.verified (file (some 9)).book
      (Independent.deal (file (some 9)) Tests.bank sell) control (pack 4)
      (posted 4 41) cut).map Prod.snd=some (4,59,59,41) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Dogma.BareSecurity.Ordinary.InventoryLink.Trials
