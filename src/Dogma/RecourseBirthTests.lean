import Dogma.RecourseWrit
import Dogma.TransferFilingTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4300000
namespace Dogma.Personal.Transfer.RecourseBirth.Tests
open Collateral Prescription Prescription.Filing Backing Obligations.Security

def cash (n : Nat) :=
  let b := Collateral.Trial.matter 10 10 n
  let f := b.payment
  let d : Moment := ⟨9,1⟩
  {b with cut:=⟨18,1⟩,payment:={f with secured:=f.primary.b, move:={f.move with date:=d},paid:={f.paid with delivery:={f.paid.delivery with time:=d}}}}
def paid := cash 10
def q : Bond := ⟨8,11,5,.recourse,0,2,.doAct,.money 1,10⟩
def filing (d : Nat) : Writ := ⟨2,0,8,⟨d,2⟩⟩
def atTime (d : Nat) := deadline paid 8 8 (filing d)
def docs (b : Bond) (m : Method) (t : Moment) : Entry :=
  ⟨⟨b,m,3,b.creditor,b.key,b.deal⟩,⟨false,true,true,true⟩,t,none⟩
def old := docs paid.payment.primary.b .pledge ⟨1,0⟩
def issued := docs q .surety ⟨9,2⟩
def earlier := docs q .pledge ⟨9,0⟩
def future := docs q .penalty ⟨18,2⟩
def test (xs : List Entry) (complete := true) (r := Timing.existing) :=
  RecourseBirth.read r paid 8 ⟨old::xs,complete⟩

theorem birth :
    inquire paid 8=some q ∧
    inquire (cash 9) 8=none ∧ inquire paid 7=none ∧ inquire paid 9=none ∧
    inquire paid 100=none ∧ inquire {paid with cut:=⟨9,0⟩} 8=none ∧
    inquire {paid with clauses:=[Exceptions.pd .title]} 8=some q ∧
    titleOf {paid with clauses:=[Exceptions.pd .title]}=none := by
  repeat' first | apply And.intro | rfl

theorem limits :
    answer .law paid 8 2 8 {filing 10 with key:=7} []=some ((7,some 9,some 10),2,false) ∧
    answer .substitute paid 8 2 8 (filing 10) []=some ((8,none,none),9,true) ∧
    atTime 9=some (9,17,true) ∧ atTime 10=some (9,17,true) ∧
    atTime 16=some (9,17,true) ∧ atTime 17=some (9,17,false) ∧
    deadline paid 8 8 {filing 9 with filed:=⟨9,1⟩}=none ∧
    deadline paid 8 8 {filing 10 with byWhom:=1}=none ∧
    deadline paid 8 8 {filing 10 with key:=7}=none := by
  repeat' first | apply And.intro | rfl

theorem security :
    test []=some .bare ∧ test [] false=some .unresolved ∧
    test [issued]=some .secured ∧ test [issued] false=some .secured ∧
    test [earlier]=some .bare ∧ test [earlier] true .prospective=some .secured ∧
    test [future]=some .bare ∧ test [{issued with ceased:=some ⟨18,1⟩}]=some .bare ∧
    test [{issued with ceased:=some ⟨18,2⟩}]=some .secured ∧
    test [docs {q with debtor:=4} .surety ⟨9,2⟩]=some .bare ∧
    test [docs {q with source:=6} .surety ⟨9,2⟩]=some .bare ∧
    test [docs {q with basis:=.agreement} .surety ⟨9,2⟩]=some .bare := by
  repeat' first | apply And.intro | rfl

theorem noExhaustion :
    methods.all (fun m => test [docs q m ⟨9,2⟩]==some .secured)=true ∧
    test [docs q (.other .agreement "x") ⟨9,2⟩]=some .secured ∧
    test [docs q (.other .law "x") ⟨9,2⟩]=some .bare ∧
    test [{docs q (.other .law "x") ⟨9,2⟩ with origin:=⟨true,false,false,true⟩}]=some .secured := by
  repeat' first | apply And.intro | rfl

theorem twoBooks :
    ∃ a b, report .existing paid 8 a=some (q,[],.bare) ∧
      report .existing paid 8 b=some (q,[issued],.secured) ∧
      answer .substitute paid 8 2 8 (filing 10) []=some ((8,none,none),9,true) :=
  ⟨⟨[old],true⟩,⟨[old,issued],true⟩,rfl,rfl,rfl⟩
end Dogma.Personal.Transfer.RecourseBirth.Tests
