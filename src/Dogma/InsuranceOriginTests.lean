import Dogma.InsuranceDamage
import Dogma.PolicyLiabilityTests
set_option autoImplicit false
set_option maxRecDepth 5000
namespace Dogma.Cession.Policy.Insurance.Tests
open Dogma.One.Injury.Title
open Damage

def birth : Moment := ⟨2,1⟩
def endDate : Moment := ⟨7,1⟩
def atFour : Moment := ⟨6,4⟩
def debt : Bond := ⟨41,11,41,.injury,1,2,.doAct,.money 1,100⟩
def insurance (g : Ground) : Bond := ⟨98,22,72,g,4,2,.doAct,.money 1,111⟩
def pay (id n : Nat) (date stamp : Moment) : Tranche :=
  ⟨id,41,⟨id+100,22,date,⟨98,4,2,.money 1,n⟩⟩,stamp⟩
def a := pay 51 30 ⟨3,1⟩ ⟨3,2⟩
def b := pay 52 20 ⟨6,1⟩ endDate
def c := pay 53 60 ⟨6,2⟩ ⟨6,3⟩
def last := pay 54 1 ⟨6,3⟩ ⟨6,4⟩
def allPaid := [a,b,c,last]
def car := Interest.property 8
def house (g : Ground) (k := car) (xs := [a,b]) : Dossier :=
  let x := k.subject
  let d := insurance g
  ⟨⟨41,11,birth,⟨x,2,1,true,true,true⟩⟩,⟨x,2,birth⟩,k,
    ⟨41,11,⟨5,1⟩,1,2,x,100,1,⟨⟨8,1⟩,some 17,some 24⟩⟩,d,41,.yes,
      ⟨41,birth,debt,d,.yes⟩,xs⟩
def certificate (g : Ground) (e := Evidence.yes) : Certificate :=
  ⟨41,car,insurance g,e⟩
def rows (r : Report) : Option (State × List (List Nat × List Nat)) :=
  match r.answer with
  | .allocation _ w => some (w.state,w.accounts.map fun p =>
      (p.conditional.map Liability.moved,p.confirmed.map Liability.moved))
  | _ => none

def validPair := some (State.eligible,[([30,20],[30,20])])
theorem twoOrigins :
    (Dogma.One.Injury.Title.review (house .statute) endDate).decision=.examined debt .invalid [] ∧
    rows (report (house .statute) (certificate .statute) endDate)=validPair ∧
    rows (report (house .agreement) (certificate .agreement) endDate)=validPair ∧
    rows (report (house .statute) (certificate .agreement) endDate)=some (.different,[]) ∧
    rows (report (house .statute) (certificate .statute .unknown) endDate)=some (.unproved,[]) ∧
    rows (report (house .statute) (certificate .statute .no) endDate)=some (.denied,[]) ∧
    rows (report (house .statute) (certificate .statute .conflict) endDate)=some (.conflict,[]) := by
  repeat' first | apply And.intro | rfl

def general (i : Dossier) (t := endDate) := report i (certificate .agreement) t
def late := house .agreement car allPaid
theorem four :
    (general late atFour).payments=[a.receipt,b.receipt,c.receipt,last.receipt] ∧
    rows (general late atFour)=some (.eligible,[([30,20,50,0],[30])]) ∧
    rows (general late endDate)=some (.eligible,[([30,20,50,0],[30,20,50,0])]) ∧
    rows (general late ⟨6,1⟩)=some (.eligible,[([30,20],[30])]) ∧
    rows (general late ⟨6,0⟩)=some (.eligible,[([30],[30])]) ∧
    (general late ⟨4,1⟩).answer=.pending ∧
    (general late ⟨4,1⟩).payments=[a.receipt] ∧
    (general late ⟨4,1⟩).original=some (content late.event) := by
  repeat' first | apply And.intro | rfl

theorem wrongObject :
    rows (general (house .agreement (.property 9)))=some (.different,[]) ∧
    (general (house .agreement (.property 9))).payments=[a.receipt,b.receipt] ∧
    (general (house .agreement (.bodily 9))).answer=.retained debt ∧
    rows (general (house .agreement car [b,a]))=some (.different,[]) ∧
    rows (general (house .agreement car [a,a]))=some (.different,[]) ∧
    rows (general (house .agreement car [a,{b with event:=43}]))=some (.different,[]) ∧
    rows (general (house .agreement car [a,{b with receipt:={b.receipt with
      what:={b.receipt.what with recipient:=3}}}]))=some (.different,[]) := by
  repeat' first | apply And.intro | rfl

def faulty := pay 51 50 ⟨9,1⟩ ⟨9,2⟩
theorem future :
    general {late with disbursements:=allPaid++[faulty]}=general late ∧
    rows (general {late with disbursements:=allPaid++[faulty]} ⟨10,1⟩)=some (.different,[]) ∧
    rows (general {late with applicable:=.unknown,proof:={late.proof with responsible:=.unknown}} atFour)=
      some (.eligible,[([0,0,0,0],[0]),([0,0,0,0],[0]),([0,0,0,0],[0]),([30,20,50,0],[30])]) := by
  repeat' first | apply And.intro | rfl

open Liability.Tests (contract file)
def fromContract (n : Nat) :=
  let f := contract n
  let d : Insurance.File := ⟨file (contract 91),car,⟨12,car,f.duty,.yes⟩⟩
  Insurance.review d f [Cession.Policy.Tests.a,Cession.Policy.Tests.b] endDate

theorem otherTitle :
    (fromContract 91).state=.eligible ∧
    ((fromContract 91).accounts.map (fun p => Liability.total p.confirmed))=[90] ∧
    (fromContract 92).state=.different := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Policy.Insurance.Tests
