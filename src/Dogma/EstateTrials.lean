import Dogma.EstateDuty
set_option autoImplicit false

namespace Dogma.Personal.Transfer.Inheritance.Trial
open Collateral Collateral.Trial

def thin : Case :=
  let a:=matter 2 2 1
  let b:={a with payment:={a.payment with primary:={a.payment.primary with terms:={a.payment.primary.terms with security:=none}}}}
  { b with payment:={b.payment with i:={b.payment.i with covers:=Volume.sanction}}
           claim:=⟨1,0,1,0,0⟩
           paid:=⟨0,0,1,0,0⟩ }

def data : FileData := ⟨.document 11,[],[11],⟨1,1⟩,⟨0,1⟩,some ⟨2,0⟩,1⟩
def succession (d : Moment) (n : Nat) (r : Nat := 0) : Record :=
  ⟨⟨9,0,d⟩,⟨⟨false,false⟩,⟨false,false⟩⟩,⟨4,d,true,true,n,0⟩,r⟩
def beforeDeath := succession ⟨1,2⟩ 40
def book (u : Nat) := {matter 50 50 u with cut:=⟨3,2⟩}
def exposure (b : Case) (x := data) := (own b x b.payment.move.date).map (·.qty)
def right (b : Case) := (titleOf b).map (·.successor.units)
def statute (b : Case) :=
  {b with payment:={b.payment with i:={b.payment.i with formation:=.byLaw true}}}
def subsidiary (b : Case) :=
  {b with payment:={b.payment with i:={b.payment.i with route:=.subsidiary}}}

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem restricted :
    simple thin=2 ∧ cap thin=1 ∧ right thin=some 1 ∧
    thin.payment.i.amount thin.cut.day [Volume.project thin.claim] []=.ok 1 ∧
    exposure thin=some 1 ∧
    assess thin (succession ⟨1,2⟩ 1)=some (4,2,true,false,1,1,1,1,1) ∧
    Rank.dossier (succession ⟨1,2⟩ 1).estate thin.cut 2 (remaining thin.payment) 1 0=
      some (2,1,1,1,1) := by
  repeat' first | apply And.intro | rfl

theorem dates :
    exposure (book 50)=some 50 ∧
    assess (book 50) beforeDeath=some (4,2,true,false,50,0,50,40,50) ∧
    assess (book 50) {beforeDeath with fromHeir:=40}=some (4,2,true,false,50,0,50,0,10) ∧
    assess (book 50) (succession ⟨2,1⟩ 40 40)=some (4,2,true,true,50,0,50,0,10) ∧
    assess (book 50) (succession ⟨2,2⟩ 40 40)=some (4,2,false,true,50,0,50,0,10) ∧
    assess (book 50) (succession ⟨3,3⟩ 40)=none ∧
    assess (book 30) beforeDeath=some (4,2,true,false,50,20,30,30,30) ∧
    assess (book 30) {beforeDeath with fromHeir:=31}=none ∧
    assess (book 50) {beforeDeath with fromHeir:=41}=none := by
  repeat' first | apply And.intro | rfl

def variant (w : Record) := assess (book 50) w
theorem persons :
    variant {beforeDeath with report:={beforeDeath.report with who:=1}}=none ∧
    variant {beforeDeath with report:={beforeDeath.report with happened:=⟨1,3⟩}}=none ∧
    variant {beforeDeath with nature:=⟨⟨true,false⟩,⟨false,false⟩⟩}=none ∧
    variant {beforeDeath with estate:={beforeDeath.estate with heir:=2}}=none ∧
    variant {beforeDeath with estate:={beforeDeath.estate with accepted:=false}}=none ∧
    variant {beforeDeath with estate:={beforeDeath.estate with spentElsewhere:=41}}=none ∧
    variant {beforeDeath with estate:={beforeDeath.estate with spentElsewhere:=10}}=
      some (4,2,true,false,50,0,50,30,50) := by
  repeat' first | apply And.intro | rfl

theorem noInference :
    right (statute thin)=some 1 ∧ exposure (statute thin)=none ∧
    right (subsidiary thin)=some 1 ∧ exposure (subsidiary thin)=none ∧
    exposure thin {data with defaultAt:=some ⟨2,2⟩}=none ∧
    exposure thin {data with defaultAt:=some ⟨2,1⟩}=some 1 ∧
    exposure thin {data with words:=.document 12,deals:=[11,12]}=none ∧
    exposure thin {data with currency:=2}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Inheritance.Trial
