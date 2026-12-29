import Dogma.PledgeTermsDate
import Dogma.PromiseBillTests

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

namespace Dogma.Personal.Volume.PledgeTerms.Tests
open Bill (Award Decree Findings)
open Bill.Tests (sale judgment guarantor)
open Obligations.Penalty (DamagesRule)

def terms := Bill.Tests.terms
def payment := Backing.Schedule.Tests.payment
def issued := judgment.issued
def special : Injury.Selection.Source := ⟨.clause 38,11,7,.yes,.cumulative⟩
def punitive := Combination.above special.basis
def loss (n : Nat) : Injury.Value.Line := ⟨71,⟨11,0⟩,true,.spent,n⟩
def costs : Litigation := ⟨judgment.filed,1,0,1,72,3,true⟩
def facts : Facts :=
  { subject:=sale.price, beneficiary:=1, known:=issued
    creditKey:=70, creditDue:=true, credit:=8, liable:=.yes
    law:=.no, pact:=.yes, penaltyKey:=73, penalty:=7, reduction:=0
    extra:=some special, losses:=[loss 4], avoidable:=0, removed:=0, suit:=some costs }
def brief := {facts with creditDue:=false,law:=.yes,pact:=.no,suit:=none}
def ordinary := {facts with extra:=none}
def eleven := {ordinary with losses:=[loss 11]}
def unpenalized := {ordinary with pact:=.no}
def allFive : Award := ⟨100,8,7,4,3⟩
def principal : Award := ⟨100,0,7,4,0⟩
def other : Award := ⟨100,8,0,4,3⟩
def left := {other with price:=0}
def form (x : Facts) : Case := ⟨sale,terms,issued,x,.unknown⟩
def late := {form unpenalized with
  sale:={sale with paid:=[payment 100 ⟨10,2⟩]},continues:=.yes}
def decree (a : Award) : Decree := {judgment with sums:=a}
def inspect (w : Case) (a : Award) := w.check (decree a)
def previous (w : Case) (a : Award) (f : Findings) :=
  Bill.ruled w.sale w.cover (decree a) w.date f
def original (x : Exposure) := (terms.guaranty.amount 12 [x] []).toOption
def older (r : DamagesRule) (credit expense : Nat) : Exposure :=
  ⟨7,0,1,100,⟨credit,r.split 7 4,true,expense⟩,{}⟩
def result (k : Combination) (a : Award) (q : Nat) (l:=false) (p:=true)
    (s:=State.outstanding) : Answer := ⟨k,1,s,⟨l,p,a,q⟩⟩
def total (w : Case) := w.compute.map (fun xs => xs.map (·.bill.recoverable))


theorem law1126 :
    original (older .offset 0 0)=some 107 ∧
    original (older .cumulative 0 0)=some 111 ∧
    assess sale.price issued brief=some (punitive,⟨false,8,.yes,.no,7,true,4,0⟩) ∧
    previous (form brief) principal (findings brief 4)=some [] ∧
    previous (form brief) {principal with rest:=0} (findings brief 4)=
      some [⟨true,false,{principal with rest:=0},107⟩] ∧
    (form brief).compute=some [result punitive principal 111 true false] ∧
    inspect (form brief) principal=some [result punitive principal 111 true false] ∧
    total (form {brief with extra:=none})=some [107] ∧
    total (form {brief with losses:=[]})=some [107] ∧
    total (form {brief with law:=.no})=some [104] ∧
    total (form {brief with liable:=.no})=some [100] := by
  repeat' first | apply And.intro | rfl


theorem five1129 :
    original (older .cumulative 8 3)=some 122 ∧
    previous (form facts) allFive (findings facts 4)=some [] ∧
    inspect (form facts) allFive=some [result punitive allFive 122] ∧
    (form facts).compute=some [result punitive allFive 122] ∧
    (form ordinary).compute=some [result .offset {allFive with rest:=0} 118] ∧
    inspect (form ordinary) allFive=some [] ∧
    inspect (form eleven) allFive=some [result .offset allFive 122] ∧
    previous (form eleven) allFive (findings eleven 11)=some [⟨false,true,allFive,122⟩] ∧
    (form {unpenalized with losses:=[loss 11]}).compute=
      some [result .offset {other with rest:=11} 122 false false] ∧
    inspect (form {unpenalized with losses:=[loss 11]}) allFive=some [] ∧
    inspect (form {facts with law:=.yes}) allFive=some [result punitive allFive 122 true true] ∧
    inspect (form {facts with extra:=some {special with basis:=.law 12}}) allFive=
      some [result (.above (.law 12)) allFive 122] := by
  repeat' first | apply And.intro | rfl

def remainder := result .offset left 15 false false .retained
def priceOnly := {terms with guaranty:=test debt}



theorem after1135 :
    (form unpenalized).compute=some [result .offset other 115 false false] ∧
    total {form unpenalized with cover:=priceOnly}=some [100] ∧
    Backing.Schedule.onTime late.sale=false ∧ late.balance.due=0 ∧
    Promise.recover late.cover late.balance issued=none ∧
    Bill.possible terms.guaranty 0 0 (findings unpenalized 4)=[remainder.bill] ∧
    original (exposure sale.price left)=some 15 ∧
    previous late left (findings unpenalized 4)=none ∧
    late.compute=some [remainder] ∧ inspect late left=some [remainder] ∧
    late.request remainder=some ⟨1,2,100,7,.money 1,15⟩ ∧
    total {late with cover:=priceOnly}=some [0] ∧
    {late with continues:=.no}.compute=some [result .offset left 0 false false .ended] ∧
    {late with continues:=.unknown}.compute=none ∧
    {late with continues:=.conflict}.compute=none ∧
    total {late with facts:=facts}=some [22] := by
  repeat' first | apply And.intro | rfl




theorem unsupported :
    Bill.possible terms.guaranty 0 100 {findings ordinary 4 with pact:=.unknown}=
      [⟨false,false,other,115⟩,⟨false,true,{allFive with rest:=0},118⟩] ∧
    Bill.possible terms.guaranty 0 100 {findings ordinary 4 with pact:=.conflict}=[] ∧
    inspect (form {facts with pact:=.unknown}) allFive=none ∧
    inspect (form {facts with pact:=.conflict}) allFive=none ∧
    inspect (form {facts with liable:=.unknown}) allFive=none ∧
    inspect (form {facts with liable:=.no}) allFive=some [] ∧
    inspect (form {facts with pact:=.no}) allFive=some [] ∧
    total (form {facts with extra:=some {special with applies:=.unknown}})=none ∧
    total (form {facts with extra:=some {special with affected:=9}})=none ∧
    total (form {facts with extra:=some {special with deal:=12}})=none ∧
    total (form {facts with extra:=some {special with form:=.exclusive}})=none ∧
    total (form {facts with creditDue:=false})=some [114] ∧
    total (form {facts with suit:=some {costs with due:=false}})=some [119] ∧
    total (form {facts with losses:=[{loss 4 with caused:=false}]})=some [118] ∧
    total (form {facts with losses:=[{loss 4 with kind:=.needed false}]})=some [118] := by
  repeat' first | apply And.intro | rfl

def over := {facts with losses:=[loss 10]}
def shaved := {over with avoidable:=6,removed:=6}




theorem repeatLoss :
    inspect (form over) {allFive with rest:=10}=some [result punitive {allFive with rest:=10} 128] ∧
    inspect (form over) {allFive with rest:=13}=some [] ∧
    total (form {over with extra:=none})=some [121] ∧
    total (form {over with avoidable:=6})=some [128] ∧
    inspect (form shaved) allFive=some [result punitive allFive 122] ∧
    inspect (form shaved) {allFive with rest:=10}=some [] ∧
    total (form {shaved with removed:=7})=none ∧
    total (form {shaved with avoidable:=11})=none ∧
    inspect (form {facts with reduction:=5}) {allFive with fine:=2}=
      some [result punitive {allFive with fine:=2} 117] ∧
    inspect (form {facts with reduction:=5}) {allFive with fine:=2,rest:=9}=some [] ∧
    inspect (form {ordinary with reduction:=5}) {allFive with fine:=2,rest:=2}=
      some [result .offset {allFive with fine:=2,rest:=2} 115] ∧
    total (form {facts with reduction:=8})=none ∧
    total (form {facts with losses:=[loss 4,loss 4]})=none ∧
    total (form {facts with losses:=[loss 4,{loss 2 with kind:=.incurred}]})=none ∧
    total (form {facts with losses:=[{loss 4 with loss:=costs.costKey}]})=none ∧
    total (form {facts with losses:=[{loss 4 with loss:=facts.creditKey}]})=none ∧
    total (form {facts with losses:=[loss 4,{loss 4 with loss:=99}]})=some [126] := by
  repeat' first | apply And.intro | rfl

def checkAgainst (j : Decree) := (form facts).check j
def decree122 := decree allFive
def withSuit (s : Litigation) := (form {facts with suit:=some s}).compute

theorem wrongPerson :
    (form facts).request {result punitive allFive 122 with recipient:=2}=none ∧
    (form ordinary).request (result punitive allFive 122)=none ∧
    (form {facts with liable:=.unknown}).request (result punitive allFive 122)=none ∧
    {late with continues:=.no}.request remainder=none ∧
    {late with continues:=.no}.request (result .offset left 0 false false .ended)=none ∧
    withSuit {costs with defendant:=2}=none ∧
    withSuit {costs with claimant:=2}=none ∧
    withSuit {costs with recipient:=3}=none ∧
    total (form {facts with beneficiary:=3})=none ∧
    total (form {facts with subject:={sale.price with key:=6}})=none ∧
    checkAgainst {decree122 with respondent:=2}=none ∧
    checkAgainst {decree122 with plaintiff:=2}=none ∧
    checkAgainst {decree122 with debt:=9}=none ∧
    checkAgainst {decree122 with currency:=2}=none ∧
    checkAgainst {decree122 with filed:=⟨11,2⟩}=none ∧
    checkAgainst {decree122 with issued:=⟨12,0⟩}=none ∧
    inspect {form facts with date:=⟨12,0⟩} allFive=none ∧
    total (form {facts with losses:=[{loss 4 with known:=⟨12,2⟩}]})=none ∧
    total (form {facts with losses:=[{loss 4 with known:=sale.first}]})=none := by
  repeat' first | apply And.intro | rfl

def receipts (xs : List (Item Delivery)) := {late with sale:={sale with paid:=xs}}
def paid := payment 100 ⟨10,2⟩
def limited (spent n : Nat) :=
  {terms with spent:=spent,guaranty:={test all with totalPaymentLimit:=some n}}
def mixed := {form facts with
  sale:={sale with paid:=[payment 20 ⟨10,2⟩,guarantor 11]}
  cover:=limited 11 40}

theorem dated :
    total {late with sale:=Backing.Schedule.Tests.price 60}=none ∧
    total {late with sale:=Backing.Schedule.Tests.price 60 ⟨10,2⟩}=some [15] ∧
    total (receipts [payment 99 ⟨10,2⟩])=some [16] ∧
    total (receipts [payment 101 ⟨10,2⟩])=none ∧
    total (receipts [paid,paid])=none ∧
    total (receipts [{paid with what:={paid.what with recipient:=2}}])=none ∧
    total (receipts [{paid with time:=judgment.filed}])=none ∧
    total {late with cover:={terms with guaranty:={test all with activeOn:=fun _ => false}}}=none ∧
    inspect mixed {allFive with price:=69}=some [result punitive {allFive with price:=69} 29] ∧
    total {mixed with cover:=limited 0 40}=none ∧
    total {mixed with cover:=limited 11 10}=none ∧
    total {mixed with cover:=limited 11 11}=some [0] ∧
    total {form facts with cover:={terms with guaranty:=test sanction}}=some [11] ∧
    total {form facts with cover:={terms with guaranty:=test (fun c => c==.damages)}}=some [4] := by
  repeat' first | apply And.intro | rfl


theorem witness :
    (form facts).Permitted (result punitive allFive 122) ∧
    late.Permitted remainder ∧
    ¬ ∃ ys, previous (form facts) allFive (findings facts 4)=some ys ∧ ∃ r, r ∈ ys := by
  refine ⟨(Case.both ..).mp ⟨[_],rfl,List.mem_cons_self ..⟩,
          (Case.both ..).mp ⟨[_],rfl,List.mem_cons_self ..⟩,?_⟩
  exact Case.lostByRuled (form facts) (decree allFive) (result punitive allFive 122)
    special.basis (findings facts 4) rfl ⟨[_],rfl,List.mem_cons_self ..⟩ (by decide) (by decide)

end Dogma.Personal.Volume.PledgeTerms.Tests
