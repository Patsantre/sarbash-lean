import Dogma.InterestWindow
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 16000000
namespace Dogma.Overdue.Period.Tests
open GroundProof.Trial (claim record saved paid)
open Overdue.Trials (home file responsible debt remittance terms)
open PublicationFile (Papers)
def facts (c : Cause) (r : GroundProof.Record) : Case :=
  let l := file 0
  ⟨{l with reason:={l.reason with cause:=c,debt:=claim c}},record c r,⟨3,11⟩,5,⟨5,9⟩⟩
def hold := facts .retention (.held 10000 .no)
def prices (xs : List Publication) : Papers :=
  ⟨⟨home,1,5,⟨4,0⟩,.yes⟩,⟨home,xs,none⟩⟩
def yearly := prices [Trials.rate 7 3 5 3 36500]
def one := prices [Trials.rate 7 3 3 3 36500]
def change (p : Papers) (u : Special) := {p with rates:={p.rates with special:=some u}}
def ordinary (c : Case) (p := yearly) (v := Injury.Reading.quotation) :=
  bill v c responsible p 365 (fun _ => 365)
def transfer (c : Case) (e : Item Delivery) :=
  {c with book:={c.book with payments:=[e]}}
def send (t n : Nat) := transfer {hold with start:=⟨3,t⟩} (remittance 5 3 12 n)
def earlier (o : Origin) (d := 3) := {hold with book:={hold.book with limit:=some ⟨o,d⟩}}

theorem five :
    ordinary hold=some 300 ∧
    ordinary (facts .retention (.held 10000 .unknown))=none ∧
    ordinary (facts .evasion (.returnDue 10000 .yes))=some 300 ∧
    ordinary (facts .evasion (.held 10000 .no))=none ∧
    ordinary (facts .received paid)=some 300 ∧
    ordinary (facts .received saved)=none ∧
    ordinary (facts .saved saved)=some 300 ∧
    ordinary (facts .saved paid)=none ∧
    ordinary (facts (.other 88) (.named 88 .yes))=some 300 ∧
    ordinary (facts (.other 88) (.named 89 .yes))=none ∧
    ordinary (transfer (facts .received paid) (remittance 5 2 3 1))=none ∧
    ordinary (transfer (facts .saved saved) (remittance 5 2 2 1))=none ∧
    ordinary (transfer (facts .saved saved) (remittance 5 2 4 5000))=some 150 ∧
    ordinary {hold with fact:={hold.fact with first:=none}}=none := by
  repeat' first | apply And.intro | rfl

theorem times :
    ordinary (send 11 5000)=some 200 ∧ ordinary (send 12 5000)=some 150 ∧
    ordinary (send 13 5000)=some 150 ∧ ordinary (send 11 10000) one=some 100 ∧
    ordinary (send 12 10000)=none ∧ ordinary (send 13 10000)=none ∧
    ordinary (send 11 5000) one=none ∧
    ordinary (transfer hold (remittance 5 4 0 10000))=some 200 ∧
    ordinary (transfer hold (remittance 4 4 0 10000))=some 300 ∧
    ordinary (transfer hold {(remittance 5 4 0 10000) with uid:=21})=none ∧
    ordinary (earlier .law) one=some 100 ∧ ordinary (earlier .agreement) one=some 100 ∧
    ordinary (earlier .act)=some 100 ∧ ordinary (earlier .act) yearly .explanation=some 300 ∧
    ordinary (transfer (earlier .agreement 10) (remittance 5 4 1 10000))=some 200 ∧
    ordinary {hold with throughDay:=6}=none := by
  repeat' first | apply And.intro | rfl

def steps := prices [Trials.rate 7 3 3 3 700,Trials.rate 7 4 4 4 750,Trials.rate 7 5 5 5 800]
def cycles (p : Papers) :=
  bill .quotation hold responsible p 2 (fun _ => 2)
def selected := {terms with first:=4,last:=4,known:=4}
theorem changing :
    cycles steps=some 1125 ∧ cycles (prices [Trials.rate 7 3 5 3 800])=some 1200 ∧
    cycles (change steps selected)=some 1350 ∧
    cycles (change steps {selected with source:=.law})=some 1350 ∧
    cycles (change steps {selected with source:=.act})=some 1125 ∧
    cycles (change steps {selected with debt:={debt with key:=19}})=some 1125 ∧
    cycles (change steps {selected with justified:=.unknown})=none ∧
    cycles (prices [Trials.rate 7 3 3 3 700,Trials.rate 7 5 5 5 800])=none ∧
    cycles (prices [Trials.rate 7 3 5 3 700,Trials.rate 7 5 5 5 800])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Tests
