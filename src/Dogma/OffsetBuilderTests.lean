import Dogma.OffsetBuilder
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.Against.Trials
open Passive

def hired : Project :=
  ⟨⟨4,19,87,.agreement,10,20,.doAct,.work 3,1⟩,
    ⟨8,19,⟨1,2⟩,⟨4,10,20,.work 3,1⟩⟩,3,9,1200,1,.yes,.yes⟩
def checked (a : Case) (es : List Step := []) (job := hired) :=
  (job.run .receipt a cut es).map fun s => (s.book.due,s.counter,s.used,s.cash)
def alter (b : Bond) : Case := {work 1200 with price:={price 1200 with b:=b}}
def repair (d : Deal) : Project :=
  {hired with job:={hired.job with deal:=d},delivered:={hired.delivered with deal:=d}}

theorem contractor :
    checked (work 1200)=some (0,0,1200,0) ∧
    checked (work 1200) [priorFee 400]=some (400,0,800,0) ∧
    checked (work 1200 .lender) [priorFee 400]=some (400,0,800,0) ∧
    checked (work 1200) ShareBack.Trials.paid=some (0,1200,0,1200) ∧
    checked (work 1200) [priorFee 1200]=some (1200,0,0,0) ∧
    checked (work 1200) [priorFee 400 11]=checked (work 1200) ∧
    checked (work 1200) [{priorFee 400 with time:=⟨1,1⟩}]=none ∧
    checked (work 1200) [] {hired with accepted:=.unknown}=none ∧
    checked (work 1200) [] {hired with signed:=.no}=none ∧
    checked (work 1200) [] {hired with delivered:={hired.delivered with
      what:={hired.delivered.what with recipient:=21}}}=none ∧
    checked (work 1200) [] {hired with result:=2}=none ∧
    checked (alter {hired.debt with creditor:=11})=none ∧
    checked (alter {hired.debt with source:=5})=none ∧
    result (alter {hired.debt with basis:=.injury})=some (0,0,1200,0) ∧
    checked (alter {hired.debt with basis:=.injury})=none ∧
    result (alter (repair 17).debt)=some (0,0,1200,0) ∧
    checked (alter (repair 17).debt) [] (repair 17)=none ∧
    checked (alter (repair 27).debt) [] (repair 27)=some (0,0,1200,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.Trials
