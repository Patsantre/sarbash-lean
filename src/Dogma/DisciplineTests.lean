import Dogma.DisciplineCompare
import Dogma.InterestPolicyTests

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace Dogma.Overdue.Period.Discipline.Tests
open Overdue.Trials (debt rate responsible remittance)
open Period.Tests (prices transfer)
open PolicyTest.Tests (term bundle)

def entry (k pos qty : Nat) : Entry :=
  ⟨{debt with key:=k,units:=10},⟨1,5⟩,[⟨k+31,1,⟨1,pos⟩,⟨k,4,5,.money 9,qty⟩⟩]⟩
def actual (pos : Nat) : Sample :=
  ⟨7,9,⟨1,1⟩,⟨1,9⟩,⟨2,0⟩,.yes,[entry 30 5 10,entry 31 pos 10,entry 32 4 9,entry 33 6 10]⟩
def gauge : Gauge := ⟨1,2,900,1100,300,⟨2,1⟩,7,9⟩

theorem oneStep :
    timely (entry 31 5 10)=10 ∧ timely (entry 31 6 10)=0 ∧
    late (entry 32 4 9)=true ∧
    delayed (actual 5)=2 ∧ delayed (actual 6)=3 ∧
    allow (actual 5) gauge term.start 200=false ∧
    allow (actual 6) gauge term.start 200=true ∧
    allow (actual 6) gauge term.start 0=true ∧
    allow (actual 6) gauge term.start 199=false ∧
    allow (actual 6) {gauge with stress:=1300} term.start 300=true ∧
    allow (actual 6) {gauge with stress:=900} term.start 200=false ∧
    allow (actual 6) {gauge with known:=term.start} term.start 200=false ∧
    allow {actual 6 with complete:=.unknown} gauge term.start 200=false ∧
    allow {actual 6 with rows:=(actual 6).rows++[entry 32 6 10]} gauge term.start 200=false := by
  repeat' first | apply And.intro | rfl

def person4 : PublicationFile.Residence := ⟨⟨4,.individual 8⟩,1,5,⟨4,0⟩,.yes⟩
def notOfficial := {rate 8 3 3 3 900 with issuer:=false}
def measure : Inquiry :=
  ⟨bundle 700 1100,.borrower,⟨person4,[notOfficial],.yes⟩,actual 6,gauge⟩
def cut (n : Nat) := transfer term (remittance 5 3 10 (10000-n))
def run (n : Nat) (i := measure) (k := 200) :=
  answers .quotation (cut n) responsible i 1 (fun _ => 1) k

theorem amounts :
    run 100=(some 7,some 9,some 11,some 13) ∧
    run 100 measure 0=(some 7,some 9,some 11,some 11) ∧
    run 100 {measure with stats:=actual 5}=(some 7,some 9,some 11,none) ∧
    run 100 {measure with factor:={gauge with market:=8}}=(some 7,some 9,some 11,none) ∧
    run 100 {measure with papers:=bundle 700 400}=(some 7,some 9,some 4,some 6) ∧
    run 60=(some 4,some 5,some 7,some 8) ∧
    run 1=(some 0,some 0,some 0,some 0) ∧
    run 0=(none,none,none,none) ∧
    difference (some 7) (some 11)=some (4,0) ∧ difference (some 7) (some 4)=some (0,3) ∧
    difference (some 7) none=none := by
  repeat' first | apply And.intro | rfl

def elsewhere := {measure with site:=.lender}
def only := prices [{notOfficial with market:=7},{rate 7 3 3 3 1100 with product:=.privateLoan}]
def home : Inquiry := {elsewhere with papers:=only,deposits:=similar only}

theorem readings :
    run 100 elsewhere=(some 7,none,some 11,some 13) ∧
    run 100 home=(none,some 9,some 11,some 13) ∧
    run 100 {home with deposits:={home.deposits with accepted:=.unknown}}=
      (none,none,some 11,some 13) ∧
    run 100 {elsewhere with deposits:=similar measure.papers}=(some 7,some 7,some 11,some 13) ∧
    run 100 {measure with deposits:={measure.deposits with
      averages:=[{notOfficial with product:=.businessDeposit}]}}=(some 7,none,some 11,some 13) ∧
    run 100 {measure with deposits:={measure.deposits with
      averages:=[{notOfficial with known:=6}]}}=(some 7,none,some 11,some 13) ∧
    run 100 {measure with deposits:={measure.deposits with
      averages:=[notOfficial,{notOfficial with rate:=700}]}}=(some 7,none,some 11,some 13) ∧
    run 100 {measure with deposits:={measure.deposits with
      averages:=[{notOfficial with currency:=8}]}}=(some 7,none,some 11,some 13) := by
  repeat' first | apply And.intro | rfl

end Dogma.Overdue.Period.Discipline.Tests
