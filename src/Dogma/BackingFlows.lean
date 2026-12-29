import Dogma.BackingReview
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Backing.Return.Tests
open Obligations.Security Forms

def transfer (key who toParty n day pos : Nat) (obj := Object.money 1)
    (d := 17) : Item Delivery :=
  ⟨day*100+pos,d,⟨day,pos⟩,⟨key,who,toParty,obj,n⟩⟩
def give (q day : Nat) := transfer 7 20 10 q day 1
def giveBack (q day : Nat) := transfer 7 10 20 q day 1
def read (es : History) : Lane := ⟨advance,es⟩
def oneLoan (n : Nat) := read [give 100 1,giveBack n 4]
def tested := read [give 60 1,give 40 2,giveBack 20 3]
def asOf (d : Nat) : Moment := ⟨d,90⟩
def collect := Moment.mk 8 0
def totals (a : Lane) (v : Bool) := result a (asOf 9) v
def loanCover (a : Lane) (v : Reading) (i := namedEntry 3 7 60) :=
  collateral v a ⟨advance,i⟩ (asOf 9) false 40 collect advance
def paidPrice := {advance with debtor:=20,creditor:=10}
def goods := {advance with key:=8,object:=.thing 88,units:=8}
def both (es : History) : Exchange := ⟨⟨paidPrice,es⟩,⟨goods,es⟩⟩
def exchanged := [transfer 7 10 20 100 1 1,transfer 8 20 10 8 1 2 (.thing 88),
  transfer 8 10 20 3 2 1 (.thing 88)]

theorem illustrative :
    doubleReturn (both exchanged) (asOf 1)=some (100,8) ∧
    doubleReturn (both exchanged) (asOf 2)=some (100,5) ∧
    doubleReturn (both [transfer 7 10 20 100 1 1]) (asOf 2)=some (100,0) ∧
    doubleReturn {(both exchanged) with deliveredGoods:=⟨goods,[]⟩} (asOf 2)=none ∧
    totals tested true=some ⟨80,0⟩ ∧ totals tested false=some ⟨0,80⟩ ∧
    totals (read []) false=some ⟨0,0⟩ ∧
    totals (read [give 60 1,giveBack 20 2]) false=some ⟨0,40⟩ ∧
    totals (read [giveBack 20 1,give 100 2]) false=none ∧
    totals (read [give 100 2,give 100 2]) false=none ∧
    totals (read [give 60 1,give 41 2]) false=none ∧
    totals (read [transfer 7 20 11 100 1 1]) false=some ⟨0,0⟩ ∧
    totals (read [transfer 7 20 10 100 1 1 (.money 2)]) false=some ⟨0,0⟩ ∧
    totals (read [transfer 7 20 10 100 1 1 (.money 1) 12]) false=some ⟨0,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem limits :
    loanCover tested .relative=some (.accessory .restitution 60) ∧
    loanCover tested .strict=some .absent ∧
    loanCover tested .relative (housing true true false)=some .absent ∧
    loanCover (read []) .relative=some .absent ∧
    loanCover (read [give 40 1]) .relative=some (.accessory .restitution 40) ∧
    loanCover tested .relative (namedEntry 6 7 60)=some (.accessory .restitution 60) ∧
    loanCover tested .explicitPenalty (namedEntry 6 7 60)=some .absent ∧
    loanCover tested .explicitPenalty {namedEntry 6 7 60 with penaltyAgreedForRestitution:=true}=
      some (.accessory .restitution 60) ∧
    loanCover tested .explicitPenalty (namedEntry 7 7 60)=some .independentTerms := by
  repeat' first | apply And.intro | rfl

def onlyReturn : Paper := ⟨7,.penalty,true,some 1,true,false⟩
def missing : Paper := {onlyReturn with penaltyAgreedForRestitution:=false}
def one := read [give 1 1]
def altered (b : Bond) :=
  Lane.mk b [transfer b.key b.creditor b.debtor 1 1 1 b.object b.deal]

theorem priorBinding :
    collateral .relative one ⟨advance,missing⟩ (asOf 9) true 1 collect advance=some .absent ∧
    loanCover one .relative missing=some .absent ∧
    loanCover one .relative onlyReturn=some .absent ∧
    loanCover one .explicitPenalty onlyReturn=some (.accessory .restitution 1) ∧
    loanCover one .relative {missing with penaltyAgreedForContract:=true}=
      some (.accessory .restitution 1) ∧
    loanCover one .relative {missing with penaltyAgreedForContract:=true,effective:=false}=
      some .absent ∧
    loanCover one .strict (namedEntry 7 7 60)=some .independentTerms ∧
    loanCover one .relative=some (.accessory .restitution 1) ∧
    loanCover (altered {advance with deal:=18,debtor:=31}) .relative=none ∧
    loanCover (altered {advance with debtor:=31}) .relative=none ∧
    loanCover (altered {advance with creditor:=31}) .relative=none ∧
    loanCover (altered {advance with deal:=18}) .relative=none ∧
    loanCover (altered {advance with source:=44}) .relative=none ∧
    loanCover (altered {advance with object:=.money 2}) .relative=none ∧
    totals (altered {advance with basis:=.injury}) false=none := by
  repeat' first | apply And.intro | rfl

def third (t : Nat) (penalty consent invalid : Bool) :=
  let i : Paper := ⟨7,if penalty then .penalty else .surety,true,some 60,consent,true⟩
  (position (oneLoan 20) (asOf t) (!invalid) (if t<10 then 40 else 100) collect).map
    fun p => report p (adjust .explicitPenalty p i)

def fourth (n : Nat) (guarantee effective : Bool) (k : Nat) :=
  let i : Paper := ⟨k,if guarantee then .independentGuarantee else .surety,effective,none,false,true⟩
  (position (oneLoan n) (asOf 20) true 100 collect).map fun p => report p i

def test (t : Nat) (bad : Bool) :=
  let status := if bad then LoanStatus.invalid (.fixed ⟨8,8,by decide⟩) else .binding
  position (oneLoan 20) (asOf t) (!bad) 40 collect=some (loanPosition (loan 20) status {} t)

theorem actual :
    test 7 true ∧ test 8 true ∧ test 7 false ∧ test 8 false ∧
    third 7 false false true=some [80,0,2,60] ∧
    third 8 false false true=some [80,80,2,60] ∧
    third 8 false false false=some [80,20,1,60] ∧
    third 8 true false true=some [80,80,0,0] ∧
    fourth 99 false true 7=some [1,1,1,1] ∧
    fourth 100 false true 7=some [0,0,0,0] ∧
    fourth 100 true true 7=some [0,0,3,0] := by
  repeat' first | apply And.intro | rfl

def onSchedule := read [give 100 1,giveBack 40 5,giveBack 60 10]
theorem instalments :
    collateral .relative onSchedule ⟨advance,namedEntry 3 7 100⟩ (asOf 5) true 40 collect advance=
      some (.accessory .contract 60) ∧
    collateral .relative onSchedule ⟨advance,namedEntry 3 7 100⟩ (asOf 10) true 100 collect advance=some .absent ∧
    collateral .relative onSchedule ⟨advance,namedEntry 7 7 100⟩ (asOf 10) true 100 collect advance=
      some .independentTerms := by exact ⟨rfl,rfl,rfl⟩
def same (b : Bond) (c : Certificate) :=
  collateral .relative (altered b) c (asOf 9) false 1 collect b
def sent : Certificate := ⟨advance,namedEntry 3 7 60⟩
def different := {advance with deal:=18,debtor:=31}

theorem signedScope :
    same advance sent=some (.accessory .restitution 1) ∧
    same different sent=none ∧ same {advance with source:=99} sent=none ∧
    same {advance with object:=.money 2} sent=none ∧
    same different {sent with named:=different}=some (.accessory .restitution 1) ∧
    totals (altered different) false=some ⟨0,1⟩ ∧
    doubleReturn (both exchanged) (asOf 2)=some (100,5) ∧
    doubleReturn ⟨⟨paidPrice,exchanged⟩,⟨{goods with source:=99},exchanged⟩⟩ (asOf 2)=none := by
  repeat' first | apply And.intro | rfl

theorem tiedAsset (v a i t m d b n)
    (ok : collateral v a i t false m d b=some (.accessory .restitution n)) :
    Asset b.object ∧ i.named=b ∧ n+paid a t ≤ received a t := by
  obtain ⟨⟨rfl,p⟩,_,k,_⟩ := (stay ..).mp ok
  exact ⟨k.1.2.2.2.2.2.1,p,(defend _ _ _ _ _ _ _ _ ok).1⟩

def simpleReturn (o : Object) :=
  let b := {advance with object:=o,units:=1}
  let a : Lane := ⟨b,[transfer 7 20 10 1 1 1 o]⟩
  collateral .relative a ⟨b,namedEntry 3 7 1⟩ (asOf 9) false 1 collect b

theorem sameUnits :
    simpleReturn (.money 9)=some (.accessory .restitution 1) ∧
    simpleReturn (.thing 9)=some (.accessory .restitution 1) ∧
    simpleReturn (.service 9)=none ∧ simpleReturn (.help 9)=none ∧
    simpleReturn (.information 9)=none ∧ simpleReturn (.work 9)=none ∧
    simpleReturn (.right 9)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Backing.Return.Tests
