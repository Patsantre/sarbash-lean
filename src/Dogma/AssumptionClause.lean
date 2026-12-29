import Dogma.AssumptionInboxTests



set_option autoImplicit false
namespace Dogma.Assumption.Inbox.Clause
open Obligations.DebtAssumption
open Cession.Archive (clock)
structure Text where
  id : Key
  version : Key
  source : Key
  debt : Key
  creditor : Person
  original : Person
  candidates : Option (List Person)
  allowsTransfer : Bool
  deriving Repr, DecidableEq

structure Signature where
  signed : Text
  person : Person
  date : Moment
  deriving Repr, DecidableEq


structure Pair where
  first : Signature
  second : Signature

def jointly (p : Pair) :=
  let x := p.first.signed
  p.second.signed==x && x.allowsTransfer && x.creditor != x.original &&
    ((p.first.person==x.creditor && p.second.person==x.original) ||
     (p.first.person==x.original && p.second.person==x.creditor))

def Given (p : Pair) :=
  let x := p.first.signed
  p.second.signed=x ∧ x.allowsTransfer=true ∧ x.creditor≠x.original ∧
   ((p.first.person=x.creditor ∧ p.second.person=x.original) ∨
    (p.first.person=x.original ∧ p.second.person=x.creditor))

theorem jointly_iff (p) : jointly p=true ↔ Given p := by
  simp [jointly,Given,and_assoc]

def atDate (p : Pair) := Cession.Prospect.maxTime p.first.date p.second.date

def mandate (p : Pair) : Mandate :=
  let x := p.first.signed
  ⟨x.id,x.source,x.debt,x.creditor,x.original,x.candidates,clock (atDate p),none,jointly p⟩

def Covers (a : Pact) (s : Moment) (p : Pair) :=
  let x := p.first.signed
  x.source=a.ref.contract ∧ x.debt=a.ref.debt ∧ x.creditor=a.ref.creditor ∧
  x.original=a.ref.original ∧ (atDate p).earlier s=true ∧
    (∀ ps, x.candidates=some ps → a.ref.incoming ∈ ps) ∧ Given p

theorem covers_iff (a s p) : valid a s (mandate p)=true ↔ Covers a s p := by
  simp [valid_iff,mandate,Covers,jointly_iff,Cession.Archive.chronology]

def consider (a es t seen p ws xs) :=
  answer a es t seen (.bound (mandate p) ws) xs

theorem unaffected (a es t seen p ws xs) :
    consider a es t seen p ws xs=consider a es t seen p [] xs := rfl

theorem changed_iff (a es t seen p ws xs d) :
    consider a es t seen p ws xs=some (.changed d) ↔
      ∃ s, Open a es t seen s ∧ Covers a s p ∧ First a s t seen xs d := by
  simp [consider,effect_iff,covers_iff]

namespace Examples
open Inbox.Tests Assumption.Trials Wills.Tests
def clause : Text := ⟨44,2,17,21,1,6,some [7],true⟩
def both : Pair := ⟨⟨clause,1,⟨1,0⟩⟩,⟨clause,6,⟨1,1⟩⟩⟩
def test (p : Pair) := consider two pair now now p contrary [about5]

theorem identical :
    test both=some (.changed ⟨5,0⟩) ∧
    test ⟨both.second,both.first⟩=some (.changed ⟨5,0⟩) ∧
    test ⟨both.first,both.first⟩=some .unknown ∧
    test ⟨both.first,{both.second with signed:={clause with version:=3}}⟩=some .unknown ∧
    test ⟨both.first,{both.second with signed:={clause with candidates:=none}}⟩=some .unknown ∧
    test ⟨both.first,{both.second with date:=day 4}⟩=some .unknown ∧
    test ⟨both.first,{both.second with date:=day 3}⟩=some (.changed ⟨5,0⟩) ∧
    test ⟨both.first,{both.second with person:=7}⟩=some .unknown := by
  repeat' first | apply And.intro | rfl

def priorResult (g : Mandate) :=
  (two.decide {completeThrough:=⟨10,0⟩,assents:=pair,advance:=[g],messages:=[toPrevious about5],withdrawals:=contrary}
    (clock now) (clock now)).toOption.map Decision.finding

theorem contrast :
    priorResult (mandate both)=some .transferred ∧
    priorResult {(mandate both) with contractuallyBinding:=false}=some .noConsent ∧
    consider two pair now now both [] [about5]=some (.changed ⟨5,0⟩) := by
  repeat' first | apply And.intro | rfl
end Examples
end Dogma.Assumption.Inbox.Clause
