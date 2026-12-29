import Dogma.CeilingStipulation
import Dogma.CeilingChoiceTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Cap.Terms.Tests
open Intent.Tests (simple known)
open Cap.Trials (entry restriction)
open Forfeit.Writing (Offer Reading)
open Forfeit.Law (Statute)
open Obligations.Penalty (Tariff)

def rate (n : Nat) : Tariff := ⟨0,n,none⟩
def fine : Statute := ⟨entry.incident.debt,.missing,rate 80,.yes⟩
def written : Offer :=
  ⟨⟨2,true⟩,⟨3,true⟩,[(entry.incident.debt,.missing)],.signed,.signed,true,rate 30,true⟩
def normal := {simple with terms:={simple.terms with intent:=false}}
def quote (x : Intent.File) (w:=Reading.author) (a:=written) (s:=fine) :=
  pairs x .author .part .proofRisk s a false w
def protectedCase := {normal with terms:={normal.terms with consumer:=true}}

theorem same :
    statutory entry restriction=80 ∧
    Forfeit.Law.decideCase .author (some fine) none entry.incident.debt .missing .yes=
      [Forfeit.Law.floor (rate 80)] ∧
    quote normal=[(⟨.absence,false,false,false,30⟩,Forfeit.Law.floor (rate 80))] ∧
    quote normal .citation=[(⟨.absence,false,false,false,30⟩,.reductionOpen)] ∧
    quote protectedCase=[(⟨.absence,false,true,false,80⟩,Forfeit.Law.floor (rate 80))] ∧
    quote known=[(⟨.intent,true,false,true,80⟩,Forfeit.Law.floor (rate 80))] ∧
    quote normal .author {written with tariff:=rate 90}=
      [(⟨.absence,false,false,false,30⟩,Forfeit.Law.higher (rate 90))] := by
  repeat' first | apply And.intro | rfl

theorem separateFiles :
    quote {normal with terms:={normal.terms with byParty:=5}}=[] ∧
    quote {normal with terms:={normal.terms with signed:=⟨4,2⟩}}=[] ∧
    quote {normal with terms:={normal.terms with signed:=⟨4,3⟩}}=[] ∧
    quote normal .author {written with form:=.oral}=[] ∧
    quote normal .author {written with debtor:=⟨4,true⟩}=[] ∧
    quote normal .author {written with creditor:=⟨4,true⟩}=[] ∧
    quote normal .author {written with subject:=[(entry.incident.debt,.quality)]}=[] ∧
    quote normal .author written {fine with cause:=.quality}=[] ∧
    quote normal .author written {fine with subject:={fine.subject with key:=70}}=[] ∧
    quote normal .author written {fine with higher:=.conflict}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cap.Terms.Tests
