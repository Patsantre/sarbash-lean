import Dogma.DelayBenefitPreserves
import Dogma.HistoryBenefitsTests
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
namespace Dogma.Personal.Transfer.HistoryBenefits.Delay.Tests
open Dogma.Forfeit.Writing (Offer)

def debt : Bond := ⟨7,11,27,.agreement,0,1,.doAct,.money 1,10⟩
def docs : Promise.Cover :=
  ⟨{bank with scope:=.specified 7,totalPaymentLimit:=some 10},
    .document 11,[debt],[11],⟨1,1⟩,0⟩
def act (n : Nat) : Wire :=
  ⟨docs,⟨⟨debt,⟨0,1⟩,some ⟨3,2⟩⟩,debt,1,10,.principal⟩,
   ⟨⟨3,1⟩,some 10,some 9⟩,⟨3,2⟩,⟨18,1⟩,⟨55,11,⟨7,1⟩,⟨100,2,1,.money 1,n⟩⟩⟩
def broad : Offer :=
  ⟨⟨0,true⟩,⟨1,true⟩,[(debt,.any)],.signed,.signed,false,⟨0,120,none⟩,true⟩
def delay := {broad with subject:=[(debt,.delay)]}
def overlapping := {broad with subject:=[(debt,.any),(debt,.delay),(debt,.missing)]}
def event : Redress.Fault.File :=
  ⟨Redress.Fault.Trials.info false,⟨debt,⟨9,0⟩,.missing⟩,⟨⟨9,0⟩,.yes⟩,
    none,⟨⟨⟨9,0⟩,.no⟩,⟨⟨9,0⟩,.no⟩⟩,[],some ⟨10,0⟩⟩
def market (n := 10) : Market := ⟨⟨9,7,3⟩,n,n,100000⟩
def paper : Forfeit.Law.File.Page :=
  ⟨.citation,⟨none,some broad,.established,⟨0,1⟩,none,1⟩,
    ⟨debt,(act 10).terms.due,[],[]⟩,⟨event,10,true⟩,(act 10).cut⟩

def summary (h : Wire) (a := broad) (xs : Earlier := []) (n := 10)
    (f := event) (p := Evidence.yes) :=
  (calculate h xs (.written a p) f (market n)).map fun (_,y) =>
    (y.share.right.successor.creditor,y.share.right.successor.debtor,
      y.share.right.successor.units,y.sale.toOld,y.sale.toNew,y.accrued)

theorem agreement :
    Forfeit.Law.File.Source.issue paper .agreement=some ⟨.contract,broad.tariff⟩ ∧
    read debt (.written broad .yes)=none ∧ run (act 10) (.written broad .yes) event (market 10)=[] ∧
    select debt (.written broad .yes)=some (some ⟨.contract,broad.tariff⟩) ∧
    summary (act 10)=[(2,0,10,0,10,1200)] ∧
    summary (act 6)=[(2,0,6,4,6,720)] ∧
    summary (act 6) delay=summary (act 6) ∧
    summary (act 6) overlapping=summary (act 6) ∧
    summary (act 6) {broad with subject:=[(debt,.missing)]}=summary (act 6) ∧
    summary (act 6) {broad with subject:=[(debt,.quality)]}=[] := by
  repeat' first | apply And.intro | rfl

def mismatch := {broad with subject:=[(debt,.any),({debt with source:=28},.delay)]}
theorem evidence :
    summary (act 10) mismatch=[] ∧
    summary (act 10) {broad with subject:=[({debt with key:=8},.any)]}=[] ∧
    summary (act 10) {broad with debtor:=⟨0,false⟩}=[] ∧
    summary (act 10) {broad with creditor:=⟨2,true⟩}=[] ∧
    summary (act 10) {broad with main:=.oral,form:=.oral}=[] ∧
    summary (act 10) broad [] 10 event .unknown=[] ∧
    summary (act 10) broad [] 10 {event with wrongful:=⟨⟨9,0⟩,.unknown⟩}=[] ∧
    summary (act 10) broad [] 10 {event with breach:={event.breach with event:=⟨7,1⟩}}=[] := by
  repeat' first | apply And.intro | rfl

def smaller (n : Nat) := {act n with debt:={(act n).debt with due:=9}}
def before : Item Delivery := ⟨54,11,⟨2,1⟩,⟨7,0,1,.money 1,1⟩⟩
theorem remaining :
    fromWire (smaller 9) (.written delay .yes)=none ∧
    summary (smaller 9) broad [] 9=[] ∧
    summary (smaller 9) broad [before] 9=[(2,0,9,0,9,1080)] ∧
    summary (smaller 6) broad [before] 9=[(2,0,6,3,6,720)] ∧
    summary (smaller 6) broad [{before with time:=⟨3,2⟩}] 9=[] ∧
    summary (smaller 6) broad [{before with what:={before.what with giver:=2}}] 9=[] ∧
    summary (smaller 6) broad [before,before] 9=[] ∧
    summary (smaller 6) broad [before] 9
      {event with breach:={event.breach with debt:={debt with units:=9}}}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.HistoryBenefits.Delay.Tests
