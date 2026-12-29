import Dogma.OtherRefundTable
import Dogma.SecondaryReviewFacts

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Dogma.RefundDoubt.Other
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)

namespace Tests
open Inbox.Bases.SecondLook.Trials (pay build debit demand packet askQ)

def quiet := packet []
def two (t : Repeat.Test) := askQ (test:=t) (ids:=[20,25])
def byK := two .unaware
def byL := two .literal
def openPos (j n : Nat) : Position := ⟨j,n,none,0,n,true,true⟩
def expected := [openPos 20 39,openPos 25 61]

def story (n := 9) (payer := 2) (mark := 11) (later := false)
    (told : Option Bool := some false) (knows : Option Bool := some false) :=
  build ([pay 10 2 1 100,pay 11 payer 1 9,pay 15 1 2 n,pay 20 4 1 39,pay 25 4 1 61] ++
    if later then [pay 40 2 4 17] else [])
    ([debit 15 mark .refund] ++ if later then [debit 40] else [])
    (if later then [demand 39] else []) (told:=told) (knows:=knows)

def basis (b : Option Bool) (i : Request) : Request :=
  let fs := i.base.facts
  {i with base:={i.base with facts:={fs with grounds:=fun j => if j = 11 then some ⟨1,0,{refund:=b,surety:=some true}⟩ else fs.grounds j}}}
def result (i : Request) (q := byL) := Other.check .separate i quiet q
def label (i : Request) := (frame .separate i quiet byL).map Frame.stamp

def split17 : List Position :=
  [⟨20,39,some .repeatRegress,17,22,false,true⟩,openPos 25 61]

def original := story (n:=9)
def absent := basis none original
def denied := basis (some false) original

theorem repeat3597 :
    (RefundDoubt.inspect .separate original quiet byL).cases.isEmpty=true ∧
    label original=some .certified ∧
    label absent=some (.conditional 15 .unknown) ∧
    label denied=some (.conditional 15 .excluded) ∧
    result original=some expected ∧ result absent=some expected ∧
    result denied=some expected ∧ result absent byK=some expected ∧
    result denied byK=some expected := by
  repeat' first | apply And.intro | rfl

theorem part :
    result (story (later:=true))=some split17 ∧
    result (basis none (story (later:=true))) byK=some split17 ∧
    result (basis (some false) (story (later:=true)))=some split17 ∧
    (report .separate absent quiet byK).2.1 =
      .error (.history (.primary (.recovery 15 (.condition .unknown)))) ∧
    (report .separate denied quiet byK).2.1 =
      .error (.history (.primary (.recovery 15 (.condition .excluded)))) := by
  repeat' first | apply And.intro | rfl

theorem limits :
    result (story (n:=10))=none ∧
    result (story (payer:=3))=none ∧
    result (story (mark:=20))=none ∧
    result (story (knows:=none)) byK=none ∧
    result (story (knows:=none) (later:=true)) byK=none ∧
    result (story (knows:=none)) byL=some expected := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.RefundDoubt.Other
