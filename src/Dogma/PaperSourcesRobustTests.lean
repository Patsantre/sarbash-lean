import Dogma.PaperSourcesReport
import Dogma.PaperSourcesTests
set_option autoImplicit false
namespace Dogma.Personal.Papers.Listing.Sources.Robust.Examples
open Transfer Exceptions
open Transfer.Collateral (Case)
def atPay : Moment := ⟨5,1⟩
def money : Fund :=
  let x := credit 60
  {x with move:={x.move with date:=atPay},paid:={x.paid with delivery:={x.paid.delivery with time:=atPay}}}
def file (xs : List Clause) (r : Exceptions.Reading := .literal) : Case :=
  ⟨r,money,⟨100,0,0,0,0⟩,⟨60,0,0,0,0⟩,xs,⟨6,2⟩⟩
def main (i : Key) : Sheet := ⟨i,1,loan 7 100,.main⟩
def docs : File := ⟨[main 10,main 11],.yes⟩
def proof : Visit := ⟨31,11,⟨5,2⟩,⟨1,2,100,5,main 10⟩⟩
def statute := {pd .documents with source:=.statute}
def possible := {pd .documents with source:=.relations 0 2,effective:=.unknown}
def story := file [statute,possible]
def run (b : Case) (es : List Visit := []) := (read .withActs b .quotation docs es).map Prod.snd
def right60 : Result := ⟨40,{loan 7 60 with creditor:=2},⟨⟨1,0⟩,some 10,some 9⟩,atPay⟩

theorem law :
    report .withActs story .quotation docs []=some (right60,.openFacts) ∧
    read .withActs story .quotation docs []=some (right60,.changed) ∧
    run story [proof]=some .changed ∧
    run (file [possible])=some .openFacts ∧
    run (file [statute,{possible with suppress:=false}])=some .openFacts ∧
    run (file [statute,{possible with effective:=.conflict}])=some .openFacts ∧
    run (file [statute,{possible with question:=.title}])=none := by
  repeat' first | apply And.intro | rfl

theorem everyone (es : List Visit) (w : Choice) :
    report .withActs (close w story) .quotation docs es=some (right60,.changed) := by
  apply (change_iff ..).mp _ w
  rfl

theorem origins :
    run (file [kp .documents]) [proof]=some (.remaining [main 11]) ∧
    run (file [kp .documents] .exposition) [proof]=some .changed ∧
    run (file [pd .documents]) [proof]=some .changed ∧
    run (file [pd .documents] .exposition) [proof]=some (.remaining [main 11]) ∧
    run (file [possible] .exposition) [proof]=some (.remaining [main 11]) ∧
    run (file [{possible with suppress:=false}])=some (.remaining [main 10,main 11]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Papers.Listing.Sources.Robust.Examples
