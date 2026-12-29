import Dogma.ImpedimentLoading
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Impediment.Price.Loading.Tests
open Impediment.Trials (picture loader deal lost cash t)
open OffsetPrice.Tests (one harm)
def point : Docket := ⟨deal 9,lost,loader,picture,5,⟨15,1⟩,⟨⟨16,1⟩,.yes⟩,t⟩
def file := {point with contract:=one 12 5}
def agent (v : Evidence) :=
  {loader with representative:={loader.representative with notResponsible:=⟨⟨16,0⟩,v⟩}}
def check (f : Docket) := decision .loading f

theorem distinction :
    check point=some 9 ∧
    decision .accepting point=some 0 ∧
    decision .accepting {point with act:={loader with empoweredToAccept:=true}}=some 9 ∧
    check {point with act:=agent .yes}=none ∧ check {point with act:=agent .unknown}=none ∧
    check {point with finding:=⟨⟨16,1⟩,.no⟩}=some 0 ∧
    check {point with finding:=⟨⟨16,1⟩,.unknown⟩}=none ∧
    check {point with finding:=⟨⟨16,1⟩,.conflict⟩}=none ∧
    check {point with finding:=⟨⟨15,0⟩,.yes⟩}=none ∧
    check {point with seen:=⟨16,0⟩}=none ∧
    check {point with helper:=6}=none ∧ check {point with instructed:=lost.when}=none ∧
    check {point with duty:={picture with object:=.thing 82}}=none ∧
    check {point with act:={loader with caused:=false}}=some 0 ∧
    check {point with contract:={deal 9 with paid:=[{cash 9 with time:=lost.when}]}}=none := by
  repeat' first | apply And.intro | rfl

theorem joint :
    Loading.compare .loading file harm 0=some (12,13) ∧
    Loading.compare .loading file harm 7=some (12,6) ∧
    Loading.compare .loading file harm 12=some (12,1) ∧
    Loading.compare .loading file harm 13=none ∧
    Loading.compare .accepting file harm 7=none ∧
    Loading.compare .loading {file with act:=agent .yes} harm 7=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.Price.Loading.Tests
