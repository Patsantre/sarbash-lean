import Dogma.CareStandard
import Dogma.FaultTrials
set_option autoImplicit false
namespace Dogma.Redress.Fault.Conduct.Tests
open Trials (day breach)

def check : Need := ⟨1,.attention,day 2⟩
def dispatch : Need := ⟨2,.step,day 3⟩
def spare : Need := ⟨3,.step,day 3⟩
def agreement : Extra :=
  ⟨.pact 49 2 3,Cases.part,10,day 1,none,.yes,[spare]⟩
def usual : Setting := ⟨breach,10,[check,dispatch],none⟩
def active (a : Extra) := {usual with extra:=some a}
def flags (a : Extra) := (alternatives (active a)).map Prod.fst

theorem care :
    alternatives usual=[(false,[check,dispatch])] ∧
    alternatives (active agreement)=[(true,[check,dispatch,spare])] ∧
    flags {agreement with origin:=.law 17}=[true] ∧
    flags {agreement with origin:=.wish 3}=[false] ∧
    flags {agreement with origin:=.pact 49 3 2}=[false] ∧
    flags {agreement with debt:={Cases.part with deal:=6}}=[false] ∧
    flags {agreement with debt:={Cases.part with source:=19}}=[false] ∧
    flags {agreement with context:=11}=[false] ∧
    flags {agreement with starts:=day 5}=[false] ∧
    flags {agreement with starts:=day 4}=[] ∧
    flags {agreement with starts:=day 3}=[true] ∧
    flags {agreement with ends:=some (day 4)}=[false] ∧
    flags {agreement with ends:=some (day 5)}=[true] := by
  repeat' first | apply And.intro | rfl

theorem alternativesOf :
    flags {agreement with inForce:=.unknown}=[false,true] ∧
    flags {agreement with inForce:=.no}=[false] ∧
    flags {agreement with inForce:=.conflict}=[] ∧
    flags {agreement with more:=[dispatch]}=[] ∧ flags {agreement with more:=[]}=[] ∧
    alternatives {usual with usual:=[dispatch]}=[] ∧
    alternatives {usual with usual:=[check]}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Fault.Conduct.Tests
