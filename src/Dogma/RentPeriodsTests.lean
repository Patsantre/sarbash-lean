import Dogma.RentPeriods

set_option autoImplicit false
namespace Dogma.EndScope.Months.Tests

def jan : Row := ⟨1,20⟩
def feb : Row := ⟨2,50⟩
def mar : Row := ⟨3,30⟩
def year := [jan,feb,mar]
def monthly := contract 7 100 true
def t : Moment := ⟨12,0⟩
def basis := authority monthly .mutual .agreement
def release := event monthly .mutual
def document (ids : List Nat) : Finding := ⟨monthly.bond,year,basis,release,ids⟩
def check (d : Finding) := result .express monthly year d release t
def byMonth (ids : List Nat) := check (document ids)
def two := document [1,3]

theorem different :
    byMonth [1,3]=some ([jan,mar],[feb]) ∧
    byMonth [2]=some ([feb],[jan,mar]) ∧
    total [jan,mar]=50 ∧ total [feb]=50 ∧
    byMonth [1,3,1]=some ([jan,mar],[feb]) ∧
    byMonth [1,2,3]=some (year,[]) ∧
    byMonth [1,4]=none ∧ byMonth []=none ∧
    result .express {monthly with divisibleAct:=false} year two release t=none ∧
    result .express {monthly with divisibleAct:=false} year (document [1,2,3]) release t=
      some (year,[]) := by
  repeat' first | apply And.intro | rfl

theorem sameAmount :
    check {two with bond:={monthly.bond with source:=99}}=none ∧
    check {two with bond:={monthly.bond with debtor:=30}}=none ∧
    check {two with schedule:=[⟨1,30⟩,feb,⟨3,20⟩]}=none ∧
    check {two with cause:={basis with valid:=false}}=none ∧
    check {two with cause:={basis with limitedTo:=some 3}}=none ∧
    check {two with happened:={release with occurred:=⟨11,4⟩}}=none ∧
    result .express monthly year two release ⟨11,4⟩=none ∧
    result .express monthly [jan,feb,⟨1,30⟩]
      {two with schedule:=[jan,feb,⟨1,30⟩],names:=[1]} release t=none := by
  repeat' first | apply And.intro | rfl

def forAct (g : Unilateral.Ground) (v : Reading) :=
  let e := {event monthly .request with acceptedByOther:=false}
  let d := {two with cause:=authority monthly .request g,happened:=e}
  result v monthly year d e t

theorem sources :
    check {two with cause:={basis with instrument:=.regulation}}=some ([jan,mar],[feb]) ∧
    forAct .code .express=some ([jan,mar],[feb]) ∧
    forAct .statute .express=some ([jan,mar],[feb]) ∧
    forAct .agreement .express=some ([jan,mar],[feb]) ∧
    forAct .regulation .express=none ∧
    forAct .regulation .referral=some ([jan,mar],[feb]) := by
  repeat' first | apply And.intro | rfl

end Dogma.EndScope.Months.Tests
