import Dogma.DeliveryProof
set_option autoImplicit false
namespace Dogma.Redress.Actors.Dated

theorem originalDebt (c e i j a l z p r b y)
    (h : costOf c i a l p=some b) (k : costOf e j a z r=some y) :
    c.frame.principal=e.frame.principal :=
  ((supported ..).mp h).1.2.symm.trans ((supported ..).mp k).1.2

def purported (c : Defects.Case) (v : Item Delivery) :=
  {c with delivered:=false, frame:={c.frame with
    proposal:={v with what:={v.what with giver:=c.frame.proposal.what.giver}}}}



theorem noImaginaryDelivery (c v e l a p) :
    costOf (purported c v) (.omission e) a l p=
      costOf {c with delivered:=false} (.omission e) a l p := by
  rfl

def numbered (n : Key) := purported failure {failure.frame.proposal with uid:=n}
def confused :=
  {failure with frame:={failure.frame with directions:=failure.frame.directions++failure.frame.directions}}
def replaceDebtor (d : Person) :=
  let r := Defects.work.frame
  let u := Actor.instruction true false
  {Defects.work with frame:={r with
    principal:={r.principal with debtor:=d}
    directions:=[{u with what:={u.what with giver:=d}}]}}

def literal (d source : Person) :=
  let z := replaceDebtor d
  (costOf z (.quality .literal) (proof (replaceDebtor source) (.quality .literal) 30)
    {(harm z) with responsibleFor:=d} 30).map Bond.units

theorem result :
    recovered (numbered 6) subject 10 (proof failure subject 10)=some 40 ∧
    recovered (numbered 0) subject 10 (proof failure subject 10)=some 40 ∧
    recovered confused subject 10 (proof failure subject 10)=none ∧
    recovered Actor.Trials.lost (.quality .literal) 30
      (proof Actor.Trials.lost (.quality .literal) 30)=none ∧
    literal 10 10=some 40 ∧ literal 11 10=none ∧
    literal 10 11=none ∧ literal 11 11=some 40 := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors.Dated
