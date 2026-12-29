import Dogma.FormerRateTests


set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Tests
def rise := {last with version:={last.version with price:=⟨75,35,date.serial⟩}}
def ceiling := {loan with cap:=99}
def sources (e : Evidence) := [sign middle e 3 3,rise]
def read (e : Evidence) :=
  (assess ceiling (sources e)).map fun a =>
    (a.position.debt.price.total,a.position.basis.price.principal,a.position.basis.price.percent,a.payable)
theorem priceLaw :
    read .unknown=[(10125,100,0,9900),(10125,80,25,9900)] ∧
    read .yes=[(10125,80,25,9900)] ∧ read .no=[(10125,100,0,9900)] ∧
    read .conflict=[] ∧ certain ceiling (sources .unknown)=none ∧
    ask ceiling (sources .unknown) (fun a => a.payable==9900)=.yes ∧
    ask ceiling (sources .unknown) (fun a => a.position.basis.price.percent==0)=.unknown := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Amend.FormerRate.Tests
