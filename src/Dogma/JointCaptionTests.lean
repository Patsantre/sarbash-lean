import Dogma.JointCaptionProof
import Dogma.JointPrincipalTests

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.Cases
open Tests
open Obligations.Surety (Component)

def loss : File := {standard full with component:=.damages}
def onlyLoss : File :=
  {loss with cover:={loss.cover with guaranty:={loss.cover.guaranty with
    covers:=fun k => k == .principal || k == .damages}}}
def exceptLoss : File :=
  {loss with cover:={loss.cover with guaranty:={loss.cover.guaranty with
    covers:=fun k => k != .damages}}}
def cash (xs : List Row) (f:=onlyLoss) :=
  evaluate f cut (named .damages xs)
def leftD := atPos 6 (askD ⟨3,0⟩)
def rightP := atPos 7 (join ⟨0,1⟩ ⟨0,6⟩)
def a := atPos 8 (payD 81 ⟨3,1⟩)
def b := atPos 9 (payP 82 ⟨0,6⟩)
def moves := [leftD,rightP,a,b]
def summary (xs : List Row) :=
  (cash xs).map fun z =>
    ((left z).capital,(left z).interest,(extra z .debtor).total,(extra z .surety).total)

theorem both :
    (onlyLoss.cover.guaranty.covers .interest) = false ∧
    cash [leftD,rightP] = JointPrincipal.Tests.fresh ∧
    cash [atPos 6 (join bill bill)] = JointPrincipal.Tests.fresh ∧
    cash [atPos 6 (askP bill),atPos 7 (askD bill)] = JointPrincipal.Tests.fresh ∧
    cash [atPos 6 (askD bill),atPos 7 (askP bill)] = JointPrincipal.Tests.fresh ∧
    cash [atPos 6 (join ⟨3,1⟩ ⟨0,6⟩)] = JointPrincipal.Tests.fresh ∧
    summary [leftD,rightP,a] = some (0,6,0,0) ∧
    summary moves = some (0,0,0,0) ∧
    summary (moves++[atPos 10 (askD ⟨0,1⟩)]) = none := by
  repeat' first | apply And.intro | rfl

def misdirected := atPos 8 (payD 81 ⟨4,0⟩)
theorem excess :
    summary [leftD,rightP,misdirected,b] = some (0,1,1,0) ∧
    summary [leftD,rightP,misdirected,b,atPos 10 (askP ⟨0,1⟩)] = some (0,1,1,0) ∧
    summary [leftD,rightP,misdirected,b,atPos 10 (askP ⟨1,0⟩)] = none ∧
    summary (moves++[atPos 10 (payP 83 ⟨0,1⟩)]) = some (0,0,0,1) ∧
    summary (moves++[atPos 10 (payP 82 ⟨0,1⟩)]) = none := by
  repeat' first | apply And.intro | rfl

theorem coverage :
    cash moves exceptLoss = none ∧
    cash moves {loss with cover:=(cap 9).cover} = none ∧
    cash moves {loss with cover:=(cap 10).cover} = cash moves ∧
    evaluate loss cut (named .principal moves) = none ∧
    evaluate {loss with component:=.principal} cut (named .principal moves) = none ∧
    evaluate loss cut [⟨.damages,leftD⟩,⟨.interest,rightP⟩] = none ∧
    evaluate loss ⟨6,6⟩ [⟨.damages,leftD⟩,⟨.interest,rightP⟩] = JointPrincipal.Tests.fresh ∧
    evaluate {loss with component:=.penalty} cut (named .penalty moves) = cash moves ∧
    evaluate {loss with component:=.courtCosts} cut (named .courtCosts moves) = cash moves := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Routes.JointPrincipal.Caption.Cases
