import Dogma.PromiseMarkedCase
import Dogma.PromiseRoutedTests
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 18000
namespace Dogma.Personal.Routes.Choice.Path.Marked.Tests
open Tape
open Choice.Tests (fact)
open Path.Cases (noRule)
open Obligations.Surety (Component)
def file (c : Component) := {fact with
  debt:={fact.debt with due:=9,component:=c}, prior:=none, means:=none}
def note (i : Nat) (a : Action) (c:=Component.interest) : Item Note :=
  ⟨i+20,17,⟨6,i⟩,⟨c,a⟩⟩
def d (n : Nat) : Writ := ⟨1,2,7,1,n⟩
def p (n : Nat) : Writ := ⟨1,3,100,1,n⟩
def paid (n : Nat) : Delivery := ⟨7,2,1,.money 1,n⟩
def surety (n : Nat) : Delivery := ⟨100,3,1,.money 1,n⟩
def run (es : List (Item Note)) (k:=file .interest) (c:=noRule) (t:=Moment.mk 6 10) (a:=Evidence.no) :=
  byPact c k .uncovered a t es
def yes (a:=9) (b:=9) (u:=0) (v:=0) :=
  some [Outcome.mk .regular (some 9) (some ⟨⟨a,b⟩,u,v⟩)]
def no := some [Outcome.mk .regular (some 9) none]
def both := note 6 (.together (d 9) (p 9))
def service :=
  let x := file .damages
  let b := {x.debt.principal with object:=.work 12,units:=1}
  {x with debt:={x.debt with principal:=b,file:={x.debt.file with debt:=b}}}

theorem claims :
    run [both]=yes ∧
    run [note 6 (.together (d 9) (p 9)) .principal] (file .principal)=yes ∧
    run [note 6 (.askMain (d 9)),note 7 (.askBail (p 9))]=yes ∧
    run [note 6 (.askBail (p 9)),note 7 (.askMain (d 9))]=yes ∧
    run [note 6 (.together (d 4) (p 5))]=yes ∧
    run [note 6 (.together (d 9) (p 10))]=no ∧
    run [note 6 (.together (d 9) (p 9)) .damages,
         note 7 (.onMain (paid 4)) .damages] service=yes 5 ∧
    run [both] (file .interest) noRule ⟨6,8⟩ .unknown=
      some [⟨.regular,some 9,some ⟨⟨9,9⟩,0,0⟩⟩,⟨.statute,some 0,none⟩] := by
  repeat' first | apply And.intro | rfl

def a := note 7 (.onMain (paid 4))
def b := note 8 (.onBail (surety 5))
theorem payments :
    run [both,a,b]=yes 0 4 ∧
    run [both,a,b,note 9 (.onBail (surety 1))]=yes 0 4 0 1 ∧
    run [both,a,b,note 9 (.askBail (p 1))]=no ∧
    run [both,a,b,note 9 (.askMain (d 1))]=no ∧
    run [both,a,b] (file .interest) noRule ⟨6,7⟩=yes 5 ∧
    run [both,note 7 (.onMain (paid 4)) .principal]=no ∧
    run [note 6 (.askBail (p 1)) .principal]=no ∧
    run [both,a,{b with uid:=a.uid}]=no ∧
    run [both,note 7 (.onBail {surety 5 with forKey:=7})]=no ∧
    run [both,note 7 (.onBail {surety 5 with giver:=2})]=no ∧
    run [both,note 7 (.onMain {paid 4 with recipient:=2})]=no ∧
    run [note 6 (.askMain {d 9 with currency:=2})]=no ∧
    run [note 6 (.onMain {paid 4 with object:=.work 12}) .damages] service=no ∧
    run [{both with uid:=Secondary.Trials.call.uid}] {file .interest with prior:=fact.prior}=no := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.Choice.Path.Marked.Tests
