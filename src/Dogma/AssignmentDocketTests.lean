import Dogma.AssignmentPossible
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession

namespace Sample
open Trials Forms

def observe (f : File) (cut := 20) (v : Policy := {}) (c : CheckList := {})
    (n : Item Statement := statement 40) :=
  (book v c f n (day 20) (day cut)).map fun y =>
    y.map fun x => (x.1.atDate.day,x.1.prior.b.units,x.2.left,x.2.counter,x.2.net,x.2.cash)
def onDay (d : Nat) :=
  {prepay with price:={prepay.price with event:={prepay.price.event with known:=some (day d)}}}
def actual := (6,30,20,10,40,10)
def missing := {prepay with price:={prepay.price with event:={prepay.price.event with known:=none}}}

theorem known :
    observe (onDay 20) 8 = .error .later ∧ observe (onDay 21) 8 = .error .later ∧
    observe (onDay 20) 20 = .ok (some actual) ∧
    observe (onDay 21) 20 = .error .notConfirmed ∧
    observe missing 20 = .error .notConfirmed ∧
    observe (onDay 5) 22 = .error .notConfirmed ∧
    observe (onDay 21) 21 = .ok (some actual) ∧ observe (onDay 21) 22 = .ok (some actual) ∧
    ask {} {} (onDay 21) (day 20) (day 22) = .ok .yes ∧
    ask {} {} (onDay 21) (day 20) (day 20) = .error .notConfirmed := by
  repeat' first | apply And.intro | rfl

def quantity (n : Nat) := {Forms.file 9 9 9 n 10 with mayPay:=true}
def release (v d : Nat) : CheckList :=
  {ban:=true, votes:={byLaw:=true, approvals:=[⟨prepay.price.event.move,v,day d,false⟩]}}
def survives : Policy := {approach:=.moneySurvives}

theorem amount :
    observe (quantity 90) = .ok (some (6,0,50,10,40,10)) ∧
    observe (quantity 91) = .error .requiresDecision ∧
    observe (quantity 91) 20 survives = .error .requiresDecision ∧
    observe (quantity 0) = .error .requiresDecision ∧
    observe prepay 20 {} {votes:={cashPartBan:=true}} = .error .requiresDecision ∧
    observe (quantity 90) 20 {} {votes:={cashPartBan:=true}} = .ok (some (6,0,50,10,40,10)) ∧
    observe prepay 20 {} (release 10 6) = .ok (some actual) ∧
    observe prepay 20 {} (release 10 7) = .error .requiresDecision ∧
    observe prepay 20 survives (release 11 6) = .error .requiresDecision ∧
    observe prepay 20 {} {ban:=true} = .error .requiresDecision ∧
    observe prepay 20 survives {ban:=true} = .ok (some actual) ∧
    observe prepay 20 survives {votes:={ban:=true}} = .error .requiresDecision ∧
    observe {prepay with price:={prepay.price with permitted:=false}} = .error .inconsistent := by
  repeat' first | apply And.intro | rfl

def mailed (sent : Nat) := {statement 40 with time:=day sent}
def strict : Policy := {clock:=.sent}
def other := Check.other (.inheritance 30 true)
def similar : Policy := {scope:=.analogous}
theorem clocks :
    observe prepay 20 {} {} (mailed 7) = .ok (some actual) ∧
    observe prepay 20 strict {} (mailed 7) = .ok none ∧
    observe prepay 20 strict {} (mailed 9) = .ok (some actual) ∧
    observe prepay 20 {} {} (mailed 5) = .ok none ∧
    observe prepay 20 {} {} (mailed 21) = .ok none ∧
    observe prepay 20 {} {} (statement 40 20) = .ok none ∧
    observe prepay 20 {} {} (statement 40 30 19) = .ok none ∧
    ask strict {} prepay (day 20) (day 20) = .ok .yes ∧
    ask {} {} deal (day 20) (day 20) = .ok .no ∧
    ask {} {} (alternative [] false) (day 20) (day 20) = .ok .unknown ∧
    ask {} {} (Forms.file 9 10 9 60 10) (day 20) (day 20) = .ok .conflict := by
  repeat' first | apply And.intro | rfl

end Sample
end Dogma.Offset.Triangle.ByAssignment.Current
