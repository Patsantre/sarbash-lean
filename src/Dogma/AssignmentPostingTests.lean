import Dogma.AssignmentPosting
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession
namespace Sample
open Trials Forms

def reference (k : Key) :=
  {named prepay with opposite:={(named prepay).opposite with key:=k}}

def held (v : Policy) (f : File) (r : Liability) (xs : List Key) :=
  exposure v {} f (day 20) (day 20) r (xs.map reference) true

theorem grounds :
    observe other = .error .otherBasis ∧
    ask similar {} other (day 20) (day 20) = .ok .yes ∧
    observe other 20 similar = .ok (some (6,0,50,10,40,10)) ∧
    held similar other .general [] = .error .otherBasis ∧
    held {} prepay .general [9] = .ok .yes ∧
    held {} prepay .accepted [9] = .ok .no ∧
    held {} prepay .accepted [8] = .ok .yes := by
  repeat' first | apply And.intro | rfl

def differentDeal :=
  {prepay with counter:={prepay.counter with b:={prepay.counter.b with deal:=19}}}

def fullRights (f : File) : Accepted := ⟨f.price.event.move,f.price.initial.b,f.counter.b⟩
def acceptedBy (f : File) (a : Accepted) :=
  exposure {} {} f (day 20) (day 20) .accepted [a] true

theorem originalFaces :
    acceptedBy prepay (fullRights prepay)=.ok .no ∧
    acceptedBy prepay (named prepay)=.ok .no ∧
    acceptedBy prepay (fullRights differentDeal)=.ok .yes ∧
    acceptedBy differentDeal (fullRights prepay)=.ok .yes ∧
    acceptedBy {prepay with counter:={prepay.counter with b:={prepay.counter.b with units:=30}}}
      (fullRights prepay)=.ok .no := by
  repeat' first | apply And.intro | rfl

theorem selected :
    held {} differentDeal .accepted [9]=.ok .yes ∧
    exposure {} {} differentDeal (day 20) (day 20) .accepted [named differentDeal] true=.ok .no ∧
    exposure {} {} prepay (day 20) (day 20) .accepted [named differentDeal] true=.ok .yes ∧
    held {} {prepay with counter:={prepay.counter with b:={prepay.counter.b with units:=30}}}
      .accepted [9]=.ok .no := by
  repeat' first | apply And.intro | rfl

end Sample
namespace Verified

namespace Trial
open Forms Trials Sample

def goods (a b : Dogma.Object) (g h : Bool) (q:=100) : File :=
  let p := Forms.file 5 5 5 q 0
  let x := p.price.initial
  let y := p.counter
  {p with price:={p.price with initial:={x with b:={x.b with object:=a}}},
          counter:={y with b:={y.b with object:=b},fungible:=h},genericThing:=g,mayPay:=true}
def grain := goods (.thing 1) (.thing 1) true true
def grainPart := goods (.thing 1) (.thing 1) true true 60
def allowed : CheckList := {votes:={divisible:=true}}

theorem sort :
    observe grain=.ok (some (6,0,60,10,40,0)) ∧
    observe {grain with genericThing:=false}=.ok none ∧
    observe (goods (.thing 1) (.thing 1) true false)=.ok none ∧
    observe (goods (.thing 1) (.thing 2) true true)=.ok none ∧
    observe (goods (.help 1) (.help 1) true true)=.ok none ∧
    observe (goods (.service 1) (.service 1) true true)=.ok none ∧
    observe (goods (.work 1) (.work 1) true true)=.ok none ∧
    observe grainPart=.error .requiresDecision ∧
    observe grainPart 20 {} allowed=.ok (some (6,40,20,10,40,0)) ∧
    observe prepay=.ok (some actual) := by
  repeat' first | apply And.intro | rfl

def limited (q : Nat) (who:=10) : Controls :=
  {checks:=release 10 6,limits:=[(⟨prepay.price.event.move,who,day 6,false⟩,q)]}
def decideAt (f : File) (n:=statement 40) (r : Controls := {}) (v : Policy := {}) :=
  report v r f n (day 20) (day 20)
def net (f : File) (n:=statement 40) (r : Controls := {}) (v : Policy := {}) :=
  (decideAt f n r v).map fun
  | .posted _ z => z.net
  | _ => 0

def two := {limited 60 with limits:=(limited 60).limits++(limited 59).limits}
def forged := {prepay with price:={prepay.price with wire:=some {wire 10 with uid:=31}}}
theorem votes :
    net prepay (statement 40) (limited 60)=.ok 40 ∧
    net prepay (statement 40) (limited 59)=.error .requiresDecision ∧
    net prepay (statement 40) (limited 59 11)=.ok 40 ∧
    net prepay (statement 40) two=.error .requiresDecision ∧
    net (quantity 61) (statement 40) (limited 60)=.error .requiresDecision ∧
    net (quantity 1) (statement 40) (limited 60)=.ok 1 ∧
    net grain=.ok 40 ∧
    decideAt prepay {statement 40 with uid:=17}=.ok .collision ∧
    decideAt prepay {statement 40 with uid:=31}=.ok .collision ∧
    decideAt forged=.ok .collision ∧
    net prepay=.ok 40 := by
  repeat' first | apply And.intro | rfl

def deferred := {Forms.file 5 5 9 60 10 with mayPay:=true}
theorem reasons :
    net deferred (mailed 7) {} strict=.ok 40 ∧
    decideAt deferred (mailed 7) {atDispatch:=true} strict=.ok .early ∧
    net deferred (mailed 9) {atDispatch:=true} strict=.ok 40 ∧
    decideAt (alternative [] false)=.ok .unknown ∧
    decideAt (Forms.file 9 10 9 60 10)=.ok .conflict ∧
    decideAt deal=.ok .denied ∧
    decideAt prepay (statement 40 20)=.ok .denied ∧
    decideAt missing=.error .notConfirmed := by
  repeat' first | apply And.intro | rfl

def cap (q : Nat) (party := 10) (debt := 7) : Controls :=
  {vetoes:=[⟨some party,some debt,q⟩]}
def atRisk (f : File) (r : Controls) (variant := Liability.general) (ok := true) :=
  exposure {} r f (day 20) (day 20) variant [reference 9] ok

theorem limits :
    net prepay (statement 3) (cap 3)=.ok 3 ∧
    decideAt prepay (statement 4) (cap 3)=.ok .prohibited ∧
    decideAt prepay (statement 4) (cap 3 10 9)=.ok .prohibited ∧
    net prepay (statement 4) (cap 3 10 11)=.ok 4 ∧
    net prepay (statement 4) (cap 3 11)=.ok 4 ∧
    net prepay (statement 3) (cap 0)=.ok 0 ∧
    atRisk prepay (cap 3)=.ok .yes ∧
    atRisk prepay (cap 1)=.ok .yes ∧
    atRisk prepay (cap 0)=.ok .no ∧
    atRisk prepay (cap 0 11)=.ok .yes ∧
    atRisk prepay (cap 3) .accepted=.ok .no ∧
    atRisk prepay (cap 3) .accepted false=.ok .yes := by
  repeat' first | apply And.intro | rfl

theorem singleTitle :
    atRisk forged {}=.error .inconsistent ∧
    atRisk prepay (limited 59)=.error .requiresDecision ∧
    atRisk prepay (limited 60)=.ok .yes ∧
    atRisk prepay {limited 60 with vetoes:=[{}]}=.ok .no ∧
    atRisk prepay {limited 59 with vetoes:=[{}]}=.error .requiresDecision ∧
    atRisk prepay {}=.ok .yes ∧ atRisk missing {}=.error .notConfirmed := by
  repeat' first | apply And.intro | rfl

def uncertain (x : Evidence) := {prepay with available:=x}
def charged (uid : Key) :=
  ByAssignment.Check.other (.expense (.surety Forms.initial.b 30) ⟨31,⟨uid,17,day 6,⟨7,30,20,.money 1,60⟩⟩,60⟩)

theorem carried :
    atRisk (uncertain .unknown) (cap 3) .accepted=.ok .no ∧
    atRisk (uncertain .yes) (cap 3) .accepted=.ok .no ∧
    atRisk (uncertain .no) (cap 3) .accepted=.ok .no ∧
    atRisk (uncertain .unknown) (cap 3) .accepted false=.ok .unknown ∧
    atRisk (uncertain .unknown) (cap 3) .general=.ok .unknown ∧
    atRisk (uncertain .unknown) (cap 0) .general=.ok .no ∧
    atRisk (uncertain .conflict) (cap 3) .accepted=.ok .conflict ∧
    atRisk (uncertain .conflict) (cap 0) .accepted=.ok .conflict ∧
    held {} (uncertain .unknown) .accepted [8]=.ok .unknown ∧
    atRisk missing (cap 3) .accepted=.error .notConfirmed := by
  repeat' first | apply And.intro | rfl

theorem actualCost :
    decideAt (charged 17) (statement 40) {} similar=.ok .collision ∧
    decideAt (charged 31) (statement 40) {} similar=.ok .collision ∧
    decideAt (charged 38) (statement 40) {} similar=.ok .collision ∧
    net (charged 39) (statement 40) {} similar=.ok 40 ∧
    net (charged 38) {statement 40 with uid:=39} {} similar=.ok 40 ∧
    atRisk (charged 39) {}=.error .otherBasis := by
  repeat' first | apply And.intro | rfl

end Trial

end Verified
end Dogma.Offset.Triangle.ByAssignment.Current
