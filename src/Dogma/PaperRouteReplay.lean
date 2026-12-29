import Dogma.PaperRoute
import Dogma.PaperCureBook



set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace Dogma.Personal.PaperRoute.Replay
open LaterPapers PaperCure PaperCure.Tests

def fitsWay (a : Term) (w : Way) :=
  byMethod (.agreed a) {hand last 48 (t 5 0) with way := w}


theorem b1213_twoWays (a : Term) :
    fitsWay a .courier = true → fitsWay a .registered = true → fitsWay a .personal = true := by
  intro c r
  rw [fitsWay,byMethod_iff] at c r ⊢
  intro seen w k
  have l : Way.courier = w := c seen w k
  have v : Way.registered = w := r seen w k
  cases l.trans v.symm

theorem perReceipt (x : LaterPapers.Input) (d : LaterPapers.Duty) (h : arise x.b = some d) :
    d.right.successor.units ≤ x.b.payment.paid.delivery.what.units := by
  rw [(LaterPapers.payment _ _ h).2.2.1]
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_,_,cash,_⟩,_⟩ := (arise_iff ..).mp h
  exact cash.2.2.2.2.2.2.2.2


theorem b1214_bound (x : LaterPapers.Input) (d : LaterPapers.Duty) (h : arise x.b = some d)
    (one : x.b.payment.paid.delivery.what.units = 20 ∨
      x.b.payment.paid.delivery.what.units = 80) :
    d.right.successor.units < 100 := by
  have cap := perReceipt x d h
  omega

def full : LaterPapers.Input :=
  {base with b := {base.b with payment := Transfer.credit 100,paid := ⟨100,0,0,0,0⟩}}
def at52 : LaterPapers.Input :=
  {full with events := [hand first 47 (t 3 2),{hand last 48 (t 5 2) with way := .registered}]}
def fee : Episode := {expense with gross := 9,covered := 3}
def request (e : Episode) : Docket :=
  ⟨79,e,.original,some ⟨65,11,t 5 3,⟨79,100,5,2,1,4⟩⟩,none⟩



theorem joint16_changed :
    PaperCure.room at52 (request fee) narrow = some 4 ∧
    PaperCure.room at52 (request {fee with atTime := t 5 2}) narrow = some 0 ∧
    PaperCure.room at52 (request fee) history = some 4 ∧
    PaperCure.room at52 (request {fee with atTime := t 5 2}) history = some 4 ∧
    award at52 (request fee) narrow = some none := by
  repeat' first | apply And.intro | rfl

def receipt80 :=
  let f := Transfer.credit 80
  {f with
    alreadySpent := 20,move := {f.move with date := t 2 2},
    paid := {f.paid with delivery := {f.paid.delivery with uid := 6,time := t 2 2}}}
def next : LaterPapers.Input :=
  {base with b := {base.b with payment := receipt80,paid := ⟨80,0,0,0,0⟩}}

theorem singleLimits :
    (arise base.b).map (fun d => (d.receipt,d.right.successor.units)) = some (5,20) ∧
    (arise next.b).map (fun d => (d.receipt,d.right.successor.units)) = some (6,80) ∧
    PaperCure.room next (request fee) history = none ∧
    PaperCure.room next {request fee with request := some ⟨65,11,t 5 3,⟨79,100,6,2,1,4⟩⟩}
      history = some 4 := by
  repeat' first | apply And.intro | rfl



theorem loss62_changed :
    claim base {both with covered := 2} .unresolved =
      some (PaperCure.Tests.old [first,last],.withoutPact,5) ∧
    claim base {both with covered := 3} .unresolved =
      some (PaperCure.Tests.old [first,last],.withoutPact,4) ∧
    claim base {both with covered := 3,papers := [2,1]} .unresolved =
      some (PaperCure.Tests.old [first,last],.withoutPact,4) := by
  repeat' first | apply And.intro | rfl



def oldTerm : Term :=
  ⟨⟨100,(1,2),.separate 201,t 3 0,t 5 0,some 9,.yes⟩,some .courier⟩
def acts42 (w : Way) : LaterPapers.Input :=
  withTerm {base with events := [early,{hand last 42 (t 3 2) with way := w}]} oldTerm

theorem loss62_method :
    (claim (acts42 .courier) both .unresolved).map Prod.snd = some (.fixed 9,0) ∧
    (claim (acts42 .registered) both .unresolved).map Prod.snd = some (.fixed 9,9) ∧
    (claim (acts42 .personal) both .unresolved).map Prod.snd = some (.fixed 9,9) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.PaperRoute.Replay
