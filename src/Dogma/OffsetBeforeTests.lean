import Dogma.OffsetBeforeFile
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Window.Probes
open Forms
def fileAt (born : Nat) :=
  {Forms.file 9 born 0 60 10 with recordedBirth:=some (day 1),mayPay:=true}
def bars (f : File) (xs : List Bar) : FileBars := ⟨f.price.initial.b,f.counter.b,.yes,xs⟩
def seen (f : File) (b : FileBars) (v : Cut.View) :=
  ((review f (day 20) b (statement 40) v).bind Except.toOption).bind fun z =>
    match z with | .posted _ k => some k.net | .denied | .prohibited => some 0 | _ => none
def grant (born : Nat) (xs : List Bar) (v := Cut.View.realBefore) :=
  seen (fileAt born) (bars (fileAt born) xs) v
def wall := Bar.mk ⟨8,3⟩ ⟨9,4⟩
def strip := Bar.mk ⟨9,2⟩ ⟨10,0⟩
def box := bars (fileAt 9) []

theorem overlap :
    grant 9 [wall,strip] = some 0 ∧ grant 9 [strip,wall] = some 0 ∧
    grant 9 [wall,{strip with untilAt:=⟨9,5⟩}] = some 40 ∧
    grant 9 [wall,{strip with since:=⟨9,5⟩}] = some 40 ∧
    grant 9 [wall,{strip with since:=⟨9,4⟩}] = some 0 ∧
    grant 9 [wall,strip] .words322 = some 40 ∧
    grant 11 [] = some 0 ∧ grant 11 [] .words322 = some 40 ∧
    grant 11 [] .list321 = some 40 := by
  repeat' first | apply And.intro | rfl
theorem gaps :
    review (fileAt 9) (day 20) {box with complete:=.unknown} (statement 40) .realBefore = none ∧
    seen (fileAt 9) {box with counter:={box.counter with key:=2}} .realBefore = none ∧
    seen {fileAt 9 with recordedBirth:=none} box .realBefore = none ∧
    seen {fileAt 9 with mail:=mail []} box .realBefore = none ∧
    seen {fileAt 9 with mayPay:=false} box .realBefore = some 0 ∧
    grant 9 [⟨day 8,day 7⟩] = none := by
  repeat' first | apply And.intro | rfl
def barUntil (endDay : Nat) : List Bar := [⟨⟨9,1⟩,day endDay⟩]
def classified (xs : List Bar) (a : Recall) (v := Cut.View.realBefore) :=
  let f := fileAt 9
  ((review f (day 20) (bars f xs) (statement 40) v a).bind Except.toOption).bind fun z =>
    match z with
    | .posted _ k => some k.net
    | .prohibited => some 0
    | _ => none

theorem threeMoments :
    classified (barUntil 21) .someEarlier = some 0 ∧
    classified (barUntil 21) .alsoAtNotice = some 0 ∧
    classified (barUntil 21) .someEarlier .words322 = some 0 ∧
    classified (barUntil 21) .alsoAtNotice .list321 = some 0 ∧
    classified (barUntil 20) .someEarlier = some 40 ∧
    classified (barUntil 20) .alsoAtNotice = some 0 ∧
    classified (barUntil 11) .someEarlier = some 40 ∧
    classified (barUntil 11) .alsoAtNotice = some 0 ∧
    classified (barUntil 11) .alsoAtNotice .words322 = some 40 ∧
    classified (barUntil 10) .someEarlier = some 40 ∧
    classified (barUntil 10) .alsoAtNotice = some 40 ∧
    classified [⟨day 20,day 21⟩] .someEarlier = some 0 ∧
    classified [⟨⟨20,1⟩,day 21⟩] .alsoAtNotice = some 40 := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.ByAssignment.Current.Window.Probes
