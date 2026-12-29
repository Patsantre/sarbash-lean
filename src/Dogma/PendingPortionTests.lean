import Dogma.PendingPortionLaw
import Dogma.FilingSeriesTests



set_option autoImplicit false
namespace Dogma.PendingPortion.Tests

open Optional Optional.Filing
open Optional.Time (Rule)
open Optional.Demand (Verdict Window early_window)
open Optional.Filing.Nominal.Presentation
open Nominal.Tests (same choose actor receipt give sent by20)
open Series.Examples (ask reply)

def terms := {by20 with sources := .paragraph}
def silent := {terms with provisions := []}
def file (b : Tender) (cut := 3) (p := terms) : File :=
  let f := sent same ⟨5,cut⟩ b
  {f with parts := p, i := {f.i with x := {f.i.x with
    terms := {f.i.a with deadline := ⟨5,3⟩}}}}

def left := give 40 20 none
def taken (pos : Nat) := give 40 20 (some {receipt 40 with time := ⟨5,pos⟩})
def right20 := ask 20
def accepted := reply right20
def pending := file left 2
def tie := file (taken 2) 2
def late := file (taken 3) 3

def full : Account := ⟨0,40,0⟩
def half : Account := ⟨20,20,0⟩
def done : Account := ⟨40,0,0⟩
def waiting : Report := ⟨1,.yes,false,full,.yes,false,some full⟩
def cameFirst : Report := ⟨1,.yes,true,half,.yes,false,some half⟩
def cameLast : Report := ⟨1,.yes,true,full,.yes,false,some half⟩

theorem witnesses (r : Rule) :
    PairOK pending left right20 ∧ PairOK tie (taken 2) right20 ∧
    PairOK late (taken 3) right20 ∧ Window r pending.i left.start ∧
    PairOK (file (taken 2) 2 silent) (taken 2) right20 ∧
    Taken tie (taken 2) ∧ Coincides (taken 2) right20 := by
  exact ⟨(fits_iff ..).mp rfl,(fits_iff ..).mp rfl,(fits_iff ..).mp rfl,
    early_window _ _ _ rfl,(fits_iff ..).mp rfl,(took_iff ..).mp rfl,⟨_,rfl,rfl⟩⟩


theorem queued (r : Rule) (u : Series.Unit) :
    Series.read u r pending left.start [] left = some ⟨0,.yes,false,some full⟩ ∧
    Series.read u r pending left.start [left] right20 = none ∧
    outcomes u r pending right20 = [waiting] ∧
    read .offerFirst u r pending left = none := by
  cases u <;> cases r <;> repeat' first | apply And.intro | rfl



theorem timeline (u : Series.Unit) :
    outcomes u .deadline (file (taken 1) 2) right20 = [cameFirst] ∧
    outcomes u .deadline tie right20 = [cameFirst,cameLast] ∧
    read .receiptFirst u .deadline tie right20 = some cameFirst ∧
    read .offerFirst u .deadline tie right20 = some cameLast ∧
    outcomes u .deadline late right20 = [cameLast] ∧
    Series.read u .deadline (file (taken 1) 2) left.start [taken 1] right20 =
      some cameFirst.line ∧
    Series.read u .deadline tie left.start [taken 2] right20 = none ∧
    Series.read u .deadline late left.start [taken 3] right20 = none := by
  cases u <;> repeat' first | apply And.intro | rfl

theorem actual :
    outcomes .original .deadline (file left) accepted =
      [⟨1,.yes,false,full,.yes,true,some half⟩] ∧
    outcomes .original .deadline late accepted =
      [⟨1,.yes,true,full,.yes,true,some done⟩] ∧
    outcomes .residual .deadline (file (taken 2)) accepted =
      [⟨1,.yes,true,half,.yes,true,some done⟩,⟨1,.yes,true,full,.yes,true,some done⟩] ∧
    Series.read .residual .deadline (file (taken 2)) left.start [taken 2] accepted = none := by
  repeat' first | apply And.intro | rfl

def voluntary := file (taken 2) 2 silent
def residual : Report := ⟨1,.no,true,half,.yes,false,some half⟩
def noGround : Report := ⟨1,.no,true,full,.no,false,some half⟩

theorem noPermission :
    outcomes .original .deadline voluntary right20 =
      [{residual with secondDuty := .no},noGround] ∧
    outcomes .residual .deadline voluntary right20 = [residual,noGround] ∧
    outcomes .residual .deadline (file left 2 silent) right20 =
      [⟨1,.no,false,full,.no,false,some full⟩] ∧
    outcomes .residual .deadline (file (taken 3) 3 silent) right20 = [noGround] ∧
    outcomes .residual .deadline (file (taken 3) 3 silent) accepted =
      [⟨1,.no,true,full,.no,true,some done⟩] ∧
    outcomes .residual .deadline voluntary (ask 19) =
      [{residual with secondDuty := .no},noGround] := by
  repeat' first | apply And.intro | rfl


theorem mixed :
    {noGround with secondDuty := .yes} ∉ outcomes .residual .deadline voluntary right20 ∧
    {residual with secondDuty := .no} ∉ outcomes .residual .deadline voluntary right20 ∧
    {waiting with balance := some done} ∉ outcomes .original .deadline pending right20 := by
  rw [noPermission.2.1,(queued .deadline .original).2.2.1]
  decide

def trial (f : File) (q : Tender) := read .offerFirst .original .deadline f q
def withClause (k : Instalments.Piece) :=
  file left 2 {terms with provisions := [k]}

theorem sources :
    trial (withClause ⟨.terms,71,some 5,some 20⟩) right20 = some waiting ∧
    trial (withClause ⟨.terms,72,some 5,some 20⟩) right20 =
      some {waiting with firstDuty := .no, secondDuty := .no} ∧
    trial (withClause ⟨.terms,71,some 6,some 20⟩) right20 =
      some {waiting with firstDuty := .no, secondDuty := .no} ∧
    trial (withClause ⟨.terms,71,some 5,some 19⟩) (ask 19) =
      some {waiting with firstDuty := .no} ∧
    trial pending (ask 19) = some {waiting with secondDuty := .no} ∧
    trial (withClause ⟨.usage,71,none,none⟩) right20 = some waiting ∧
    trial (withClause ⟨.act,71,none,none⟩) right20 =
      some {waiting with firstDuty := .no, secondDuty := .no} ∧
    trial (file left 2 {by20 with provisions := [⟨.act,71,none,none⟩]}) right20 =
      some waiting := by
  repeat' first | apply And.intro | rfl



def conflict : File :=
  let askMain : Step := ⟨17,63,⟨5,0⟩,⟨71,2,1,same.principal,none⟩⟩
  {pending with i := {pending.i with
    x := {pending.i.x with terms := {pending.i.a with deadline := ⟨4,0⟩}},
    h := {pending.i.h with demand := some askMain}}}

theorem startTime :
    trial conflict right20 = some {waiting with firstDuty := .no, secondDuty := .no} ∧
    read .offerFirst .original .firstDemand conflict right20 =
      some {waiting with firstDuty := .priority, secondDuty := .priority} ∧
    read .offerFirst .original .litigation conflict right20 = some waiting := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    let k := actor left.start 2
    let change := fun x => {right20 with offer := {right20.offer with what := x}}
    trial (file {left with start := k}) {right20 with start := k} = none ∧
    trial pending {right20 with start := {left.start with uid := 18}} = none ∧
    trial pending (change {right20.offer.what with giver := 2}) = none ∧
    trial pending (change {right20.offer.what with recipient := 3}) = none ∧
    trial pending (change {right20.offer.what with forKey := 72}) = none ∧
    trial pending (change {right20.offer.what with object := .money 2}) = none ∧
    trial pending {right20 with sound := false} = none ∧
    trial pending (ask 20 12) = none ∧ trial pending (ask 20 11) = none ∧
    trial tie (ask 20 13) = none ∧ trial late (reply right20 40 15 13) = none ∧
    trial {pending with statement := some {choose 40 with uid := 15}} right20 = none ∧
    trial {pending with i := {pending.i with h := {pending.i.h with
      demand := some {choose 40 with uid := 15}}}} right20 = none ∧
    trial pending (ask 0) = none ∧ trial pending (ask 21) = none ∧
    trial pending (ask 20 15 0) = none ∧ trial pending (ask 20 15 3) = none ∧
    trial (file left 2 {terms with separable := false}) right20 = none := by
  intro k change
  repeat' first | apply And.intro | rfl

theorem replies :
    let bad := {cameLast with balance := none}
    trial late (reply right20 40 12) = some bad ∧
    trial late (reply right20 39) = some bad ∧
    trial late (reply right20 20) = some bad ∧
    trial (file (give 40 20 (some (receipt 39)))) right20 =
      some {waiting with balance := none} ∧
    trial (file (give 40 20 (some (receipt 39)))) accepted =
      some {waiting with secondTaken := true, balance := none} ∧
    trial tie accepted = some bad ∧
    trial (file (taken 3) 2) right20 = some {waiting with balance := none} ∧
    trial (file (taken 2) 3) accepted = some {cameLast with secondTaken := true, balance := some done} := by
  intro bad
  repeat' first | apply And.intro | rfl

end Dogma.PendingPortion.Tests
