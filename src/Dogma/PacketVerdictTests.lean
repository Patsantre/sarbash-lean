import Dogma.PacketVerdictStable
import Dogma.CopyInventoryTests
import Dogma.DeskNominalTests

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000
namespace Dogma.Guarantee.PacketVerdict.Tests
open Call (act)
open Recourse.Inside (File actual)
open Recourse.Inside.Copy (lack)
open Recourse.Inside.Copy.Inventory (leaves put)
open Recourse.Inside.Copy.Inventory.Tests (make letter carbon page8 just40 just4 spare)
open Recourse.Inside.Trial (permission)




def restored := put spare [act,page8 none]
def fixed (x : File) : Input := {base := x}
def disputed : Input := fixed restored

theorem changedOne :
    spare = make [carbon,page8 none] [just40,just4] ∧
    restored = {spare with request := letter [{carbon with form := .original},page8 none]} ∧
    restored.request = Desk.Required.Expression.Trial.base.file.request ∧
    restored.document = Desk.Required.Expression.Trial.base.file.copy ∧
    restored.paid = Ledger.money 1 14 2 8 100 ∧ restored.paid = spare.paid ∧
    restored.grants = spare.grants ∧
    form spare = some false ∧ form restored = some true ∧
    judge spare = some false ∧ judge restored = none ∧
    actual restored = false ∧ actual (edge restored false) = true ∧
    actual (edge restored true) = true ∧
    view (edge restored false) .principal = (some false,some ⟨40,60⟩) ∧
    view (edge restored true) .principal = (some true,some ⟨100,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem eitherWay :
    written disputed = true ∧ determined disputed = true ∧
    uniform disputed true = false ∧ uniform disputed false = false ∧
    stable disputed .principal together = none ∧ stable disputed .principal held = none ∧
    uniform (fixed spare) false = true ∧
    stable (fixed spare) .principal together = some (false,⟨40,60⟩) := by
  repeat' first | apply And.intro | rfl

theorem liveFork :
    Every disputed (fun x => single x = true ∧ form x = some true) ∧
    Every disputed (fun x => (judge x).isSome = true) ∧
    (∃ b ys, Possible disputed b ys ∧
      view (put (select disputed b) ys) .principal = (some true,some ⟨100,0⟩)) ∧
    (∃ b ys, Possible disputed b ys ∧
      view (put (select disputed b) ys) .principal = (some false,some ⟨40,60⟩)) :=
  ⟨(written_all _).mp eitherWay.1,(determined_iff _).mp eitherWay.2.1,
    ⟨false,_,⟨rfl,Call.Bundle.Revision.witness true _⟩,rfl⟩,
    ⟨false,_,⟨rfl,Call.Bundle.Revision.witness false _⟩,rfl⟩⟩



def uninspected := {restored with stamps := [Review.old]}
def seenFault := {restored with stamps := [Review.old,{Unified.eight with contents := false}]}

theorem marksMatter :
    uninspected.stamps = Desk.Required.Expression.Trial.base.file.stamps ∧
    Desk.Required.form Desk.Required.Expression.Trial.base .quoted = some true ∧
    Desk.audit Desk.Required.Expression.Trial.base = none ∧
    written (fixed uninspected) = true ∧
    judge (edge uninspected false) = some false ∧ judge (edge uninspected true) = none ∧
    Desk.pending (desk (edge uninspected true)) = [.annex] ∧
    determined (fixed uninspected) = false ∧
    stable (fixed uninspected) .principal held = none ∧
    written (fixed seenFault) = true ∧ uniform (fixed seenFault) false = true ∧
    stable (fixed seenFault) .principal held = some 60 := by
  repeat' first | apply And.intro | rfl



def bad7 := {act with conforms := some false}
def need7 : Call.Bundle.Need := ⟨7,some [.original]⟩
def wrongContents := {make [bad7] [] with stamps := [{Review.old with contents := false}]}
def wrongShape := put wrongContents [{bad7 with form := .copy}]
def uncertain7 := put wrongContents [{act with conforms := none}]
def gone := {make [page8 none] [] with stamps := [Unified.eight]}

theorem distinctions :
    diagnose need7 (leaves wrongContents) = .unfit ∧ lack wrongContents = false ∧
    diagnose need7 (leaves wrongShape) = .prohibited ∧ lack wrongShape = true ∧
    diagnose need7 (leaves spare) = .prohibited ∧
    diagnose need7 (leaves gone) = .missing ∧ lack gone = true ∧
    diagnose need7 (leaves uncertain7) = .unresolved ∧ lack uncertain7 = false ∧
    diagnose need7 (leaves restored) = .supplied ∧
    Recourse.Inside.Copy.report wrongContents .internal = none ∧ Recourse.Inside.Copy.report wrongShape .internal = some (false,false,0) ∧
    form wrongContents = some false ∧ form wrongShape = some false ∧
    view wrongContents .principal = (some false,some ⟨0,100⟩) ∧
    view wrongShape .principal = (some false,some ⟨0,100⟩) ∧
    form uncertain7 = none ∧ uniform (fixed uncertain7) false = true ∧
    form gone = some false ∧ stable (fixed gone) .principal together = some (false,⟨0,100⟩) := by
  repeat' first | apply And.intro | rfl




def original := {make [act] [just40] with stamps := [Review.old]}
def linked (v : Option Bool) (e := Evidence.unknown) : Input :=
  {base := original,group := [page8 v],marks := [Unified.eight],link := e}

theorem relevance :
    written (linked none) = true ∧ determined (linked none) = true ∧
    stable (linked none) .principal together = none ∧
    written (linked (some true)) = true ∧ uniform (linked (some true)) true = true ∧
    stable (linked (some true)) .principal together = some (true,⟨100,0⟩) ∧
    written (linked (some false)) = true ∧ determined (linked (some false)) = true ∧
    uniform (linked (some false)) true = false ∧ uniform (linked (some false)) false = false ∧
    stable (linked (some false) .no) .principal together = some (true,⟨100,0⟩) ∧
    stable (linked (some false) .yes) .principal together = some (false,⟨40,60⟩) ∧
    stable (linked none (Evidence.meet .yes .no)) .principal held = none := by
  repeat' first | apply And.intro | rfl



theorem noMix :
    Every (linked none) (fun x => view x .principal ≠ (some true,some ⟨40,60⟩)) := by
  have h := (verify_iff (linked none) .principal
    (fun a => decide (a ≠ (some true,some ⟨40,60⟩)))).mp (by rfl)
  simpa using h


def full := fixed {restored with grants := [permission]}
def pact55 := {just40 with permit := {just40.permit with source := .agreement,amount := 55}}
def mixed := {wrongContents with grants := [just40,pact55,just40]}
def own40 := {just40 with permit := {just40.permit with reason := .sanction}}
def own55 := {pact55 with permit := {pact55.permit with reason := .sanction}}

theorem notConverse :
    stable full .principal held = some 0 ∧ stable full .principal Prod.snd = some ⟨100,0⟩ ∧
    uniform full true = false ∧ uniform full false = false ∧
    stable full .principal together = none ∧
    stable (fixed {restored with issuance := Cost.Trials.coveredByBank,grants := []})
      .principal held = some 100 ∧
    view mixed .principal = (some false,some ⟨55,45⟩) ∧
    settle {mixed with grants := [own40]} (.own .common) = some ⟨40,60⟩ ∧
    settle {mixed with grants := [own40]} (.own .separate) = some ⟨0,100⟩ ∧
    settle {mixed with grants := [own40,own55]} (.own .separate) = some ⟨55,45⟩ ∧
    settle {mixed with grants := [own40,own55]} .principal = some ⟨0,100⟩ := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    Basis mixed .principal false 55 ∧ ¬ Basis mixed .principal false 56 ∧
    45 ≤ (balance mixed .principal false).retained ∧
    ¬ 46 ≤ (balance mixed .principal false).retained := by
  have h := threshold mixed .principal false 55 (by decide)
  have j := threshold mixed .principal false 56 (by decide)
  exact ⟨(h.mp (by decide)).2,fun u => (by decide : ¬ 56 ≤ amount mixed .principal false)
    (j.mpr ⟨by decide,u⟩),by decide,by decide⟩

theorem controls :
    let x := original
    let pay := x.paid
    let trial := fun y => stable (fixed y) .principal held
    trial x = some 0 ∧
    trial {x with paid := {pay with what := {pay.what with received := false}}} = none ∧
    trial {x with paid := {pay with what := {pay.what with call := 9}}} = none ∧
    trial {x with paid := {pay with time := ⟨11,1⟩}} = none ∧
    trial {x with paid := Ledger.money 1 14 2 8 0} = none ∧
    trial {x with paid := Ledger.money 1 14 2 8 40} = some 0 ∧
    trial {mixed with paid := Ledger.money 1 14 2 8 40} = some 40 ∧
    trial {x with complete := .unknown} = none ∧
    trial {x with grants := [{just40 with effective := .conflict}]} = none ∧
    trial {mixed with grants := [{just40 with permit := {just40.permit with principal := 7}}]} = some 100 ∧
    trial {x with request := {x.request with main := {x.request.main with inventoryKnown := false}}} = none := by
  repeat' first | apply And.intro | rfl




def later (p : Call.Rule) (b : Option Bool) : File :=
  {original with
    document := Recourse.Inside.Copy.Inventory.Tests.signed p
    request := {original.request with additions :=
      [{Call.extra with accompaniesRequest := b, annexes := [page8 (some true)]}]}}

def apart (b : Option Bool) :=
  later {Call.prescribed with supplements := .together} b
def supplement (b : Option Bool) :=
  later {Call.prescribed with supplements := .linked} b

theorem unresolvedLink :
    Desk.papers (desk (apart none)) = [act] ∧
    form (apart none) = none ∧ verdict (desk (apart none)) = none ∧
    Desk.defects (desk (apart none)) = [] ∧
    form (supplement none) = none ∧ Desk.resolved (desk (supplement none)) = false ∧
    form (supplement (some false)) = some true ∧
    form (supplement (some true)) = some true ∧
    verdict (desk (supplement (some false))) = some true ∧
    verdict (desk (supplement (some true))) = none ∧
    settle (supplement (some false)) .principal = none ∧
    (∀ b, form (apart (some b)) = some true ∧
      verdict (desk (apart (some b))) = some true ∧ single (apart (some b)) = false) := by
  repeat' first | apply And.intro | rfl
  intro b
  cases b <;> exact ⟨rfl,rfl,rfl⟩



def ninth := {page8 none with kind := 9}
def pair := {restored with
  request := letter [act,page8 none,ninth]
  stamps := [Review.old,Unified.eight,{Unified.eight with exhibit := 9}]}

theorem independentPages :
    let ys := [act,page8 (some true),{ninth with conforms := some false}]
    Call.Bundle.Revision.Closed (leaves pair) ys ∧
    written (fixed pair) = true ∧ determined (fixed pair) = true ∧
    view (put pair ys) .principal = (some false,some ⟨40,60⟩) ∧
    view (edge pair true) .principal = (some true,some ⟨100,0⟩) ∧
    stable (fixed pair) .principal held = none := by
  exact ⟨.cons act false (.cons (page8 none) true (.cons ninth false .nil)),rfl,rfl,rfl,rfl,rfl⟩

theorem noWorld :
    let i := narrow (linked (some true) .yes) .no
    (¬ ∃ b ys, Possible i b ys) ∧ uniform i false = false ∧ uniform i true = false ∧
    determined i = false ∧ written i = false ∧ stable i .principal held = none := by
  intro i
  exact ⟨fun h => (inhabited_iff i).mp h rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Guarantee.PacketVerdict.Tests
