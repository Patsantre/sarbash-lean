import Dogma.JoinedPublic
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Dogma.Joined.Archive
open Revision





def remittance (f : Events) : Item Foundations.Remittance :=
  ⟨f.cash.uid,f.cash.what.forKey,f.cash.time,
    ⟨f.cash.what.giver,f.cash.what.recipient,f.principal.debtor,f.cash.what.units⟩⟩

def earlier (f : Events) : Integrated.Request :=
  let d := f.principal
  let work := d.lender + d.debtor + f.security.provider + f.sale.buyer + 10
  let input : Revision.Input :=
    ⟨⟨⟨⟨d.key,d.lender,d.debtor,work,f.security.provider,d.amount,true⟩,f.observed.day,
       [⟨0,d.key,d.due.day,d.due.pos,.opened⟩,Foundations.toLedger (remittance f)]⟩,
       some f.observed.day,OutsideRole.rules⟩,{},{}⟩
  Integrated.Tests.recorded input

theorem sameWire (f : Events) :
    Foundations.money (earlier f).input.story.raw.events=[remittance f] := rfl

def previous (f : Events) (p : Integrated.Policy) :=
  (Public.evaluate (.prior (earlier f) p) : Except Integrated.Error Integrated.Report).map
    (fun z => z.answer.principal.book.remaining)
def today (f : Events) :=
  (Public.evaluate (.joined f) : Report).answers.map fun b => b.2.credited

open Story
def movedNotice := {story with sale:={story.sale with arrived:=step 3}}

theorem sameReceipt :
    earlier story=earlier movedNotice ∧
    previous story Integrated.strict=.ok 70 ∧
    previous movedNotice Integrated.strict=.ok 70 ∧
    previous story Integrated.journal=.ok 70 ∧
    today story=[30,30,30,30,30,30] ∧ today movedNotice=[0,0,0,0,0,0] := by
  repeat' first | apply And.intro | rfl

theorem cannotReconstruct :
    ¬∃ k : Integrated.Request → List Nat, ∀ f, f.Admissible → k (earlier f)=today f := by
  rintro ⟨k,m⟩
  have left : k (earlier story)=[30,30,30,30,30,30] := m story (story.supported.mp rfl)
  have right : k (earlier story)=[0,0,0,0,0,0] := m movedNotice (movedNotice.supported.mp rfl)
  rw [left] at right
  cases right

end Dogma.Joined.Archive
