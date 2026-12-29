import Dogma.OffsetRoleTests
import Dogma.OffsetSubsistence
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Outlook.Example

open Dates.Examples Register.Tests
set_option maxRecDepth 34000
def ask (n : Nat) :=
  let f := onTime
  let x := f.d.notice
  {f with d:={f.d with notice:={x with what:={x.what with amount:=n}}}}
def run (s : Source) (u : Ban.Common) (v := Veto.Social.recipient)
    (n := 5) (how := Portions.Reading.capped) :=
  let f := ask n
  let x := test s (evidence f) .filed (index (folders f)) {volume:=how} v u [q] ⟨3,1⟩
  (x.toOption.toList.bind fun rs => rs.bind fun r =>
    r.2.toList.map fun z => (z.1.ledger.offset 10, z.1.ledger.offset 20,
      z.1.ledger.money 20, room z.1.ledger f.d.passive))
def clause (above : Nat) : Ban.Common := {statute:=.no,agreement:=.yes,scope:={above:=above}}
def plan : List Period := [⟨⟨4,0⟩,4⟩,⟨⟨5,0⟩,4⟩]

def stays := [(0,0,0,8)]
def reduced := [(5,5,0,3)]
theorem quotations :
    run .quotation (kind .life)=stays ∧
    run .shortList (kind .life)=reduced ∧
    run .quotation (kind .health)=stays ∧
    run .shortList (kind .health)=stays ∧
    run .quotation (kind .alimony)=stays ∧
    run .shortList (kind .alimony)=stays ∧
    run .quotation (kind .support)=stays ∧
    run .shortList (kind .support)=stays ∧
    run .withoutSocial (kind .alimony)=reduced ∧
    run .quotation (kind .life 10) .recipient=reduced ∧
    run .quotation (kind .life 10) .either=stays ∧
    run .shortList {kind .life with statute:=.yes}=stays ∧
    run .withoutSocial {kind .life with agreement:=.yes}=stays := by
  repeat' first | apply And.intro | rfl

theorem costs :
    future ⟨3,1⟩ plan ∧ total plan=8 ∧
    sooner 5 plan=[⟨⟨4,0⟩,0⟩,⟨⟨5,0⟩,3⟩] ∧
    SameDates plan [⟨⟨4,0⟩,3⟩,⟨⟨5,0⟩,0⟩] ∧
    total [⟨⟨4,0⟩,3⟩,⟨⟨5,0⟩,0⟩]+5=8 := by
  refine ⟨⟨rfl,by decide,rfl,by decide,trivial⟩,rfl,rfl,?_,rfl⟩
  exact .cons rfl (by decide) (.cons rfl (by decide) .nil)



theorem amountRequested :
    run .quotation (clause 3) .recipient 3 .entire=reduced ∧
    run .quotation (clause 3) .recipient 3 .capped=[(3,3,0,5)] ∧
    run .quotation (clause 3) .recipient 4 .entire=stays ∧
    run .quotation (clause 3) .recipient 4 .capped=stays := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Audit.Dates.Roles.Outlook.Example
