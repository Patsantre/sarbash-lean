import Dogma.OffsetMandateTests
import Dogma.OffsetProposalTime
set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Sending.Check

open Register.Tests Mandate.Check
set_option maxRecDepth 33000
def f (born : Moment) (early := true) (due := Moment.mk 10 0) (active := Moment.mk 8 0)
    (proposed := 100) :=
  let a := grant true
  let b := a.frame.proposal
  let t := {a with frame:={a.frame with proposal:={b with what:={b.what with units:=proposed}}},due:=due}
  let z := third t
  let passive := {z.d.passive with term:=.on due,permittedEarly:=early}
  {z with
    bornPassive:=born
    d:={z.d with active:={z.d.active with term:=.on active},passive:=passive}
    canPrepay:=early}
def g (h : Hearing.File) : Grounds :=
  let claim := h.d.passive.b
  let terms : List Early.Rule := if h.canPrepay then [] else [⟨7,.terms,false⟩]
  ⟨.both,fun k => if k=7 then some ⟨claim,false,false,terms,false⟩ else none,fun _ => none,false⟩
def files (h : Hearing.File) : Index :=
  {rights:=fun k => if k=7 then some (title h.d.passive) else if k=9 then some (title h.d.active) else none
   born:=fun k => if k=7 then some h.bornPassive else some h.bornActive
   acts:=fun k => if k=17 then some h else none
   copies:=fun k => if k=130 then some ⟨17,h.d.notice.what⟩ else none}
def process (h : Hearing.File) (w : Reading) (atSend := false) :=
  let m := Copies.grounded (fun k => if k=130 then some (Mandate.expected h) else none)
  let p : Policy := {law:={checkAt:=if atSend then .sent else .arrived}}
  let x := Sending.review w (g h) m (files h) p .either ⟨.no,.no,{},fun _ => .other⟩
    [receipt 81 130 10 1 20] ⟨10,1⟩
  (reason w h,x.toOption.toList.bind fun rs => rs.bind fun a =>
    a.2.toList.map fun z => (z.1.ledger.offset 7,z.2.map fun j => j.2.map Detail.Report.obstacles))

def yes : Option Reason × List (Nat × List (Option (List Detail.Fault))) := (none,[(60,[some []])])
theorem acts :
    process (f ⟨8,2⟩) .atOffer=(some .futureDebt,[(0,[some [.veto]])]) ∧
    process (f ⟨8,2⟩) .atEffect=yes ∧
    process (f ⟨8,2⟩) .atEffect true=(none,[(0,[some [.passiveNotBorn]])]) ∧
    process (f ⟨8,1⟩) .atOffer=yes ∧
    process (f ⟨8,1⟩ false) .atOffer=(some .premature,[(0,[some [.veto]])]) ∧
    process (f ⟨8,1⟩ false) .atEffect=yes ∧
    process (f ⟨8,1⟩ false ⟨8,1⟩) .atOffer=yes ∧
    process (f ⟨8,1⟩ true ⟨10,0⟩ ⟨9,0⟩) .atOffer=yes ∧
    process (f ⟨8,1⟩ true ⟨10,0⟩ ⟨9,0⟩) .atEffect true=(none,[(0,[some [.activeNotDue]])]) ∧
    process (f ⟨8,1⟩ true ⟨10,0⟩ ⟨9,0⟩ 60) .atOffer=(none,[(0,[some [.lacksAuthority]])]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Audit.Dates.Roles.Sending.Check
