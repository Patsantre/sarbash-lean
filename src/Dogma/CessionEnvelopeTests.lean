import Dogma.CessionEnvelopeLedger
import Dogma.CessionBalanceTests
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Cession.Bank.Remainder.Routes
open Mail
namespace Trials

def whenPaid (n := 19) (p := 210) (t := Moment.mk 7 2) (l := [Tests.advised 31 ⟨7,2⟩])
    (ps : List Paper := []) : File :=
  { Tests.sample with
    now:=⟨7,3⟩
    box:=⟨.writing,l,ps⟩
    order:={Tests.sample.order with amount:=n}
    payment:={Tests.sample.payment with amount:=n,number:=p,booked:=t} }

def tie := whenPaid 19
def bills (f : File) (q := Scope.named) (u := 0) (v := 0) :=
  (allocation f q u v,common f q)

theorem both :
    showAt tie .specified=none ∧ showAt tie (.general 0 19)=none ∧
    bills tie .named 0 19=(true,some Tests.request) ∧
    bills tie .named 0 0=(true,some Tests.request) ∧
    bills tie .whole 0 19=(true,some Tests.request) ∧
    bills tie .whole 0 0=(true,some Tests.request) ∧
    allocation tie .named 0 1=false ∧ allocation tie .whole 0 18=false ∧
    owner tie.rights tie.order.number=some 31 ∧ owner tie.rights tie.payment.number=some 21 := by
  repeat' first | apply And.intro | rfl

theorem justThose (q : Scope) (u v : Nat) :
    allocation tie q u v=true ↔ u=0 ∧ (v=19 ∨ v=0) := by
  let r := Ticket.mk (Cession.splitAt Tests.original Tests.nextRight 73) 21
  have h : Routes.review tie q=.ok r := by cases q <;> rfl
  have z : choices tie r q=[⟨19,0,0,0⟩,⟨0,0,0,19⟩] := by cases q <;> rfl
  simp only [allocation,h,permits,z,List.any_cons,List.any_nil,Bool.or_eq_true,fits,
    decide_eq_true_eq,Bool.false_eq_true,or_false]
  omega

theorem paidInFull :
    bills (whenPaid 73) .named 0 73=(true,none) ∧
    bills (whenPaid 73) .whole 0 0=(true,none) ∧
    common (whenPaid 73 310) .named=some .settled ∧
    common (whenPaid 73 310) .whole=some .settled ∧
    common (whenPaid 73 210 ⟨7,1⟩) .named=some .settled ∧
    common (whenPaid 73 210 ⟨7,3⟩) .named=some Tests.request := by
  repeat' first | apply And.intro | rfl

theorem book :
    allocation (whenPaid 19 210 ⟨7,1⟩) .named 0 19=true ∧
    allocation (whenPaid 19 210 ⟨7,3⟩) .named 0 19=false ∧
    allocation (whenPaid 19 310 ⟨7,2⟩) .named 0 19=true ∧
    common (whenPaid 19 210 ⟨7,2⟩ [Tests.advised 21 ⟨7,2⟩]) .named =
      some Tests.excepted ∧
    common {tie with box:={tie.box with evidence:=[Tests.doc]}} .named =
      some (.decided false (some .alreadyShown)) ∧
    common {tie with box:={tie.box with evidence:=[Tests.note]}} .whole =
      some (.decided false (some .alreadyShown)) ∧
    common (whenPaid 19 210 ⟨7,2⟩ []) .named = some Tests.may := by
  repeat' first | apply And.intro | rfl

def part (f : File) :=
  {f with rights:={f.rights with bargain:={f.rights.bargain with quantity:=19}}}
def incomplete := {part (whenPaid 19 210 ⟨7,3⟩ []) with complete:=.unknown}

theorem disputed :
    (showAt incomplete .specified).map (·.asOfNow)=some .settled ∧
    (enter incomplete .named).map (·.who)=some 21 ∧
    Routes.review incomplete .named=.error .inventory ∧
    Routes.review incomplete .whole=.error .inventory ∧
    common incomplete .named=none ∧ common incomplete .whole=none ∧
    common {incomplete with complete:=.yes} .named=some .settled ∧
    common (part (whenPaid 19 210 ⟨7,3⟩)) .named=some Tests.request ∧
    common (part tie) .whole=none ∧
    allocation (part tie) .whole 8 11=true ∧
    allocation (part tie) .named 8 11=false := by
  repeat' first | apply And.intro | rfl

def bad := {tie with payment:={tie.payment with fromParty:=8}}
def impossible := {tie with box:={tie.box with letters:=
  [{Tests.advised 31 ⟨7,1⟩ with sent:=⟨7,3⟩}]}}
theorem checks :
    Routes.review bad .named=.error .transfer ∧
    Routes.review bad .whole=.error .transfer ∧
    Routes.review impossible .named=.error .dates ∧
    common impossible .named=none ∧
    common {tie with order:={tie.order with number:=210}} .named=some Tests.request ∧
    allocation {tie with order:={tie.order with number:=210}} .named 0 19=true ∧
    allocation {tie with order:={tie.order with number:=210}} .named 0 0=true := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Cession.Bank.Remainder.Routes
