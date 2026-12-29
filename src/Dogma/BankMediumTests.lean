import Dogma.BankMediumPractice
import Dogma.GuaranteeRelayTests

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
namespace Dogma.Guarantee.BankMedium.Tests
open Revision Revision.Relay Certificate Practice
open Dogma.Guarantee.Revision.Relay.Tests (relay mail leg)

def personal := Relay.Tests.direct
def beforePass : Moment := ⟨4,1⟩
def endTime : Moment := ⟨4,2⟩
def early : Moment := ⟨2,2⟩
def empty : Checks := ⟨7, [], none⟩
def both : Facility := ⟨7,3,1,[.origin,.integrity]⟩
def tools : Checks := {empty with facilities := [both]}
def checked (x : File) : Checks := {tools with compared := some (issued x, lastCopy x)}

theorem routes :
    signedRoute personal ⟨2,1⟩ = none ∧ signedRoute personal early = some .directly ∧
    signedRoute relay early = none ∧ signedRoute relay beforePass = none ∧
    signedRoute relay endTime = some .viaPrincipal ∧
    confirm personal early empty = some (.signed .directly) ∧
    confirm relay endTime empty = some (.signed .viaPrincipal) ∧
    signedRoute mail early = none ∧
    confirm mail early (checked mail) = some (.message .directly) := by
  repeat' first | apply And.intro | rfl



def forwarded := Relay.Tests.pass .electronic 2

theorem mediumAndRoute :
    confirm forwarded beforePass (checked forwarded) = none ∧
    confirm forwarded endTime (checked forwarded) = some (.message .viaPrincipal) ∧
    signedRoute forwarded endTime = none ∧
    confirm (Relay.Tests.pass .oral 1) early tools = none ∧
    confirm {mail with d := {mail.d with step :=
      {mail.d.step with verified := false}}} early (checked mail) = none := by
  repeat' first | apply And.intro | rfl

theorem paperObjections :
    signedRoute {personal with signature := none} early = none ∧
    signedRoute {relay with signature := some 2} endTime = none ∧
    signedRoute {personal with d := {personal.d with step :=
      {personal.d.step with action := .dispatched}}} early = none ∧
    signedRoute {personal with d := {personal.d with step :=
      {personal.d.step with sender := 2}}} early = none ∧
    signedRoute {personal with d := {personal.d with step :=
      {personal.d.step with document := 6}}} early = none ∧
    signedRoute {relay with onward := none} endTime = none ∧
    signedRoute {relay with onward := some {leg with atTime := ⟨2,1⟩}} endTime = none ∧
    signedRoute {relay with onward := some {leg with atTime := ⟨2,0⟩}} endTime = none ∧
    signedRoute {relay with onward := some {leg with author := 3}} endTime = none ∧
    signedRoute {relay with onward := some {leg with recipient := 3}} endTime = none ∧
    signedRoute {personal with onward := some leg} endTime = none := by
  repeat' first | apply And.intro | rfl

def noList (x : File) : File := {x with certify := [], inventory := .unknown}

theorem separateForm :
    signedRoute (noList personal) early = some .directly ∧
    examination (noList personal) = .incomplete ∧ confirm (noList personal) early empty = none ∧
    signedRoute (noList relay) endTime = some .viaPrincipal ∧
    confirm (noList relay) endTime empty = none := by
  repeat' first | apply And.intro | rfl

def stamp (p : Paper) : Attestation := ⟨p,3,.pact 3 1,true⟩
def present (p : Paper) : File := {mail with copy := p, certify := [stamp p]}
def byWhom (who : Option Person) := present {mail.copy with text := {mail.copy.text with
  writing := {mail.copy.text.writing with authenticatedIssuer := who}}}
def blank := byWhom none
def stranger := byWhom (some 2)


theorem methodOnly :
    valid blank.copy 3 (stamp blank.copy) = true ∧
    (Certificate.channel blank.copy 3 blank.certify).sameText = true ∧
    review blank early tools = ⟨none,true,.unknown,.unchecked,.unconfirmed,none⟩ ∧
    review blank early (checked blank) = ⟨none,true,.unknown,.intact,.unconfirmed,none⟩ ∧
    review stranger early (checked stranger) = ⟨none,true,.no,.intact,.unconfirmed,none⟩ ∧
    review mail early (checked mail) =
      ⟨none,true,.yes,.intact,.accepted,some (.message .directly)⟩ := by
  repeat' first | apply And.intro | rfl

def without (fs : List Facility) := {(checked mail) with facilities := fs}
def originOnly := {both with controls := [.origin]}
def termsOnly := {both with controls := [.integrity]}

theorem controls :
    available mail.d.text.parties tools = true ∧
    confirm mail early (without []) = none ∧
    confirm mail early (without [originOnly]) = none ∧
    confirm mail early (without [termsOnly]) = none ∧
    confirm mail early (without [{both with network := 8}]) = none ∧
    confirm mail early (without [{both with issuer := 2}]) = none ∧
    confirm mail early (without [{both with recipient := 2}]) = none ∧
    confirm mail early (without [originOnly,{termsOnly with recipient := 2}]) = none ∧
    confirm mail early (without [originOnly,both]) = some (.message .directly) := by
  repeat' first | apply And.intro | rfl

def unclear := present {mail.copy with text := {mail.copy.text with
  writing := {mail.copy.text.writing with reliableTerms := false}}}


theorem comparisonGap :
    delivered mail early = true ∧
    review mail early tools = ⟨none,true,.yes,.unchecked,.accepted,none⟩ ∧
    textStatus mail (checked personal) = .unchecked ∧
    confirm mail early (checked personal) = none ∧
    confirm mail early {tools with compared := some (issued mail, personal.copy)} = none ∧
    confirm mail early {tools with compared := some (issued personal, mail.copy)} = none ∧
    review unclear early (checked unclear) = ⟨none,true,.yes,.unchecked,.unreadable,none⟩ := by
  repeat' first | apply And.intro | rfl

def replaceAmount (p : Paper) (n : Nat) : Paper :=
  {p with text := {p.text with quantity := some (.fixed n)}}

def altered := present (replaceAmount mail.copy 101)
def changedLeg : Leg := {leg with copy := replaceAmount leg.copy 99}
def substituted : File := {relay with onward := some changedLeg, certify := [stamp changedLeg.copy]}



theorem substitution :
    mail.copy.text.quantity = some (.fixed 100) ∧
    (Certificate.channel altered.copy 3 altered.certify).sameText = true ∧
    review altered early (checked altered) = ⟨none,true,.yes,.changed,.accepted,none⟩ ∧
    textStatus altered tools = .changed ∧
    signedRoute {relay with onward := some changedLeg} endTime = none ∧
    review substituted endTime (checked substituted) =
      ⟨none,true,.yes,.changed,.accepted,none⟩ ∧
    confirm {mail with copy := altered.copy} early (checked altered) = none := by
  repeat' first | apply And.intro | rfl



def reverted : File := {forwarded with copy := replaceAmount forwarded.copy 101}

theorem intermediate :
    lastCopy reverted = issued reverted ∧
    review reverted endTime (checked reverted) =
      ⟨none,true,.yes,.changed,.accepted,none⟩ ∧
    textStatus (present (replaceAmount unclear.copy 101)) tools = .unchecked := by
  repeat' first | apply And.intro | rfl

theorem inventory :
    examination {mail with inventory := .conflict} = .contradictory ∧
    examination {mail with inventory := .unknown} = .accepted ∧
    examination (noList mail) = .incomplete ∧
    examination {mail with certify := []} = .noMethod ∧
    examination {mail with certify := [{stamp mail.copy with rule := .pact 3 2}]} = .noMethod ∧
    examination {mail with certify := [{stamp mail.copy with author := 2}]} = .noMethod ∧
    examination {mail with certify := personal.certify} = .noMethod ∧
    confirm {mail with inventory := .conflict} early (checked mail) = none := by
  repeat' first | apply And.intro | rfl


def another (x : File) (n : Key) : Observation :=
  let d := {x.d with text := {x.d.text with id := n}, step := {x.d.step with document := n}}
  let p := Relay.original d x.mode
  let y := {x with
    d := d, copy := p, certify := [stamp p]
    onward := x.onward.map fun u => {u with copy := p}}
  ⟨y, endTime, checked y⟩

def first : Observation := ⟨personal,early,empty⟩
def d6 := another personal 6
def p7 := another relay 7
def e6 := another mail 6
def e7 := another mail 7

theorem observations :
    observed first = some (.signed .directly) ∧
    observed d6 = some (.signed .directly) ∧ observed p7 = some (.signed .viaPrincipal) ∧
    observed e6 = some (.message .directly) ∧ observed e7 = some (.message .directly) ∧
    [first,d6,p7].map (fun o => o.file.d.text.id) = [5,6,7] ∧
    [first,e6,e7].map (fun o => o.file.d.text.id) = [5,6,7] := by
  repeat' first | apply And.intro | rfl

theorem sameHandover :
    rank [first,d6,p7] = some .gt ∧ rank [first,e6,e7] = some .lt ∧
    ¬ ∃ predict : Observation → Ordering,
      ∀ y z r, rank [first,y,z] = some r → predict first = r := by
  obtain ⟨h,d,p,u,w,_⟩ := observations
  obtain ⟨yes, no⟩ := opposite_ranks _ _ _ _ _ _ _ _ h d p u w
  exact ⟨yes, no, no_inference _ _ _ _ _ _ _ _ h d p u w⟩

theorem jointOnly :
    count inGroup [first,p7,e6] = 2 ∧
    count (· == .signed .directly) [first,p7,e6] = 1 ∧
    count (· == .signed .viaPrincipal) [first,p7,e6] = 1 ∧
    rank [first,p7,e6] = some .gt ∧ rank [first,e6] = some .eq ∧
    rank [first,⟨mail,early,tools⟩] = none ∧ rank [] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.BankMedium.Tests
