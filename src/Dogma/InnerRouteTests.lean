import Dogma.InnerRoute
import Dogma.GuaranteeExceptionTests
import Dogma.GuaranteeDiscoveryTests
import Dogma.GuaranteePrincipal




set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
namespace Dogma.Guarantee.Recourse.InnerRoute.Examples
open Inside
open Inside.Trial (x y z sale permission late agreed)
open Pause.Scrutiny (reasons)
open Pause.Scrutiny.Trial (home)

def policy : Call.Rule := {Call.prescribed with channels := some [.post], deadline := .receipt}
def seal := Reliance.Trial.make {Reliance.Trial.sent with filing := policy}
def postal := {z with document := seal, grants := [permission]}
def byCourier (f : File) :=
  {f with request := {f.request with main := {f.request.main with channel := .courier 76}}}
def courier := byCourier postal
def readCase (f : File) := evaluate 11 f .internal

theorem replay :
    Inside.scenario postal sale .internal = (some 100,some (true,true,100)) ∧
    Review.Principal.arrival .actual (text courier) courier.cut 8 courier.request.main =
      .arrived ⟨11,1⟩ ∧
    courier.request.inspect policy (.endOfDay 14) = .ok (.defective .wrongChannel) ∧
    reasons (examine 11 courier home) = some [.request] ∧
    Ledger.applyTo (text courier) 8 courier.cut courier.paid = true ∧
    permits (text courier) courier.paid .performance courier.cut .approval courier.grants = 100 ∧
    Inside.scenario courier sale .internal = (some 100,none) ∧
    linked (text courier) policy courier.request courier.paid courier.cut = false ∧
    approvedPayment .internal (text courier) policy courier.request courier.paid courier.cut
      [Recourse.written] true 100 = (false,0) := by
  repeat' first | apply And.intro | rfl

theorem witness : Scope 11 courier ∧ ¬ Conforming courier ∧
    Authorized courier courier.cut .approval courier.paid.what.units := by
  refine ⟨(eligible_iff ..).mp rfl,?_,permission,List.Mem.head _,?_⟩
  · exact fun h => Bool.false_ne_true ((route_iff _).mpr h.1)
  · unfold Covers
    repeat' first | apply And.intro | exact Or.inl rfl | rfl | decide

theorem corrected :
    ∃ d, readCase courier = some d ∧ d.external = false ∧ d.amount = 100 :=
  fullApproval witness.1 witness.2.1 witness.2.2


theorem oneChange :
    relates 11 courier = true ∧ relates 11 postal = true ∧
    withBusiness 11 courier sale .internal = (some 100,some ⟨false,true,false,100⟩) ∧
    withBusiness 11 postal sale .internal = (some 100,some ⟨true,true,true,100⟩) ∧
    readCase {courier with grants := []} = some ⟨false,true,false,0⟩ ∧
    readCase {postal with grants := []} = some ⟨true,true,true,100⟩ ∧
    readCase {postal with issuance := Cost.Trials.coveredByBank} = some ⟨true,true,true,0⟩ := by
  repeat' first | apply And.intro | rfl


theorem otherDebt :
    relates 12 courier = false ∧ evaluate 12 courier .internal = none ∧
    withBusiness 12 courier sale .internal = (some 100,none) ∧
    reasons (examine 12 postal home) = some [.request] ∧
    evaluate 12 postal .both = none ∧
    readCase {courier with paid := {courier.paid with deal := 6}} = none ∧
    readCase {courier with paid := {courier.paid with what := {courier.paid.what with call := 9}}} = none ∧
    readCase {courier with paid := {courier.paid with uid := 8}} = none := by
  repeat' first | apply And.intro | rfl

def noAct := {y with document := seal}
def bothDefects := byCourier noAct
def copyOnly := {y with request := Call.attach {Call.act with form := .copy}, stamps := [Review.old]}

theorem absentAct :
    relates 11 noAct = true ∧ relates 11 bothDefects = true ∧
    reasons (examine 11 noAct home) = some [.annex] ∧
    reasons (examine 11 bothDefects home) = some [.request,.annex] ∧
    readCase noAct = some ⟨true,false,false,100⟩ ∧
    readCase bothDefects = some ⟨false,false,false,100⟩ ∧
    readCase {noAct with grants := []} = some ⟨true,false,false,0⟩ ∧
    readCase {bothDefects with grants := []} = some ⟨false,false,false,0⟩ ∧
    evaluate 12 noAct .internal = none ∧ evaluate 12 bothDefects .both = none := by
  repeat' first | apply And.intro | rfl


def letterOnly := {postal with
  request := {postal.request with main := {postal.request.main with annexes := [Call.explanation]}}
  stamps := [Unified.eight]}

theorem companion :
    Call.mentions letterOnly.request = true ∧ Inside.missing letterOnly = false ∧
    Inside.report letterOnly .internal = none ∧
    readCase letterOnly = some ⟨true,false,false,100⟩ ∧
    readCase (byCourier letterOnly) = some ⟨false,false,false,100⟩ ∧
    readCase {letterOnly with stamps := []} = none := by
  repeat' first | apply And.intro | rfl

theorem original :
    actual copyOnly = true ∧ settled copyOnly = true ∧
    good copyOnly = false ∧ Inside.missing copyOnly = false ∧
    Inside.scenario copyOnly sale .internal = (some 100,none) ∧
    Recourse.out .internal copyOnly.request [] = (false,0) ∧
    Recourse.out .internal copyOnly.request [Recourse.written] = (false,100) ∧
    readCase copyOnly = some ⟨true,false,false,100⟩ ∧
    readCase {copyOnly with grants := []} = some ⟨true,false,false,0⟩ ∧
    readCase {copyOnly with request := Call.attach Call.act} = some ⟨true,true,true,100⟩ ∧
    Inside.report y .internal = some (false,false,100) := by
  repeat' first | apply And.intro | rfl

def seventy : Grant := {permission with amount := 70, permit := {permission.permit with amount := 70}}
def expense := {x with paid := {x.paid with what := {x.paid.what with units := 70}}, grants := [seventy]}
def checkGrant (a : Grant) := readCase {expense with grants := [a]}

theorem consent :
    Inside.scenario expense sale .internal = (some 100,some (false,false,70)) ∧
    withBusiness 11 expense sale .internal = (some 100,some ⟨true,false,false,70⟩) ∧
    checkGrant {seventy with permit := {seventy.permit with amount := 69}} = some ⟨true,false,false,69⟩ ∧
    checkGrant permission = some ⟨true,false,false,0⟩ ∧
    checkGrant {seventy with demand := 9} = some ⟨true,false,false,0⟩ ∧
    checkGrant {seventy with whenPaid := ⟨14,3⟩} = some ⟨true,false,false,0⟩ ∧
    checkGrant {seventy with effective := .unknown} = none ∧
    Inside.report {expense with grants := [{seventy with effective := .conflict}]} .internal =
      some (false,false,0) ∧
    checkGrant {seventy with effective := .conflict} = none ∧
    checkGrant {seventy with effective := .no} = some ⟨true,false,false,0⟩ := by
  repeat' first | apply And.intro | rfl



def packet := {home with copy := seal, request := courier.request, paid := [courier.paid]}
def fromPacket (m : Pause.Maturity.File) :=
  process m courier.issuance courier.grants courier.cut .yes .internal

theorem externalRecord :
    fromPacket packet = some ⟨false,true,false,100⟩ ∧
    fromPacket {packet with linked := 12} = none ∧
    fromPacket {packet with request := postal.request} = some ⟨true,true,true,100⟩ ∧
    fromPacket {packet with request := postal.request, linked := 12} = none ∧
    fromPacket {packet with paid := []} = none ∧
    fromPacket {packet with paid := [courier.paid,courier.paid]} = none ∧
    fromPacket {packet with paid := [{courier.paid with what :=
      {courier.paid.what with received := false}}]} = none := by
  repeat' first | apply And.intro | rfl

def allowedPart (n : Nat) : Grant := {permission with permit := {permission.permit with amount := n}}
def authorizedBy (gs : List Grant) := readCase {courier with grants := gs}

theorem limits :
    authorizedBy [allowedPart 60, allowedPart 60] = some ⟨false,true,false,60⟩ ∧
    authorizedBy [allowedPart 60, {agreed with permit := {agreed.permit with amount := 55}}] =
      some ⟨false,true,false,60⟩ ∧
    authorizedBy [allowedPart 101] = some ⟨false,true,false,100⟩ ∧
    authorizedBy [agreed] = some ⟨false,true,false,100⟩ ∧
    authorizedBy [{permission with permit := {permission.permit with payment := 9}}] =
      some ⟨false,true,false,0⟩ ∧
    authorizedBy [{permission with permit := {permission.permit with principal := 1}}] =
      some ⟨false,true,false,0⟩ ∧
    authorizedBy [{permission with permit := {permission.permit with reason := .sanction}}] =
      some ⟨false,true,false,0⟩ ∧
    authorizedBy [{permission with amount := 99}] = some ⟨false,true,false,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem timing :
    evaluate 11 courier .atPayment = some ⟨false,true,true,100⟩ ∧
    evaluate 11 {courier with grants := [late]} .atPayment = some ⟨false,true,false,100⟩ ∧
    evaluate 11 {courier with grants := [late]} .both = some ⟨false,true,true,100⟩ ∧
    authorizedBy [late] = some ⟨false,true,false,100⟩ ∧
    authorizedBy [{late with permit := {late.permit with source := .agreement}}] =
      some ⟨false,true,false,0⟩ ∧
    authorizedBy [{permission with permit := {permission.permit with given := ⟨16,1⟩}}] =
      some ⟨false,true,false,100⟩ ∧
    authorizedBy [{permission with permit := {permission.permit with given := ⟨16,2⟩}}] =
      some ⟨false,true,false,0⟩ := by
  repeat' first | apply And.intro | rfl

def received (day pos : Nat) :=
  {courier with request := {courier.request with main :=
    {courier.request.main with delivery := .received ⟨day,pos⟩}}}
def onLastDay (pos : Nat) :=
  {received 14 pos with document := Pause.Maturity.Trial.sent {policy with lastOrdinal := some 0} 14}

theorem chronology :
    readCase (received 9 0) = none ∧ readCase (received 9 1) = some ⟨false,true,false,100⟩ ∧
    readCase (received 14 1) = some ⟨false,true,false,100⟩ ∧
    readCase (received 14 2) = none ∧ readCase (received 14 3) = none ∧
    readCase (onLastDay 0) = some ⟨false,true,false,100⟩ ∧
    relates 11 (onLastDay 1) = true ∧ readCase (onLastDay 1) = none ∧
    reasons (examine 11 (onLastDay 1) home) = some [.request,.late] ∧
    readCase {courier with cut := ⟨14,1⟩} = none ∧
    readCase {courier with request := {courier.request with main :=
      {courier.request.main with delivery := .deemed ⟨11,1⟩}}} = none := by
  repeat' first | apply And.intro | rfl


theorem cannotInfer :
    readCase {courier with complete := .unknown} = none ∧
    readCase {courier with stamps := [Review.old]} = none ∧
    readCase {courier with stamps := [Review.old,Review.old,Unified.eight]} = none ∧
    readCase {courier with request := {courier.request with form := .oral}} = none ∧
    readCase {courier with request := {courier.request with requested := 101}} = none ∧
    readCase {courier with request := {courier.request with requested := 99}} = none ∧
    readCase {bothDefects with request := {bothDefects.request with bodyStates := []}} = none ∧
    readCase {bothDefects with request := {bothDefects.request with main :=
      {bothDefects.request.main with inventoryKnown := false}}} = none ∧
    readCase {courier with request := {courier.request with main :=
      {courier.request.main with fromParty := 2}}} = none ∧
    readCase {courier with request := {courier.request with ground := 19}} = none ∧
    readCase {courier with document := {seal with signed := []}} = none := by
  repeat' first | apply And.intro | rfl



theorem counterexample :
    ¬ (∀ m : Pause.Maturity.File, m.copy = seal → m.paid = [courier.paid] →
       m.request = courier.request → m.stamps = courier.stamps → m.face = 100 →
       ∃ d, fromPacket m = some d ∧ d.amount = 100) := by
  intro h
  obtain ⟨d,u,_⟩ := h {packet with linked := 12} rfl rfl rfl rfl rfl
  rw [externalRecord.2.1] at u
  contradiction

end Dogma.Guarantee.Recourse.InnerRoute.Examples
