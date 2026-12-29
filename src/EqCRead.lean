import EqCTime
set_option autoImplicit false
namespace Compare.C
open Life Life.Model
open Obligations.Surety (Moment Reply DemandFacts)
open Obligations.DebtAssumption
open Obligations.PerformanceTerm (Window)


def put (t : Life.Terms) (v : Surety.Frame) (e : Event) : Surety.Frame :=
  match e.fact with
  | .opened => {v with opening := some e}
  | .agreed .. => {v with agreement := some e}
  | .releaseDeclined .. => {v with releaseDeclined := some e}
  | .noticeSent _ who => if who != t.surety then v else {v with noticeSent := some e}
  | .noticeReceived n =>
      if !(v.noticeSent.any (fun x => x.id == n)) then v else {v with noticeReceived := some e}
  | .security .. => {v with policy := some e}
  | .coverageConsent _ _ w =>
      if w == t.original then {v with consentOld := some e} else {v with consentNew := some e}
  | .coverageDeadline _ _ last => {v with consentBy := some ⟨e,last⟩}
  | .demand w n =>
      if w == t.surety then {v with callSent := some ⟨e,w,n⟩} else {v with demand := some ⟨e,w,n⟩}
  | .demandReceived d =>
      if (v.callSent.map Surety.Request.sent).any (fun x => x.id == d)
      then {v with callReceived := some e} else {v with delivered := some e}
  | .replyDeadline _ last => {v with answerBy := some ⟨e,last⟩}
  | .replySent .. => {v with answerSent := some e}
  | .replyReceived .. => {v with answerReceived := some e}
  | .remedies _ a b bar => {v with ways := ⟨e,a,b,bar⟩ :: v.ways}
  | .paid .. => {v with payments := e :: v.payments}
  | .offsetApplied .. => {v with offsets := e :: v.offsets}
  | .creditorConsent => v

def readFrame (h : History) := h.events.foldl (put h.terms) ({} : Surety.Frame)

set_option maxHeartbeats 1000000 in
theorem put_sound {t : Life.Terms} {past : List Event} {v w : Surety.Frame} {e : Event}
    (ok : Surety.step t past v e = .ok w) : put t v e = w := by
  cases k : e.fact <;>
    simp only [Surety.step,k,put,Surety.sameId,bind,Except.bind,pure,Except.pure,
      throw,throwThe,MonadExceptOf.throw] at ok ⊢
  all_goals
    repeat' first | contradiction | split at ok
  all_goals cases ok <;> first | rfl | (split <;> first | rfl | contradiction)

theorem read_sound {t : Life.Terms} {past xs : List Event} {v w : Surety.Frame}
    (ok : Surety.scan t past v xs = .ok w) : xs.foldl (put t) v = w := by
  induction xs generalizing past v with
  | nil => exact Except.ok.inj ok
  | cons e es ih =>
    cases h : Surety.step t past v e with
    | error err => simp [Surety.scan,h,bind,Except.bind] at ok
    | ok u =>
      rw [List.foldl,put_sound h]
      exact ih (past := e :: past) (by simpa [Surety.scan,h,bind,Except.bind] using ok)

end Compare.C
