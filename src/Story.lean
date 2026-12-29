


set_option autoImplicit false
namespace Life
abbrev Person := Nat
abbrev DebtId := Nat
abbrev EventId := Nat
abbrev Day := Nat
abbrev Money := Nat

structure Terms where
  debt : DebtId
  creditor : Person
  original : Person
  incoming : Person
  surety : Person
  principal : Money
  business : Bool
  deriving Repr, DecidableEq

inductive Route where
  | originalAndIncoming
  | creditorAndIncoming
  deriving Repr, DecidableEq



inductive Fact where
  | opened
  | agreed (route : Route) (subsidiary release : Bool)
  | creditorConsent
  | noticeSent (agreement : EventId) (recipient : Person)
  | noticeReceived (dispatch : EventId)
  | releaseDeclined (agreement : EventId) (effective : Bool)
  | security (forWhom : Person) (limit : Money) (subsidiary : Bool)
  | coverageConsent (security agreement : EventId) (forWhom : Person)
  | coverageDeadline (security notice : EventId) (last : Day)
  | demand (toWhom : Person) (amount : Money)
  | demandReceived (demandId : EventId)
  | replyDeadline (demandId : EventId) (last : Day)
  | replySent (demandId : EventId) (denial : Bool)
  | replyReceived (dispatch : EventId)
  | remedies (demandId : EventId) (offsetAvailable debitAvailable : Money) (specialBar : Bool)
  | paid (payer payee forWhom : Person) (amount : Money)
  | offsetApplied (against : Person) (amount : Money)
  deriving Repr, DecidableEq

structure Event where
  id : EventId
  debt : DebtId
  day : Day
  order : Nat
  fact : Fact
  deriving Repr, DecidableEq


def before (x y : Event) : Bool :=
  x.day < y.day || (x.day == y.day && x.order < y.order)

structure History where
  terms : Terms
  asOf : Day
  events : List Event
  deriving Repr, DecidableEq



def visible (h : History) : List Event :=
  h.events.filter (fun e => e.debt == h.terms.debt && e.day <= h.asOf)

end Life
