import Obligations.DelayRemedies
import Obligations.UnilateralExercise
import Obligations.PaymentComponents

namespace Obligations.Discharge
open Subsidiary (Portion)

structure Target (Key Party : Type) where
  contract : Key
  duty : Key
  debtor : Party
  creditor : Party
  deriving DecidableEq

inductive Extent where | whole | part (range : Portion) deriving DecidableEq

structure Leg (Key Party : Type) where
  target : Target Key Party
  extent : Extent

  entry : Option Key := none
  deriving DecidableEq

end Obligations.Discharge

namespace Obligations.Forgiveness
open Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

abbrev Key (Party : Type) (Id : Type := String) := Target Id Party

structure Objection (Party : Type) (Id : Type := String) where
  release : Id
  sender : Party
  addressedTo : Party
  sent : Moment

  dispatched : Evidence
  deriving DecidableEq

structure Notice (Party : Type) (Id : Type := String) where
  sent : Moment
  delivery : UnilateralExercise.Delivery
  order : Nat := 0
  receivedAsStated : Evidence

  replyUntil : Moment
  objections : List (Objection Party Id) := []
  checkedThrough : Moment
  deriving DecidableEq

inductive Formation (Party : Type) (Id : Type := String) where
  | signed (when : Moment) (debtorAgreed : Evidence)
  | byNotice (n : Notice Party Id)
  deriving DecidableEq

inductive Statement where | release | onlyWithdrawSuit | onlyLowerFutureRate deriving DecidableEq

structure MoneyParts (Party : Type) (Id : Type := String) where
  costs : Option (Key Party Id) := none
  interest : Option (Key Party Id) := none
  principal : Key Party Id

  sanction : Option (Key Party Id) := none
  order : PaymentComponents.Priority := PaymentComponents.statutory
  deriving DecidableEq

inductive Coverage (Party : Type) (Id : Type := String) where
  | wholeFamily
  | named (legs : List (Leg Id Party))
  | sum (amount : Nat) (parts : MoneyParts Party Id)
  deriving DecidableEq

structure Release (Party : Type) (Id : Type := String) where
  id : Id
  main : Key Party Id
  accessories : List (Key Party Id) := []
  formation : Formation Party Id
  statement : Statement := .release
  creditorAssented : Evidence

  otherwiseValid : Evidence
  thirdPartyRightsIntact : Evidence


  donativeIntent : Evidence
  giftPermitted : Evidence
  coverage : Coverage Party Id := .wholeFamily

  conditionalOnPayment : Option (Key Party Id × Moment) := none
  deriving DecidableEq



inductive Document (Party Id : Type) where
  | single (release : Release Party Id)
  | mutual (id : Id) (left right : Release Party Id)
  deriving DecidableEq

def Document.id {Party Id : Type} : Document Party Id → Id
  | .single a => a.id
  | .mutual id _ _ => id

end Obligations.Forgiveness
