import Dogma.PledgeLedgerTests
import Dogma.PledgeAssess
set_option autoImplicit false
set_option maxHeartbeats 7300000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense

namespace Check
open Trial
inductive ResultKind where
  | paid | discharged | noRequest | missing | same | alternatives
  deriving Repr, DecidableEq
def reduced (i : Input) (xs : Payments) (r : Route) : Option (ResultKind × List (Nat × Nat)) :=
  (assess .start Lost.law i r .atRefusal .whole xs).map fun y =>
  match y.2 with
  | .paid => (.paid,[])
  | .released _ => (.discharged,[])
  | .noRequest => (.noRequest,[])
  | .needEvidence => (.missing,[])
  | .quoted rows => (.same,rows.map fun x : ResultLine × ResultLine => (x.1.payable,x.2.payable))
  | .alternatives a => (.alternatives,[(a.atLoss,a.atCall)])
def base := {currentOffer 4 with offer:=none}
def choices (i : Input) (xs : Payments := ⟨[],[]⟩) :=
  Ledger.Check.succession.map fun r => reduced i xs r

def twice (k : ResultKind) (p : List (Nat × Nat) := []) := [some (k,p),some (k,p)]
theorem effectOfDenial :
    choices base=twice .same [(4,4)] ∧
    choices Ledger.Check.fixed=twice .same [(5,5)] ∧
    choices (currentOffer 0)=twice .same [(4,4)] ∧
    choices (currentOffer 4)=twice .discharged ∧
    choices (currentOffer 2)=twice .discharged ∧
    choices {currentOffer 4 with old:={base.old with maximum:=0}}=twice .discharged ∧
    choices {base with old:={base.old with maximum:=0}}=twice .missing :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem paymentMatters :
    choices base ⟨[],[Ledger.Check.after 2]⟩=twice .alternatives [(4,2)] ∧
    choices (currentOffer 4 8) ⟨[],[Ledger.Check.after 2]⟩=twice .discharged ∧
    choices (currentOffer 4 10) ⟨[],[Ledger.Check.after 2]⟩=twice .alternatives [(4,2)] ∧
    choices Ledger.Check.fixed ⟨[],[Ledger.Check.after 9]⟩=twice .alternatives [(1,1)] ∧
    choices base ⟨[],[Ledger.Check.after 9]⟩=twice .alternatives [(0,0)] ∧
    choices base ⟨[],[Ledger.Check.after 10]⟩=twice .paid ∧
    choices base ⟨[Ledger.Check.first 2],[]⟩=twice .missing ∧
    choices base ⟨[],[Ledger.Check.after 2 0]⟩=[none,none] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Check
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
