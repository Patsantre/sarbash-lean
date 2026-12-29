import Dogma.PromiseReceiptsTests
import Dogma.PromiseDelivered
set_option autoImplicit false
set_option maxHeartbeats 5700000
namespace Dogma.Personal.Promise.Natural

namespace Check
open Window
def either : Terms := ⟨.yes,.yes⟩
def tested := {names with guaranty:=direct.i}
def give : Item Delivery := ⟨101,11,⟨3,3⟩,⟨7,0,1,.work 9,1⟩⟩
def construction (xs : List (Item Delivery)) (damages : Option Nat) (terms := either)
    (c := tested) :=
  (read c workFile ⟨3,4⟩ xs terms 1 damages).map fun s =>
    (s.account.openAmount,s.usual,s.special.map fun r => (r.asset,r.qty))
def money (n : Nat) :=
  (read tested old ⟨3,4⟩ [Receipts.Check.payment n] either 1 none).map fun s =>
    (s.account.openAmount,s.usual,s.special.map (·.qty))
def bill (q : Nat) := Amount.known (some ⟨1,2,100,7,.money 1,q⟩)

theorem afterAcceptance :
    construction [] (some 40)=some (1,bill 40,some (.work 9,1)) ∧
    construction [] none=some (1,.unknown,some (.work 9,1)) ∧
    construction [] (some 40) ⟨.no,.yes⟩=some (1,bill 40,none) ∧
    construction [] (some 40) ⟨.yes,.unknown⟩=some (1,bill 40,none) ∧
    construction [] (some 40) ⟨.yes,.conflict⟩=some (1,bill 40,none) ∧
    construction [] (some 40) either names=some (1,bill 40,none) ∧
    construction [give] (some 40)=some (0,bill 40,none) ∧
    construction [give] (some 0)=some (0,.known none,none) ∧
    construction [give,give] (some 0)=none ∧
    construction [{give with what:={give.what with object:=.work 10}}] (some 0)=none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem onlyRemaining :
    money 69=some (1,bill 1,some 1) ∧
    money 70=some (0,.known none,none) ∧
    money 71=some (0,.known none,none) ∧
    (demand .inKind {direct with unpaid:=some 0}).map Suit.qty=some 1 :=
  ⟨rfl,rfl,rfl,rfl⟩
end Check
end Dogma.Personal.Promise.Natural
