import Dogma.BankRuleAnswer
import Dogma.BankByKindTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace Dogma.Guarantee.BankByKind
open Guarantee.Call Guarantee.Review Guarantee.Ledger Guarantee.Settlement

structure Answers where
  left : Option Nat
  paid : Option Bool
  notice : Option Bool
  combined : Option Bool
  deriving DecidableEq, Repr

def answers (c : Case) (e : Item Payment) (ms : List Message) : Answers :=
  ⟨c.calculateDelivery e,c.deliveryAnswer e,c.notice ms,c.paidInFull e⟩

theorem split (c : Case) (e : Item Payment) (ms : List Message) :
    ((answers c e ms).paid=some true ↔ c.Delivery e e.what.units) ∧
    ((answers c e ms).combined=some true ↔ (answers c e ms).paid=some true ∧
      c.Direct (.aspect .notification)) :=
  ⟨Case.delivered_iff ..,Case.combined ..⟩

namespace Tests
def paper (v : Evidence) (n : Nat := 80) :=
  (sample (.bonds 8) 80 (.fixed n)).second v
def get80 := payment (.bonds 8) 80

theorem unknownAddress (v : Evidence) :
    answers (paper v) get80 []=
      ⟨some 0,some true,if v=.no then some false else none,if v=.no then some true else none⟩ ∧
    (paper v 81).calculateDelivery get80=some 1 ∧
    (paper v 81).deliveryAnswer get80=some false ∧
    (paper v).deliveryAnswer (payment (.bonds 8) 81)=none ∧
    (paper v).deliveryAnswer (payment (.bonds 7) 80)=none ∧
    (paper v).deliveryAnswer {get80 with what:={get80.what with beneficiary:=999}}=none ∧
    (paper v).deliveryAnswer {get80 with what:={get80.what with received:=false}}=none := by
  cases v <;> repeat' first | apply And.intro | rfl

theorem differentIssue :
    (answers (paper .unknown) get80 []).notice=none ∧
    (answers (paper .no) get80 []).notice=some false ∧
    (answers (paper .no) get80 []).combined=some true ∧
    (answers {paper .no with source:=fun a => {simple a with constitutiveEntry:=.yes}}
      get80 []).paid=none ∧
    (answers {paper .no with source:=fun a => {simple a with extraInstrument:=.unknown}}
      get80 []).paid=none ∧
    (answers (sample (.money 8) 80 (.fixed 80)) (payment (.money 8) 80) []).paid=some true ∧
    (answers (sample (.shares 8) 80 (.fixed 80)) (payment (.shares 8) 80) []).paid=some true := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Guarantee.BankByKind
