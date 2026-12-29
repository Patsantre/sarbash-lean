import Dogma.StandstillConsequence
import Dogma.BankStandstillTests
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 23000
namespace Dogma.Guarantee.Pause.Standstill.Consequence
open Inaction (Loss)
theorem entry_iff {x es rows} (h : ledger x es = some rows) (id v p n) :
    (id,some (v,[1,p,n])) ∈ rows ↔ ∃ e ∈ es, e.what.incident = id ∧
      tracked x e = true ∧ phase x e = v ∧ (∃ ps, responsibility x = some ps ∧ p ∈ ps) ∧
      e.what.byWhom = p ∧ e.what.causation = some true ∧ 0 < e.what.full ∧
      n + e.what.credit = e.what.full := by
  obtain ⟨_,_,rfl⟩ := (ledger_iff ..).mp h
  simp only [List.mem_map,Prod.mk.injEq,amount]


namespace Example
open Tests (bare doc next b)
def post (n : Nat) : Input := {bare with file:={doc with paid:=[Ledger.money 17 15 1 8 n]}}
def fee := {next with time:=⟨15,2⟩}
theorem separate :
    ruling (post 100)=some (.no,100) ∧
    (Maturity.close (post 100).file fee.time).map (·.onDemand)=some 0 ∧
    expense (post 100) fee=none ∧
    expense (post 99) fee=some (.later,[1,2,2]) ∧
    consequence (post 100) fee=some (.later,[1,2,2]) ∧
    consequence (post 99) fee=some (.later,[1,2,2]) ∧
    consequence (post 101) fee=none := by
  repeat' first | apply And.intro | rfl
theorem compensation :
    consequence (post 100) {fee with what:={fee.what with credit:=7}}=some (.later,[1,2,0]) ∧
    consequence (post 100) {fee with what:={fee.what with causation:=none}}=some (.later,[2,0,0]) ∧
    consequence (post 100) {fee with what:={fee.what with causation:=some false}}=some (.later,[0,0,0]) ∧
    ledger (post 100) [b,fee]=some [(31,some (.during,[1,1,7])),(32,some (.later,[1,2,2]))] ∧
    ledger (post 100) [fee,{fee with uid:=18}]=none ∧
    consequence (post 100) {fee with uid:=17}=none := by
  repeat' first | apply And.intro | rfl
end Example
end Dogma.Guarantee.Pause.Standstill.Consequence
