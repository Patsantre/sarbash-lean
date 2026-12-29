import Dogma.BatchValue
import Dogma.BatchCases

set_option autoImplicit false
namespace Dogma.Exchange.Batch.Equivalent.Tests
open Trials

def item := {sale 100 3 with supply:=noRule.supply, voluntaryPieces:=[1]}
def logBook := record 40 31 ++ [remainder 60]
def pay (n : Nat) (t : Moment) (h : Option Hold) :=
  sue .accepted item {} logBook t {} (priceClaim item n) h

theorem equal :
    totals item logBook cut=some ⟨40,31⟩ ∧
    view .author .suspend item logBook cut=some (.fixed 180) ∧
    view .author .abandon item logBook cut=some (.fixed 180) ∧
    view .narrow .suspend item logBook cut=some .unstated ∧
    view .plusFull .suspend item logBook cut=some (.fixed 269) ∧
    pay 89 cut none=some .pass ∧ pay 90 cut none=some .insufficient ∧
    pay 89 cut (some (hold 180))=some .pass ∧ pay 90 cut (some (hold 180))=some .suspension ∧
    pay 89 cut (some (hold 181))=none ∧
    pay 89 cut (some {hold 180 with delivery:={(hold 180).delivery with uid:=1}})=none ∧
    pay 269 ⟨3,0⟩ (some (hold 180))=some .suspension ∧
    pay 269 ⟨3,1⟩ (some (hold 180))=some .pass ∧
    pay 270 ⟨3,1⟩ (some (hold 180))=some .amount ∧
    totals item logBook ⟨3,1⟩=some ⟨100,31⟩ ∧
    totals item [piece,remainder 59] ⟨3,1⟩=none ∧
    totals item [remainder 60] ⟨3,1⟩=none := by
  repeat' first | apply And.intro | rfl

def firstCash := {item with sequence:=.advance}
def arrived := sent (goods 100) 100 3 ⟨3,1⟩
def asked (xs : Entries) (e : EvidenceAtTrial) (n : Nat) :=
  sue .accepted firstCash {} xs ⟨3,1⟩ e (priceClaim firstCash n) none
theorem afterAdvance :
    asked [arrived] {} 300=some .pass ∧
    asked [] {pending:=some arrived,physicallyTransferred:=true} 300=some .insufficient ∧
    asked [{arrived with what:={arrived.what with recipient:=2}}] {} 300=none ∧
    asked (record 0 31 ++ [arrived]) {} 269=some .pass ∧
    asked (record 0 31 ++ [arrived]) {} 270=some .amount := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Batch.Equivalent.Tests
