import Dogma.PaperRouteSplit
import Dogma.PaperRouteTests
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 8600000
namespace Dogma.Personal.PaperRoute.Fixed.Tests
open PaperRoute.Tests (request pay bare broken byCash)

def item : Leaf := ⟨request.episode,79,80⟩
def ledger : Account := ⟨bare,item,[pay 1 79 4],[pay 2 79 2],.yes⟩
def ask (a : Account) (n : Nat) (q := item) :=
  query a q 9 .retainLoss byCash 0 n
def renamed := {item with loss:=81}
def changed := {item with episode:={item.episode with gross:=10}}
def cleared := {ledger with file:=broken,next:=[pay 2 79 2,pay 3 80 3]}

theorem nameMatters :
    possible bare {ledger.docket 9 with lossKey:=81} .retainLoss byCash 0 9=some true ∧
    ask ledger 9 renamed=none ∧ ask ledger 4 changed=none ∧
    ask ledger 3 {item with fee:=81}=none ∧
    ask ledger 3=some true ∧ ask ledger 4=some false ∧
    ask {ledger with first:=ledger.entries,next:=[]} 3=some true ∧
    ask {ledger with first:=[],next:=ledger.entries} 4=some false := by
  repeat' first | apply And.intro | rfl

theorem paidOnce :
    ask {ledger with next:=[pay 1 79 4]} 1=none ∧
    ask {ledger with next:=[{pay 2 79 2 with uid:=61}]} 3=none ∧
    ask {ledger with next:=[{pay 2 79 2 with time:=⟨6,1⟩}]} 3=none ∧
    ask {ledger with next:=[pay 2 81 2]} 3=none ∧
    ask {ledger with complete:=.unknown} 3=none ∧
    ask {ledger with first:=[],next:=[]} 9=some true ∧
    ask cleared 0=some true ∧ ask cleared 1=some false ∧
    query cleared item 9 .retainLoss .cumulative 0 3=some true ∧
    query cleared item 9 .retainLoss .cumulative 0 4=some false := by
  repeat' first | apply And.intro | rfl

theorem maximum (n) : ask ledger n=some true ↔ n ≤ 3 := by
  change (room bare (ledger.docket 9) .retainLoss byCash 0).map
    (fun r => decide (n ≤ r.2.2))=some true ↔ n ≤ 3
  have v : (room bare (ledger.docket 9) .retainLoss byCash 0).map (fun r => r.2.2)=some 3 :=
    by rfl
  have equiv : ∀ r : Option (Title × Quote × Nat),
      r.map (fun z => z.2.2)=some 3 →
      (r.map (fun z => decide (n ≤ z.2.2))=some true ↔ n ≤ 3) := by
    rintro (_|⟨z,b,r⟩) h
    · cases h
    · have e := Option.some.inj h
      change r=3 at e
      simp [e]
  exact equiv _ v

end Dogma.Personal.PaperRoute.Fixed.Tests
