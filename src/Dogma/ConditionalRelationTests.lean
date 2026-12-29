import Dogma.ConditionalRelationBridge



set_option autoImplicit false
namespace Dogma.Conditions.Relation.Tests
open Trials Bridge

def second := {b with key := 8, units := 25}
def third := {b with deal := 18, source := 2}
def sheet : Document := ⟨b,second,[b,third,second],14⟩
def promise := {sheet with opening := [third,second]}
def term (c : Change) := {Window.bill c with content := ballot.what}
def deadline := issued.time
def seen : Watch := ⟨[ballot,issued],deadline,cut,.yes,true⟩
def silent := {seen with onAct := false, entries := [issued]}
def ballotAt (t : Moment) : Item Incident := {ballot with time := t}
def before := {seen with now := ⟨2,2⟩}
def partialEnd : Report := ⟨some (.act ballot),none,some second,none⟩
def totalEnd : Report := ⟨some (.act ballot),none,none,none⟩
def unchanged : Report := ⟨none,some b,some second,none⟩

theorem scope_example :
    run .commentary sheet (term .endRight) seen = some partialEnd ∧
    run .commentary sheet (term .endDeal) seen = some totalEnd ∧
    partialEnd.continues = true ∧ totalEnd.continues = false ∧
    partialEnd.book sheet 17 = [second,third] ∧ totalEnd.book sheet 17 = [third] ∧
    run .quotation sheet (term .endRight) seen = some partialEnd ∧
    run .quotation sheet (term .endDeal) seen = none ∧
    run .commentary sheet (term .endRight) before = some unchanged ∧
    run .commentary sheet (term .endDeal) before = some unchanged := by
  repeat' first | apply And.intro | rfl

theorem nonempty :
    Ready .commentary sheet (term .endDeal) seen ∧
    Grounded (term .endDeal) seen (.act ballot) ∧
    Ready .commentary sheet (term .endRight) silent ∧
    Grounded (term .endRight) silent (.omission deadline) := by
  have a := (fired_iff .commentary sheet (term .endDeal) seen totalEnd (.act ballot)).mp
    ⟨scope_example.2.1,rfl⟩
  have b := (fired_iff .commentary sheet (term .endRight) silent
    ⟨some (.omission deadline),none,some second,none⟩ (.omission deadline)).mp ⟨rfl,rfl⟩
  exact ⟨a.1,a.2.1,b.1,b.2.1⟩

theorem strict_example :
    previous sheet seen.now = .ok (10,25) ∧
    current .commentary sheet (term .endRight) seen = some (0,25) ∧
    current .commentary sheet (term .endDeal) seen = some (0,0) ∧
    current .commentary sheet (term .alter) seen = some (14,25) ∧
    current .commentary sheet (term .endDeal) {seen with entries := [issued]} = some (10,25) := by
  repeat' first | apply And.intro | rfl



theorem cannot_recover :
    ¬ ∃ f : Revision.Integrated.Request → Revision.Integrated.Request → Option (Nat × Nat),
      ∀ c, (c = .endRight ∨ c = .endDeal) →
        f (request sheet.one seen.now) (request sheet.two seen.now) =
          current .commentary sheet (term c) seen := by
  rintro ⟨f,h⟩
  have same := (h .endRight (Or.inl rfl)).symm.trans (h .endDeal (Or.inr rfl))
  rw [strict_example.2.1,strict_example.2.2.1] at same
  contradiction

def last := ballotAt deadline
def later := ballotAt ⟨3,5⟩
def byTime (yes : Bool) (es : List (Item Incident)) (t : Moment) :=
  run .commentary sheet (term .endRight) {seen with onAct := yes, entries := es, now := t}

theorem boundary :
    byTime true [ballot] ⟨2,2⟩ = some unchanged ∧
    byTime true [ballot] ballot.time = some partialEnd ∧
    byTime true [ballot,{last with uid := 9}] cut = some partialEnd ∧
    byTime true [ballotAt ⟨0,9⟩] cut = some unchanged ∧
    byTime true [ballotAt ⟨1,0⟩] cut =
        some ⟨some (.act (ballotAt ⟨1,0⟩)),none,some second,none⟩ ∧
    byTime true [last] deadline = some ⟨some (.act last),none,some second,none⟩ ∧
    byTime true [later] cut = some unchanged ∧
    byTime false [] ⟨3,3⟩ = some unchanged ∧
    byTime false [] deadline = some ⟨some (.omission deadline),none,some second,none⟩ ∧
    byTime false [last] deadline = some unchanged ∧
    byTime false [later] cut = some ⟨some (.omission deadline),none,some second,none⟩ ∧
    byTime false [ballot] cut = some unchanged ∧
    run .commentary sheet (term .endDeal) silent =
        some ⟨some (.omission deadline),none,none,none⟩ := by
  repeat' first | apply And.intro | rfl

def requestOf (t : Moment) : Item (Key × Demand) := ⟨5,17,t,(7,b.answer)⟩
def demandAt := exercise .quotation sheet (term .use) seen

theorem rights :
    run .commentary promise (term .create) before = some ⟨none,none,some second,none⟩ ∧
    run .commentary promise (term .create) seen =
      some ⟨some (.act ballot),some b,some second,none⟩ ∧
    run .quotation promise (term .create) seen = none ∧
    run .quotation sheet (term .use) before = some unchanged ∧
    run .quotation sheet (term .use) seen =
      some ⟨some (.act ballot),some b,some second,some b.answer⟩ ∧
    demandAt (requestOf ⟨2,2⟩) = false ∧ demandAt (requestOf ballot.time) = true ∧
    demandAt (requestOf cut) = true ∧ demandAt (requestOf ⟨4,1⟩) = false ∧
    demandAt {requestOf cut with what := (8,b.answer)} = false ∧
    demandAt {requestOf cut with what := (7,{b.answer with byWhom := 30})} = false ∧
    demandAt {requestOf cut with what := (7,{b.answer with quantity := 14})} = false ∧
    demandAt {requestOf cut with deal := 18} = false ∧
    exercise .commentary promise (term .create) seen (requestOf cut) = false ∧
    run .quotation sheet (term .alter) seen =
      some ⟨some (.act ballot),some {b with units := 14},some second,none⟩ ∧
    run .commentary promise (term .create) silent =
      some ⟨some (.omission deadline),some b,some second,none⟩ ∧
    exercise .quotation sheet (term .use) silent (requestOf deadline) = true ∧
    current .quotation sheet (term .alter) silent = some (14,25) := by
  repeat' first | apply And.intro | rfl

def on (i : Incident) (e : Item Incident) :=
  current .commentary sheet {term .alter with content := i} {seen with entries := [e]}

theorem address :
    on (.vote 10 3) {ballot with deal := 18} = some (10,25) ∧
    on (.vote 10 3) {ballot with what := .vote 20 3} = some (10,25) ∧
    on (.vote 10 3) {ballot with what := .vote 10 4} = some (10,25) ∧
    on (.invoice 20 10 7) issued = some (14,25) ∧
    on (.invoice 20 10 7) {issued with what := .invoice 20 10 8} = some (10,25) ∧
    on (.invoice 20 10 8) {issued with what := .invoice 20 10 8} = none ∧
    on (.external 4) {ballot with what := .external 4} = some (14,25) ∧
    on (.external 4) {ballot with what := .external 5} = some (10,25) ∧
    on (.win 10 77) {ballot with what := .win 10 77} = some (14,25) ∧
    on (.win 10 77) {ballot with what := .win 20 77} = some (10,25) := by
  repeat' first | apply And.intro | rfl

def replaceSecond (c : Bond) := {sheet with two := c, opening := [b,c]}
def noPair (d : Document) := run .commentary d (term .endDeal) seen

theorem attacks :
    noPair (replaceSecond b) = none ∧
    noPair (replaceSecond {second with source := 2}) = none ∧
    noPair (replaceSecond {second with deal := 18}) = none ∧
    noPair (replaceSecond {second with debtor := 30}) = none ∧
    noPair (replaceSecond {second with units := 0}) = none ∧
    noPair {sheet with opening := [second,b]} = some totalEnd ∧
    noPair {sheet with opening := [b,second,{b with key := 9}]} = none ∧
    noPair {sheet with opening := [b,second,second]} = none ∧
    noPair promise = none ∧
    run .commentary sheet (term .create) seen = none ∧
    run .commentary promise (term .use) seen = none ∧
    run .commentary {sheet with revised := 10} (term .alter) seen = none ∧
    run .commentary {sheet with revised := 0} (term .alter) seen = none ∧
    run .commentary sheet {term .endDeal with agreed := false} seen = none ∧
    run .commentary sheet {term .endDeal with permitted := false} seen = none ∧
    run .commentary sheet (term .endDeal) {silent with full := .unknown} = none ∧
    run .commentary sheet (term .endDeal) {silent with full := .conflict} = none ∧
    byTime true [ballot,last] cut = none ∧
    byTime true [issued,ballot] cut = none ∧
    byTime true [ballot,{ballot with uid := 6}] cut = none ∧
    byTime true [ballot,later] cut = some partialEnd := by
  repeat' first | apply And.intro | rfl

def ask (c : Change) (b : Bond) :=
  claim .commentary sheet (term c) seen ⟨b.deal,b.key,b.answer⟩

theorem exact_claims :
    ask .endRight b = some false ∧ ask .endRight second = some true ∧
    ask .endDeal second = some false ∧ ask .endDeal third = some false ∧
    ask .endRight {second with units := 24} = some false ∧
    ask .alter b = some false ∧ ask .alter {b with units := 14} = some true ∧
    ask .alter third = some false ∧
    ask .use b = some true ∧
    claim .quotation sheet (term .use) before ⟨17,7,b.answer⟩ = some true ∧
    exercise .quotation sheet (term .use) before (requestOf before.now) = false ∧
    claim .commentary promise (term .create) before ⟨17,7,b.answer⟩ = some false ∧
    claim .commentary promise (term .create) seen ⟨17,7,b.answer⟩ = some true := by
  repeat' first | apply And.intro | rfl



def priorVote := {ballot with uid := 1, time := ⟨2,1⟩}
theorem incomplete :
    Window.atEnd .commentary (term .endRight) [ballot] deadline cut .unknown true = some .yes ∧
    Window.atEnd .commentary (term .endRight) [] deadline cut .unknown false = some .unknown ∧
    run .commentary sheet (term .endRight) {seen with entries := [ballot], full := .unknown} = none ∧
    byTime true [ballot] cut = some partialEnd ∧
    byTime true [priorVote,ballot] cut = some ⟨some (.act priorVote),none,some second,none⟩ ∧
    byTime true [priorVote,ballot] cut ≠ byTime true [ballot] cut := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.Conditions.Relation.Tests
