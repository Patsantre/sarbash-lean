import Dogma.SameAssetChanges


set_option autoImplicit false
namespace Dogma.Reserve.SameAsset.Tests
open Refunds (Case Resolution)

def at9 : Moment := ⟨9,0⟩
def deadline : Moment := ⟨10,0⟩
def past : Moment := ⟨10,1⟩
def stock : Thing := .shares 51
def series : Thing := .bonds 51
def goal : Need := ⟨2,stock⟩

def sample (sent due : Thing) (amount : Nat) (size : Nat := 5) : Case :=
  ⟨.automatic,.independent,
    ⟨⟨true,7,1,2,sent,77,81,deadline⟩,⟨7,1,2,sent,⟨1,3⟩,size⟩,
      ⟨77,1,2,due,amount,.delivery⟩,⟨2,2⟩,true,⟨7,81,deadline⟩,none⟩,
    none,.none⟩

def four := sample stock stock 4
def zero := sample stock stock 0
def oneBack : Resolution := ⟨⟨4,0,0,1,true⟩,2,1,0,1⟩
def onHold : Resolution := ⟨⟨0,0,5,0,false⟩,2,1,0,0⟩
def back (a : Thing) : Item Refunds.Receipt := ⟨91,7,past,⟨77,2,1,a,1,true⟩⟩
def run (a : Thing) := assess (sample a a 4) [] past ⟨2,a⟩


theorem kinds :
    run stock = some ⟨oneBack,0,4⟩ ∧ run series = some ⟨oneBack,0,4⟩ ∧
    run (.otherSecurity 51) = some ⟨oneBack,0,4⟩ ∧ run (.goods 51) = some ⟨oneBack,0,4⟩ ∧
    run (.individual 51) = none ∧ run (.money 51) = none ∧
    assess (sample (.shares 52) stock 4) [] past goal = none ∧
    assess (sample stock series 4) [] past goal = none ∧
    assess four [] at9 goal = some ⟨onHold,4,0⟩ ∧
    assess four [back (.shares 52)] past goal = some ⟨oneBack,0,4⟩ ∧
    assess four [back stock] past goal = some ⟨{oneBack with paid := 1, remaining := 0},0,4⟩ ∧
    assess (sample stock stock 5) [] past goal = some ⟨⟨⟨5,0,0,0,true⟩,2,1,0,0⟩,0,5⟩ := by
  repeat' first | apply And.intro | rfl



theorem zeros :
    InKind.covers zero.file past = true ∧
    InKind.returnFile zero [] past = some onHold ∧
    assess zero [] past goal = some ⟨onHold,0,0⟩ ∧
    assess four [] past goal = some ⟨oneBack,0,4⟩ ∧
    assess four [] at9 goal = some ⟨onHold,4,0⟩ ∧
    InKind.covers (sample stock stock 4 0).file past = false ∧
    InKind.covers {four.file with due := {four.file.due with debtor := 4}} past = false ∧
    InKind.covers {four.file with due := {four.file.due with basis := .payment}} past = false ∧
    assess {zero with discharge := some past} [] past goal =
      some ⟨⟨⟨0,0,0,5,true⟩,2,1,0,5⟩,0,0⟩ := by
  repeat' first | apply And.intro | rfl



theorem counterexample :
    ¬ (∀ (x : Case) (t : Moment) (n : Need) (y : Result),
        InKind.Itemized x.file t → Wants x.file n → Occasion x.mode x.file t →
        assess x [] t n = some y → y.shortfall = 0 → 0 < y.obtained) := by
  intro h
  have event : Occasion zero.mode zero.file past :=
    (use_iff ((InKind.exact ..).mp zeros.1) zero.mode zero.view).mp rfl
  exact Nat.lt_irrefl 0
    (h zero past goal ⟨onHold,0,0⟩ ((InKind.exact ..).mp zeros.1) ⟨rfl,rfl⟩ event rfl rfl)

def policy : Steps.Policy
  | 82 => some ⟨7,⟨1,1⟩,82,1,.free⟩
  | _ => none

def release : Steps.Entry := ⟨101,7,⟨3,1⟩,.event 82⟩
def send (a : Thing) : Steps.Entry := ⟨102,7,⟨3,2⟩,.money 82 ⟨2,1,1,a,true⟩⟩
def change (xs : Steps.History) (t : Moment) :=
  (InKind.changes four.file policy xs t).map fun b => (b.cash,b.payable,b.freed)


theorem schedule :
    change [release] ⟨3,1⟩ = some (5,1,0) ∧
    change [release,send stock] at9 = some (4,0,1) ∧
    change [release,send (.shares 52)] at9 = none ∧
    change [send stock] at9 = none ∧ change [release,send stock] deadline = none := by
  repeat' first | apply And.intro | rfl

def incoming : Item Steps.Credit := ⟨90,7,⟨1,3⟩,⟨1,2,5,stock,true⟩⟩

theorem receipt_check :
    verified four incoming [] past goal = some ⟨oneBack,0,4⟩ ∧
    verified four {incoming with what := {incoming.what with received := false}} [] past goal = none ∧
    verified four {incoming with what := {incoming.what with asset := .shares 52}} [] past goal = none ∧
    verified four {incoming with what := {incoming.what with recipient := 3}} [] past goal = none ∧
    verified four {incoming with what := {incoming.what with units := 4}} [] past goal = none ∧
    verified four incoming [] at9 goal = some ⟨onHold,4,0⟩ := by
  repeat' first | apply And.intro | rfl


theorem interest :
    assess four [] past ⟨2,.shares 52⟩ = some ⟨oneBack,0,0⟩ ∧
    assess four [] past ⟨2,.money 51⟩ = some ⟨oneBack,0,0⟩ ∧
    assess four [] past ⟨3,stock⟩ = some ⟨oneBack,0,0⟩ ∧
    assess (sample stock stock 7) [] past goal = some ⟨⟨⟨5,0,0,0,false⟩,2,1,0,0⟩,2,5⟩ ∧
    (assess (sample stock stock 7) [] past goal).map fulfilled = some false ∧
    (assess four [] past goal).map fulfilled = some true ∧
    (assess zero [] past goal).map fulfilled = some false := by
  repeat' first | apply And.intro | rfl

def eight := sample series series 8 10
def otherSeries := {eight with file := {eight.file with due := {eight.file.due with asset := .bonds 52}}}



theorem issues :
    assess (sample series series 10 10) [] past ⟨2,series⟩ =
      some ⟨⟨⟨10,0,0,0,true⟩,2,1,0,0⟩,0,10⟩ ∧
    assess eight [] past ⟨2,series⟩ = some ⟨⟨⟨8,0,0,2,true⟩,2,1,0,2⟩,0,8⟩ ∧
    assess otherSeries [] past ⟨2,series⟩ = none ∧
    Reserve.draw .automatic .independent otherSeries.file past = 0 ∧
    Refunds.decideOn otherSeries [] past = some ⟨⟨0,0,10,0,false⟩,2,1,0,0⟩ ∧
    Refunds.decideOn {otherSeries with discharge := some past} [] past =
      some ⟨⟨0,0,0,10,true⟩,2,1,0,10⟩ ∧
    assess {eight with file := {eight.file with funding := {eight.file.funding with asset := .bonds 52}}}
      [] past ⟨2,series⟩ = none := by
  repeat' first | apply And.intro | rfl

def exercise := {four with mode := Reading.exercise}
def directs : Order := ⟨7,77,2,past,false⟩
def byOrder (o : Order) := {exercise with file := {exercise.file with instruction := some o}}

theorem readings :
    assess exercise [] past goal = some ⟨onHold,4,0⟩ ∧
    assess (byOrder directs) [] deadline goal = some ⟨onHold,4,0⟩ ∧
    assess (byOrder directs) [] past goal = some ⟨oneBack,0,4⟩ ∧
    assess (byOrder {directs with author := 1}) [] past goal = some ⟨onHold,4,0⟩ ∧
    assess (byOrder {directs with setoffLetter := true}) [] past goal = some ⟨oneBack,0,4⟩ ∧
    assess {four with file := {four.file with born := past}} [] past goal = some ⟨onHold,4,0⟩ ∧
    assess {four with discharge := some at9} [] past goal =
      some ⟨⟨⟨0,0,0,5,true⟩,2,1,0,5⟩,4,0⟩ ∧
    assess {four with file := {four.file with trigger := ⟨7,82,deadline⟩}} [] past goal =
      some ⟨⟨⟨0,0,0,5,true⟩,2,1,0,5⟩,4,0⟩ := by
  repeat' first | apply And.intro | rfl



theorem exceptions :
    assess four [back stock,back stock] past goal = none ∧
    assess four [{back stock with time := at9}] past goal = none ∧
    assess four [{back stock with what := {(back stock).what with units := 2}}] past goal = none ∧
    assess {four with redirect := .unknown} [] past goal = none ∧
    assess {four with redirect := .agreed 78 ⟨78,1,2,stock,1,.delivery⟩ at9} [] past goal =
      some ⟨⟨⟨4,1,0,0,true⟩,2,1,0,0⟩,0,4⟩ ∧
    assess {four with redirect := .agreed 78 ⟨78,1,2,stock,1,.delivery⟩ past} [] past goal = none ∧
    Income.answer ⟨four,51,.includeFee,3,true,false,false⟩ [] past .negotiated = none := by
  repeat' first | apply And.intro | rfl



theorem collision :
    let a : Thing := .shares 52
    let x := restate four a
    let xs := [back a]
    assess four xs past goal = some ⟨oneBack,0,4⟩ ∧
    assess x (returns four.file a xs) past ⟨2,a⟩ = some ⟨oneBack,0,4⟩ ∧
    assess x xs past ⟨2,a⟩ = some ⟨{oneBack with paid := 1,remaining := 0},0,4⟩ ∧
    assess x xs past ⟨2,a⟩ ≠ assess four xs past goal := by
  exact ⟨rfl,rfl,rfl,by decide⟩

end Dogma.Reserve.SameAsset.Tests
