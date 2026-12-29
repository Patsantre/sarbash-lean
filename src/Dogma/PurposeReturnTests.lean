import Dogma.PurposeReturnLaw

set_option autoImplicit false
namespace Dogma.Sale.PurposeReturn.Tests

def votes (i : Key) : Origin.Assembly := ⟨10,20,[],i,[⟨10,i⟩,⟨20,i⟩]⟩
def paper (text : Wording) : Item Document :=
  ⟨4,7,⟨3,1⟩,⟨⟨1,terms⟩,text,votes 4⟩⟩
def cancel := paper .rescindSale
def returned : Item ActionOnAsset := {hand 5 with uid := 55}
def second : Item ActionOnAsset := {hand 6 with uid := 66}


def story (text : Wording) : File :=
  ⟨Signed.book,{Signed.file with atTime := ⟨3,2⟩},none,some (paper text),[returned]⟩
def closed := story .rescindSale
def confirmed := story .acknowledgePerformance
def atCut (t : Moment) (f : File := closed) : File :=
  {f with sale := {f.sale with atTime := t}}
def byPos (i : Nat) := atCut ⟨3,i⟩
def events (xs : List (Item Delivery)) (f : File := closed) :=
  {f with sale := {f.sale with events := xs}}

def event : Stamp := ⟨4,7,⟨3,1⟩,()⟩
def backDebt : Bond := ⟨4,7,4,.derived 1,20,10,.doAct,.thing 6,1⟩
def exchange := some (transfer terms,fee terms)
def paid : View := ⟨⟨1,0,0⟩,⟨5,0,0⟩,some (transfer terms),none,exchange,none,20,.noGround⟩
def waiting : View := ⟨⟨1,0,0⟩,⟨5,0,0⟩,some (transfer terms),some event,none,none,20,.owed backDebt⟩
def done : View := {waiting with owner := 10, back := .performed backDebt returned}

theorem one_change :
    closed = {confirmed with paper := some cancel} ∧
    cancel = {paper .acknowledgePerformance with what :=
      {(paper .acknowledgePerformance).what with text := .rescindSale}} ∧
    evaluate confirmed = some paid ∧ evaluate closed = some waiting ∧
    evaluate {closed with paper := none} = some paid ∧
    evaluate {closed with paper := none, acts := []} = some paid := by
  repeat' first | apply And.intro | rfl

theorem timeline :
    evaluate (atCut ⟨1,0⟩) = none ∧
    evaluate (atCut ⟨1,1⟩) = some ⟨⟨0,1,0⟩,⟨0,5,0⟩,none,none,exchange,
      some (transfer terms),10,.noGround⟩ ∧
    evaluate (atCut ⟨2,1⟩) = some {paid with price := ⟨0,5,0⟩} ∧
    evaluate (atCut ⟨2,2⟩) = some paid ∧
    evaluate (byPos 0) = some paid ∧ evaluate (byPos 1) = some waiting ∧
    evaluate (byPos 2) = some waiting ∧ evaluate (byPos 4) = some waiting ∧
    evaluate (byPos 5) = some done ∧ evaluate (byPos 6) = some done ∧
    done.back.unpaid = none := by
  repeat' first | apply And.intro | rfl



theorem balances_insufficient :
    ¬ ∃ infer : Account → Account → Option Bond → Person → Option Bond,
      ∀ f v, evaluate f = some v →
        infer v.goods v.price v.acquiredFrom v.owner = v.back.unpaid := by
  rintro ⟨infer,h⟩
  have old := h confirmed paid rfl
  have later := h closed waiting rfl
  have bad : (none : Option Bond) = some backDebt := old.symm.trans later
  cases bad

def withPaper (x : Item Document) := evaluate {closed with paper := some x}
def withText (x : Document) := withPaper {cancel with what := x}

theorem document_identity :
    withPaper {cancel with deal := 8} = some paid ∧
    withText {cancel.what with target := ⟨2,terms⟩} = some paid ∧
    withText {cancel.what with target := ⟨1,{terms with origin := 90}⟩} = some paid ∧
    withText {cancel.what with target := ⟨1,{terms with articleKey := 12}⟩} = some paid ∧
    withText {cancel.what with signatures := {votes 4 with votes := [⟨10,4⟩]}} = some paid ∧
    withText {cancel.what with signatures := {votes 4 with votes := [⟨10,4⟩,⟨20,3⟩]}} = some paid ∧
    withText {cancel.what with signatures := ⟨10,30,[],4,[⟨10,4⟩,⟨30,4⟩]⟩} = some paid ∧
    withText {cancel.what with signatures := votes 9} = some paid ∧
    withPaper {cancel with time := ⟨1,1⟩} = some paid ∧
    withPaper {cancel with time := ⟨2,2⟩} = none ∧
    evaluate {closed with drafts := [⟨1,{terms with origin := 90}⟩]} = none ∧
    evaluate {closed with drafts := Signed.book ++ Signed.book} = none := by
  repeat' first | apply And.intro | rfl

def checkBack (x : Item ActionOnAsset) := evaluate {byPos 6 with acts := [x]}
def twice (i : Nat) := evaluate {byPos i with acts := [returned,second]}

theorem reject_returns :
    twice 4 = some waiting ∧ twice 5 = some done ∧ twice 6 = none ∧
    checkBack {returned with deal := 8} = none ∧
    checkBack {returned with what := ⟨20,7,.giveBack,10⟩} = none ∧
    checkBack {returned with what := ⟨20,6,.giveBack,11⟩} = none ∧
    checkBack {returned with what := ⟨10,6,.giveBack,20⟩} = none ∧
    checkBack {returned with time := ⟨3,1⟩} = none ∧
    checkBack {returned with time := ⟨3,0⟩} = none ∧
    checkBack {returned with uid := 2} = none ∧
    checkBack {returned with uid := 4} = none ∧
    evaluate (atCut ⟨3,5⟩ confirmed) = none ∧
    evaluate {byPos 0 with acts := [{returned with time := ⟨3,0⟩}]} = none := by
  repeat' first | apply And.intro | rfl

def another := {give with uid := 98, time := ⟨2,3⟩}
def add (a : Item Delivery) := evaluate (events [give,pay,a])

theorem identity_and_payment :
    add another = none ∧ add {another with deal := 8} = none ∧
    add {another with what := {give.what with forKey := 9}} = none ∧
    add {another with what := pay.what} = some {waiting with price := ⟨5,0,5⟩} ∧
    add {another with time := ⟨3,3⟩} = some waiting ∧
    evaluate (atCut ⟨3,3⟩ (events [give,pay,{another with time := ⟨3,3⟩}])) = none ∧
    evaluate (events [{give with uid := 4},pay]) = none ∧
    evaluate (events [{give with what := {give.what with units := 2}},pay]) = none ∧
    evaluate (events [give]) = some {waiting with price := ⟨0,5,0⟩} := by
  repeat' first | apply And.intro | rfl

def out : View := {waiting with acquiredFrom := none, owner := 10, back := .outsideExample}
def reserved (i : Nat) := {closed with paymentDeadline := some ⟨2,i⟩}

theorem no_title :
    evaluate (atCut ⟨3,0⟩ (events [pay])) =
      some ⟨⟨0,1,0⟩,⟨5,0,0⟩,none,none,exchange,some (transfer terms),10,.noGround⟩ ∧
    evaluate (events [pay]) = some {out with goods := ⟨0,1,0⟩} ∧
    evaluate (events []) = some {out with goods := ⟨0,1,0⟩, price := ⟨0,5,0⟩} ∧
    evaluate (atCut ⟨3,5⟩ (events [pay])) = none ∧
    evaluate (atCut ⟨2,1⟩ (reserved 2)) = some
      {paid with acquiredFrom := none, price := ⟨0,5,0⟩, owner := 10} ∧
    evaluate (events [give] (reserved 2)) = some {out with price := ⟨0,5,0⟩} ∧
    evaluate (reserved 1) = some out ∧ evaluate (reserved 2) = some waiting ∧
    evaluate (atCut ⟨3,5⟩ (reserved 1)) = none := by
  repeat' first | apply And.intro | rfl

def part (k pos n : Nat) : Item Delivery :=
  ⟨k,7,⟨2,pos⟩,{pay.what with units := n}⟩



theorem split_price :
    let xs := [give,part 30 2 2,part 31 3 3]
    evaluate (events xs (reserved 2)) = some out ∧
    evaluate (events xs (reserved 3)) = some waiting ∧
    evaluate (atCut ⟨2,2⟩ (events xs (reserved 3))) = some
      {paid with price := ⟨2,3,0⟩, acquiredFrom := none, owner := 10} ∧
    evaluate (events [give,part 30 2 2] (reserved 3)) = some
      {out with price := ⟨2,3,0⟩} := by
  repeat' first | apply And.intro | rfl



theorem projection_limit :
    archive (reserved 1) event = archive (reserved 2) event ∧
    Signed.HandBack.decideFile (archive (reserved 1) event) =
      some (⟨20,some backDebt,false⟩,.waiting) ∧
    (evaluate (reserved 1)).map (·.back) = some .outsideExample ∧
    (evaluate (reserved 2)).map (·.back) = some (.owed backDebt) := by
  repeat' first | apply And.intro | rfl

end Dogma.Sale.PurposeReturn.Tests
