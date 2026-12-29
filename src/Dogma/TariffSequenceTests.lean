import Dogma.TariffSequenceFlow
import Dogma.TransferTariffTests



set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.Cession.TariffSequence.Tests
open Bank Bank.Price
open TransferTariff (Story)
open TransferTariff.Tests (story one cut refund)
open Mail.Trials (endDay)
open Cession.Trials (m)

def initial (a b : Nat) (xs : History) : Story :=
  let s := story a b xs
  {s with whole := {s.whole with localFee := 3}}

def original := TransferTariff.Tests.optional (initial 4 1 [one])
def pair : File := ⟨original,[]⟩
def required : File := ⟨initial 4 1 [one],[]⟩
def ordinary (n p o e : Nat) (k : Move := m) : Entry := ⟨.usual,some ⟨n,p,o,e,k,1⟩⟩



theorem mixed :
    evaluate pair .paragraph cut [] =
      some ⟨⟨0,0,103,105,0,105,2⟩,[ordinary 1 0 1 0],1,1⟩ ∧
    evaluate pair .paragraph endDay [] =
      some ⟨⟨0,0,103,105,1,104,1⟩,[ordinary 1 1 0 0],1,1⟩ ∧
    evaluate required .paragraph endDay [] =
      some ⟨⟨0,0,103,105,1,104,1⟩,[ordinary 2 1 1 0],1,1⟩ ∧
    evaluate pair .proposal endDay [] = evaluate required .paragraph endDay [] ∧
    evaluate ⟨TransferTariff.Tests.optional (initial 3 1 [one]),[]⟩ .paragraph endDay [] =
      some ⟨⟨0,0,103,104,1,103,0⟩,[ordinary 0 0 0 1],1,1⟩ := by
  repeat' first | apply And.intro | rfl

def remaining (s : Story) (n : Nat) : Story :=
  {s with old := {s.old with wire := {s.old.wire with amount := n},
                             credit := {s.old.credit with amount := n}}}

def again (r : Right) (k : Move) (dest id pos n g : Nat) (xs : History) : Further :=
  let x : Placement := ⟨r,k,⟨3,k.next,true,true,n⟩,{},1,true,110,dest⟩
  let line : Pair.Line :=
    ⟨⟨id,k,2,dest,n,⟨9,pos⟩⟩,⟨id+1,id,k,2,1,dest,n,⟨9,pos+1⟩,true⟩,
     Test.menu g,⟨id+1,k,2,1,g,2,true,true⟩⟩
  ⟨x,{Test.banks with move := k, current := dest},line,false,xs⟩

def second : Move := {m with id := 12, next := 7, date := ⟨6,1⟩}
def third : Move := {m with id := 13, next := 8, date := ⟨7,1⟩}
def returnTwo : Item Delivery := ⟨63,17,⟨11,1⟩,⟨12,7,2,.money 1,2⟩⟩
def next := again (issued original).prior second 130 61 3 25 2 [returnTwo]
def triple : File := ⟨remaining original 35,[next]⟩
def last := again (issued (attach original next)).prior third 140 71 5 15 0 []
def four : File := ⟨remaining original 20,[next,last]⟩

def paid : Result :=
  ⟨⟨0,0,103,107,3,104,1⟩,[ordinary 1 1 0 0,ordinary 2 2 0 0 second],2,2⟩

theorem actual :
    recipients triple = [3,6,7] ∧ (payments triple).map (fun l => l.credit.amount) = [35,40,25] ∧
    evaluate triple .paragraph endDay [] = some paid ∧
    recipients four = [3,6,7,8] ∧ (payments four).map (fun l => l.credit.amount) = [20,40,25,15] ∧
    evaluate four .paragraph endDay [] =
      some ⟨paid.cash,paid.claims ++ [ordinary 0 0 0 0 third],3,3⟩ := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Answer triple .paragraph endDay [] paid ∧
    (∀ z, Answer triple .paragraph endDay [] z ↔ z = paid) := by
  have eq : evaluate triple .paragraph endDay [] = some paid := rfl
  refine ⟨(evaluate_iff ..).mp eq,fun z => ?_⟩
  rw [← evaluate_iff,eq,Option.some.injEq,eq_comm]



theorem counterexample :
    ¬ ∀ (f : File) (t : Moment) (z : Result), 3 ≤ (recipients f).length →
      evaluate f .paragraph t [] = some z → (∀ e ∈ z.claims, Exact e) →
      z.cash.net ≤ z.cash.unsplit := by
  intro all
  have done : ∀ e ∈ paid.claims, Exact e := by
    intro e mem
    change e ∈ [ordinary 1 1 0 0,ordinary 2 2 0 0 second] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl <;> exact ⟨_,rfl,rfl,rfl⟩
  have bad : (104 : Int) ≤ 103 := all triple endDay paid (by decide) rfl done
  omega

def firstOK : Confirmation := ⟨m,6,120,⟨7,0⟩⟩
def secondOK : Confirmation := ⟨second,7,130,⟨8,0⟩⟩

theorem checks :
    evaluate triple .paragraph endDay [firstOK] = some {paid with unchecked := 1} ∧
    evaluate triple .paragraph endDay [firstOK,secondOK] = some {paid with unchecked := 0} ∧
    evaluate triple .paragraph endDay [firstOK,{secondOK with time := ⟨9,3⟩}] =
      some {paid with unchecked := 1} ∧
    evaluate triple .paragraph endDay [firstOK,{secondOK with holder := 6}] =
      some {paid with unchecked := 1} := by
  repeat' first | apply And.intro | rfl

def extra (g : Nat) (xs : History) :=
  again (issued original).prior second 130 61 3 25 g xs

def schedule (a b g : Nat) (xs ys : History) : File :=
  ⟨remaining (initial a b xs) 35, [extra g ys]⟩

def fromSecond (n : Nat) : Item Delivery :=
  {returnTwo with what := {returnTwo.what with units := n}}



theorem edges :
    evaluate (schedule 1 1 2 [] [fromSecond 1]) .paragraph endDay [firstOK,secondOK] =
      some ⟨⟨0,0,103,104,1,103,0⟩,[ordinary 0 0 0 0,ordinary 1 1 0 0 second],2,0⟩ ∧
    evaluate (schedule 1 1 1 [] []) .paragraph endDay [] =
      some ⟨⟨0,0,103,103,0,103,0⟩,[ordinary 0 0 0 0,ordinary 0 0 0 0 second],2,2⟩ ∧
    evaluate (schedule 0 1 1 [] []) .paragraph endDay [] =
      some ⟨⟨0,0,103,102,0,102,0⟩,[ordinary 0 0 0 0,ordinary 0 0 0 0 second],2,2⟩ ∧
    evaluate (schedule 1 1 2 [] [fromSecond 105]) .paragraph endDay [] =
      some ⟨⟨0,0,103,104,105,-1,0⟩,[ordinary 0 0 0 0,ordinary 1 1 0 104 second],2,2⟩ := by
  repeat' first | apply And.intro | rfl


theorem cross_payment :
    evaluate (schedule 4 1 2 [one] [fromSecond 3]) .paragraph endDay [] =
      some ⟨⟨0,0,103,107,4,103,0⟩,[ordinary 2 1 1 0,ordinary 2 2 0 1 second],2,2⟩ ∧
    evaluate (schedule 4 1 2 [refund 53 10 3 2] [returnTwo]) .paragraph endDay [] =
      some ⟨⟨0,0,103,107,4,103,0⟩,[ordinary 2 2 0 0,ordinary 2 2 0 0 second],2,2⟩ ∧
    evaluate triple .paragraph one.time [] =
      some ⟨⟨0,0,103,107,1,106,3⟩,[ordinary 1 1 0 0,ordinary 2 0 2 0 second],2,2⟩ ∧
    Cost.demand (Cost.pay second 1 2 0 0) 2 3 1 2 = true ∧
    Cost.demand (Cost.pay second 1 2 0 0) 2 7 1 2 = true ∧
    Cost.demand (Cost.pay second 1 2 0 0) 2 6 1 2 = false := by
  repeat' first | apply And.intro | rfl

def withNext (d : Further) : File := ⟨triple.first,[d]⟩
def factsAtSecond (a : Votes.Facts) := withNext {next with x := {next.x with facts := a}}
def ban := factsAtSecond {cashPartBan := true}
def consent := factsAtSecond {approvals := [⟨second,2,second.date,false⟩]}

theorem ground :
    titles triple ⟨6,1⟩ = true ∧ evaluate triple .paragraph ⟨6,1⟩ [] = none ∧
    evaluate (factsAtSecond {burden := true, divisible := false}) .paragraph endDay [] = some paid ∧
    titles ban endDay = false ∧ evaluate ban .paragraph endDay [firstOK,secondOK] = none ∧
    evaluate consent .paragraph endDay [] =
      some {paid with claims := [ordinary 1 1 0 0,⟨.outside,none⟩]} ∧
    evaluate (withNext {next with special := true}) .paragraph endDay [] =
      some {paid with claims := [ordinary 1 1 0 0,⟨.special,none⟩]} := by
  repeat' first | apply And.intro | rfl

def altered (n : Nat) (l : Pair.Line) :=
  {l with wire := {l.wire with amount := n}, credit := {l.credit with amount := n}}
def wrongParts : File :=
  ⟨remaining original 34,[{next with buyer := altered 26 next.buyer}]⟩
def samePerson := withNext (again (issued original).prior {second with next := 6} 130 61 3 25 2 [])
def sameAccount := withNext (again (issued original).prior second 120 61 3 25 2 [])
def wrongAccount := withNext {next with buyer :=
  {next.buyer with credit := {next.buyer.credit with number := 120}}}
def replay := withNext {next with refunds := [{returnTwo with uid := one.uid}]}
def reject (f : File) := evaluate f .paragraph endDay [] = none


theorem rejected :
    principal wrongParts = 100 ∧ titles wrongParts endDay = true ∧ reject wrongParts ∧
    reject wrongAccount ∧ reject sameAccount ∧ reject samePerson ∧
    reject (withNext {next with x := {next.x with r := original.x.r}}) ∧
    reject (withNext {next with x := {next.x with bargain := {next.x.bargain with quantity := 0}}}) ∧
    reject (withNext {next with buyer :=
      {next.buyer with credit := {next.buyer.credit with received := false}}}) ∧
    reject (withNext {next with buyer :=
      {next.buyer with invoice := {next.buyer.invoice with charged := 1}}}) ∧
    reject (withNext {next with buyer :=
      {next.buyer with credit := {next.buyer.credit with id := 52},
                       invoice := {next.buyer.invoice with posting := 52}}}) ∧
    reject replay ∧ reject (withNext {next with refunds := [one]}) ∧
    reject (withNext {next with refunds := [{returnTwo with time := one.time}]}) ∧
    reject (withNext {next with refunds := [{returnTwo with time := original.buyer.credit.booked}]}) := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.TariffSequence.Tests
