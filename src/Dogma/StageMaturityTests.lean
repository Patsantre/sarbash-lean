import Dogma.StageMaturityTimeline

set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 1200000
namespace Dogma.Exchange.Batch.StageMaturity.Tests
open ServiceStage
open StagePrices (Piece Act Tape proposal)

def day (d : Nat) : Moment := ⟨d,0⟩
def terms (k : Nat) : List Instalments.Piece := [⟨.terms,k,none,none⟩]
def sale (n p : Nat) (prices : List Nat) (ord : Sequence) : TierPrice.Table :=
  ⟨{supply := ⟨⟨81,505,55,.agreement,13,29,.doAct,.thing 44,n⟩,true,false,false,terms 81⟩,
    cash := ⟨82,505,55,.agreement,29,13,.doAct,.money 7,p⟩,divisiblePrice := true,
    conversion := .unknown,sequence := ord,due := day 4},prices⟩
def lot (ids : List Nat) : Piece := ⟨⟨81,13,29,.thing 44,ids.length⟩,ids⟩
def cash (n : Nat) : Piece := ⟨⟨82,29,13,.money 7,n⟩,[]⟩
def showAt (d : Nat) (p : Piece) : Item Piece := ⟨600+d,505,day d,p⟩
def receipt (d : Nat) (p : Piece) : Item Act := ⟨700+d,505,day d,.accepted p⟩
def returned (d n : Nat) : Item Act := ⟨700+d,505,day d,.returned (700+n)⟩



def ten := lot [1,2,3,4,5,6,7,8,9,10]
def first := showAt 2 ten
def advance (xs : Tape) : File :=
  ⟨sale 10 250 [25,25,25,25,25,25,25,25,25,25] .advance,terms 82,xs,fun _ => ⟨day 2,day 1⟩⟩
def trial (d : Nat) := advance [proposal first,receipt d ten]
def credit (d : Nat) := court (trial d) (day 4) (priceClaim (trial d).a.order 250)
def refusedTen : Item Refusal := ⟨890,505,day 3,⟨602,29⟩⟩
def replyAt (d : Nat) := response (advance [proposal first]) (day d) first
def buyerFirst : File :=
  ⟨sale 10 250 [25,25,25,25,25,25,25,25,25,25] .calendar,terms 82,
    [proposal (showAt 1 (cash 250)),receipt 2 (cash 250)],fun _ => ⟨day 3,day 4⟩⟩

theorem repeat942 :
    forecast (advance []) .seller true first = some .reversed ∧
    forecast (advance []) .seller false first = none ∧
    lead (advance []) .seller true first = none ∧
    lead (trial 3) .seller true first = some .reversed ∧
    lead (trial 3) .buyer true first = none ∧
    replyAt 4 none = some .pending ∧
    replyAt 2 (some refusedTen) = some .pending ∧
    replyAt 4 (some refusedTen) = some (.declined 890) ∧
    replyAt 4 (some {refusedTen with what := ⟨602,13⟩}) = none ∧
    credit 3 = some .pass ∧ credit 5 = some .insufficient ∧
    Evidence.conclude [3,5] (fun d => credit d == some .pass) = .unknown ∧
    lead buyerFirst .buyer true (showAt 1 (cash 250)) = some .reversed ∧
    ask buyerFirst (day 1) ten.ids = some .insufficient ∧
    ask buyerFirst (day 3) ten.ids = some .early ∧
    ask buyerFirst ⟨3,1⟩ ten.ids = some .pass := by
  repeat' first | apply And.intro | rfl


def changeTime (d : Nat) : File :=
  advance [proposal first,{receipt 3 ten with time := day d}]
theorem oneReceiptDate :
    court (changeTime 3) (day 4) (priceClaim (trial 3).a.order 250) = some .pass ∧
    court (changeTime 5) (day 4) (priceClaim (trial 3).a.order 250) = some .insufficient := by
  exact ⟨rfl,rfl⟩


def dates : Nat → Dates
  | 1 => ⟨day 10,day 2⟩
  | 2 => ⟨day 5,day 4⟩
  | _ => ⟨day 7,day 9⟩
def offered := showAt 1 (lot [1])
def note : Item Refusal := ⟨880,505,day 2,⟨601,29⟩⟩
def accident : Accident := ⟨true,true,true,true,false⟩
def warning : Item Signal := ⟨881,505,day 3,⟨81,29,3,accident⟩⟩
def info : News := some warning
def book (xs : Tape) : File :=
  ⟨sale 3 5 [2,1,2] .calendar,terms 82,proposal offered :: xs,dates⟩
def record (xs : Tape) : Episode := ⟨book xs,.seller,true,offered,note⟩
def paid (k : Nat) := record [receipt 4 (cash k)]
def full := paid 5
def inspectAt (e : Episode) (d : Nat) (a : News := info) := evaluate e (day d) a [2,3] 1

theorem cuts :
    response full.file (day 1) offered (some note) = some .pending ∧
    inspectAt full 1 = none ∧
    inspectAt full 2 = some ⟨false,false,0,0,0,0,[],.insufficient,.insufficient⟩ ∧
    inspectAt full 3 = some ⟨true,false,2,0,0,2,[],.insufficient,.insufficient⟩ ∧
    inspectAt full 4 = some ⟨true,false,0,0,0,0,[],.early,.amount⟩ ∧
    inspectAt full 6 = some ⟨true,false,0,0,0,0,[2],.early,.amount⟩ ∧
    inspectAt full 7 = some ⟨true,false,0,0,0,0,[2],.early,.amount⟩ ∧
    inspectAt full 8 = some ⟨true,false,0,0,0,0,[2,3],.pass,.amount⟩ ∧
    inspectAt full 8 none = some ⟨false,false,0,0,0,0,[2,3],.pass,.amount⟩ ∧
    inspectAt full 10 = some ⟨true,false,0,0,0,0,[2,3],.pass,.amount⟩ ∧
    inspectAt full 11 = some ⟨true,true,0,0,0,0,[1,2,3],.pass,.amount⟩ := by
  repeat' first | apply And.intro | rfl

theorem partialPrice :
    inspectAt (record []) 6 = some ⟨true,false,3,0,1,2,[],.insufficient,.insufficient⟩ ∧
    inspectAt (record []) 6 none = some ⟨false,false,3,0,1,0,[],.insufficient,.insufficient⟩ ∧
    inspectAt (record []) 10 = some ⟨true,false,5,0,3,2,[],.insufficient,.insufficient⟩ ∧
    inspectAt (record []) 11 none = some ⟨false,true,5,0,5,0,[],.insufficient,.insufficient⟩ ∧
    inspectAt (record []) 11 = some ⟨true,true,5,0,5,0,[],.insufficient,.insufficient⟩ := by
  repeat' first | apply And.intro | rfl

def view5 : View :=
  ⟨⟨0,5⟩,[],[⟨1,2,dates 1⟩,⟨2,1,dates 2⟩,⟨3,2,dates 3⟩]⟩

theorem attainable :
    Refused full (day 8) ∧ Whole full (day 8) warning ∧ Facts full.file (day 8) view5 ∧
    permits full.file view5 (day 8) (goodsClaim full.file.a.order 2) [2,3] := by
  obtain ⟨a,⟨v,eq,b⟩,w,h,k⟩ := (joint_iff full (day 8) info [2,3] 1).mp
    ⟨⟨true,false,0,0,0,0,[2,3],.pass,.amount⟩,rfl,rfl,rfl⟩
  have ev : warning = v := Option.some.inj eq
  have ew : view5 = w := Option.some.inj ((read_iff ..).mpr h)
  subst v; subst w
  exact ⟨a,b,h,k⟩

theorem exactly23 (ids : List Nat) :
    ask full.file (day 8) ids = some .pass ↔
      0 < ids.length ∧ EventKeys.Unique ids ∧ ∀ i ∈ ids, i = 2 ∨ i = 3 := by
  rw [selection_iff attainable.2.2.1 rfl,show collect full.file view5 (day 8) = [2,3] from rfl]
  simp

def request (k : Nat) := ask (paid k).file (day 8)
theorem attackPrefix :
    court full.file (day 8) (goodsClaim full.file.a.order 2) = some .early ∧
    availableIds full.file (day 8) = some [2,3] ∧
    request 5 [1,2] = some .early ∧ request 5 [1,3] = some .early ∧
    request 5 [2,3] = some .pass ∧ request 5 [3,2] = some .pass ∧
    request 5 [2] = some .pass ∧ request 5 [3] = some .pass ∧
    request 5 [] = some .amount ∧ request 5 [2,2] = some .amount ∧
    request 5 [0] = some .amount ∧ request 5 [4] = some .amount ∧
    ask full.file (day 7) [3] = some .early ∧ ask full.file ⟨7,1⟩ [3] = some .pass ∧
    request 4 [2,3] = some .insufficient ∧ request 4 [3] = some .insufficient ∧
    request 4 [2] = some .pass ∧ request 3 [2] = some .pass ∧
    request 2 [2] = some .insufficient := by
  repeat' first | apply And.intro | rfl

def reversed := book [receipt 4 (cash 5), returned 8 4]
def delivered := book [receipt 4 (cash 3),receipt 6 (lot [3])]
theorem attackCredit :
    ask reversed ⟨7,1⟩ [2,3] = some .pass ∧ ask reversed (day 8) [2,3] = some .insufficient ∧
    ask (book [proposal (showAt 4 (cash 5))]) (day 8) [2,3] = some .insufficient ∧
    ask (book [receipt 4 (cash 6)]) (day 8) [2,3] = none ∧
    ask delivered (day 8) [3] = some .amount ∧
    ask delivered (day 8) [2] = some .insufficient ∧
    ask (book [receipt 4 (cash 5),receipt 6 (lot [3])]) (day 8) [2] = some .pass ∧
    courtIds full.file (day 8) {goodsClaim full.file.a.order 2 with against := 29} [2,3] =
      some .wrongParty ∧
    courtIds full.file (day 8) (goodsClaim full.file.a.order 1) [2,3] = some .amount := by
  repeat' first | apply And.intro | rfl

def checkRisk (v : Item Signal) := warned full (day 8) (some v)
def testReply (u : Item Refusal) := refused {full with reply := u} (day 8)
theorem attackTime :
    testReply note = true ∧ testReply {note with time := day 1} = false ∧
    testReply {note with what := ⟨601,13⟩} = false ∧ testReply {note with deal := 506} = false ∧
    testReply {note with what := ⟨602,29⟩} = false ∧ testReply {note with uid := 704} = false ∧
    testReply {note with time := day 5} = false ∧
    checkRisk warning = true ∧ checkRisk {warning with time := day 2} = false ∧
    checkRisk {warning with time := day 1} = false ∧
    checkRisk {warning with time := day 5} = false ∧
    checkRisk {warning with uid := 880} = false ∧ checkRisk {warning with uid := 704} = false ∧
    checkRisk {warning with deal := 504} = false ∧
    checkRisk {warning with what := {warning.what with debt := 82}} = false ∧
    checkRisk {warning with what := {warning.what with customer := 13}} = false ∧
    checkRisk {warning with what := {warning.what with units := 1}} = false ∧
    checkRisk {warning with what := {warning.what with cause :=
      {accident with notReplaceableInTime := false,feared := true}}} = false ∧
    warned full (day 2) info = false ∧ warned full (day 3) info = true := by
  repeat' first | apply And.intro | rfl



def cashOffer := showAt 1 (cash 2)
def cashStory : Episode :=
  ⟨{book [] with xs := [proposal cashOffer,{receipt 2 (cash 5) with time := ⟨2,1⟩}]},
    .buyer,true,cashOffer,{note with what := ⟨601,13⟩}⟩

theorem rejectedPayment :
    lead cashStory.file .buyer true cashOffer = some .reversed ∧
    inspectAt cashStory 2 = some ⟨false,false,0,0,0,0,[],.insufficient,.insufficient⟩ ∧
    inspectAt cashStory 3 = some ⟨true,false,0,0,0,0,[],.early,.amount⟩ ∧
    inspectAt cashStory 8 = some ⟨true,false,0,0,0,0,[2,3],.pass,.amount⟩ ∧
    inspectAt {cashStory with willing := false} 8 = none := by
  repeat' first | apply And.intro | rfl



def third := record [receipt 4 (lot [3])]
def claimPrice (d m : Nat) :=
  (evaluate third (day d) info [2] m).map fun y => (y.earnedDue,y.seller)
def held : Episode :=
  {record [] with file := {book [] with a := sale 3 5 [2,1,2] .afterAll}}
def waitForAll (m : Nat) : File :=
  let a := sale 3 5 [2,1,2] .advance
  {book [receipt 4 (cash m)] with a := {a with base := {a.base with awaitWhole := true}}}

theorem attackOrder :
    claimPrice 9 2 = some (0,.early) ∧
    claimPrice 10 2 = some (2,.pass) ∧ claimPrice 10 3 = some (2,.insufficient) ∧
    inspectAt held 8 = some ⟨true,false,0,0,0,0,[],.insufficient,.insufficient⟩ ∧
    ask (waitForAll 4) (day 8) [2] = some .early ∧
    ask (waitForAll 5) (day 8) [2] = some .pass := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Batch.StageMaturity.Tests
