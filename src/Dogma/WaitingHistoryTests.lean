import Dogma.WaitingHistory
import Dogma.AuthorityPresentedTests



set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Dogma.WaitingHistory.Tests
open Verification Verification.CitizenWait Verification.CitizenWait.Share
open Verification.CitizenWait.Share.Ranges Verification.CitizenWait.Share.Ranges.Presented
open Examples (file pay atDay six eight bond)
open Ranges.Tests (pre post first page waiting ended clear)
open Presented.Tests (grant act)
open Redress.Delay (openAt)

def firstTime : Moment := ⟨5,1⟩
def earlier30 := {pay 30 with uid := 50, time := firstTime}
def prior := posted (file false) earlier30 eight true
def pair : Book :=
  ⟨grant 60,Ranges.Tests.split,true,file false,[earlier30,pay 30],[],[act 79]⟩

theorem twoReceipts :
    Suitable pair.file earlier30 eight ∧ Suitable pair.file (pay 30) eight ∧
    earlier30.time.earlier (pay 30).time = true ∧ earlier30.uid ≠ (pay 30).uid ∧
    Trace.Admissible [earlier30,pay 30] ∧
    authority pair.file earlier30 true = true ∧ authority pair.file (pay 30) true = true ∧
    balance (Company.proposed pair.file.p) eight pair.receipts = ⟨60,40,0⟩ ∧
    prior.calendar.stops = [(⟨0,30⟩,firstTime)] ∧
    (Company.proposed prior.p).direct (pay 30) = true ∧
    Current prior 79 eight (act 79) ∧ ¬Confirmed pair.reading prior 79 eight ∧
    menu prior eight = [] ∧
    Presented.read pair.paper pair.reading true prior (pay 30) [] 79 true eight = none ∧
    held pair.paper pair.reading true prior (pay 30) [] 79 true eight pair.statements = none ∧
    Statements.protection pair.paper pair.reading true prior (pay 30) [] 79 true eight
      pair.statements = none ∧
    Admissible pair 79 true eight ∧
    (pair.dates true eight).stops = [(⟨0,30⟩,firstTime),(⟨30,60⟩,six)] ∧
    run pair 79 true eight = some ⟨waiting,.yes,some true⟩ := by
  have gap : ¬Confirmed pair.reading prior 79 eight := by
    rw [←confirmed_iff]
    exact Bool.eq_false_iff.mp rfl
  exact ⟨(matchAt_iff ..).mp rfl,(matchAt_iff ..).mp rfl,rfl,by decide,
    (Trace.ordered_iff ..).mp rfl,rfl,rfl,rfl,rfl,rfl,(facts_iff ..).mp rfl,gap,
    rfl,rfl,rfl,rfl,(check_iff ..).mp rfl,rfl,rfl⟩

def unitDebt := {bond with object := .thing 17, units := 1}
def unitFile := {file false with g.debt := unitDebt,p.bond := unitDebt,calendar.debt := unitDebt}
def unitPaper : Paper := ⟨unitFile.g,[some ⟨0,1⟩],.no⟩
def handover := {pay 1 with time := atDay 9, what.object := .thing 17}
def observed := {act 0 pre with debt := unitDebt}
def item : Book := ⟨unitPaper,.whole,false,unitFile,[handover],[],[observed]⟩
def openThing : Finding := ⟨⟨0,1,0⟩,Examples.moves,some false⟩

theorem oneThing :
    menu unitFile pre = Examples.moves ∧ evaluate unitFile 0 pre = some false ∧
    Current unitFile 0 pre observed ∧
    Applicable .whole unitFile handover 0 true pre ∧
    MayWait .whole unitFile handover 0 true pre ∧
    Overdue (posted unitFile handover pre true).calendar 0 pre ∧
    Written unitPaper 0 ∧
    Presented.read unitPaper .whole false unitFile handover [] 0 true pre = none ∧
    held unitPaper .whole false unitFile handover [] 0 true pre [observed] = none ∧
    Statements.protection unitPaper .whole false unitFile handover [] 0 true pre [observed] = none ∧
    Admissible item 0 true pre ∧ run item 0 true pre = some ⟨openThing,.yes,some true⟩ := by
  have right : Right unitFile pre := (canDefer_iff ..).mp rfl
  have allowed : MayWait .whole unitFile handover 0 true pre :=
    ⟨by decide,(Ranges.right_iff ..).mp right⟩
  exact ⟨rfl,rfl,(facts_iff ..).mp rfl,(eligible_iff ..).mp rfl,allowed,
    (Redress.Delay.debtor_iff ..).mp rfl,(inside_iff ..).mp rfl,
    rfl,rfl,rfl,(check_iff ..).mp rfl,rfl⟩

def withReports := {pair with statements := [act 69 pre,act 69,act 79,act 80]}
def afterFirst : Finding := ⟨⟨30,70,0⟩,Examples.moves,some false⟩
def before : Finding := ⟨⟨0,100,0⟩,Examples.moves,some false⟩



theorem sameHistory :
    series withReports [(29,firstTime),(30,firstTime),(59,six),(60,six),(69,pre),
      (69,eight),(79,eight),(80,eight),(90,eight),(100,eight),(79,eight)] =
      [(true,[some ⟨⟨⟨30,70,0⟩,[],some false⟩,.unknown,none⟩,
       some ⟨afterFirst,.unknown,none⟩,some ⟨clear,.unknown,none⟩,
       some ⟨waiting,.unknown,none⟩,some ⟨waiting,.yes,some true⟩,
       some ⟨ended,.yes,some false⟩,some ⟨waiting,.yes,some true⟩,
       some ⟨ended,.yes,some false⟩,some ⟨waiting,.unknown,none⟩,none,
       some ⟨waiting,.yes,some true⟩])] := by rfl



theorem notLump :
    run pair 29 true firstTime = some ⟨⟨⟨30,70,0⟩,[],some false⟩,.unknown,none⟩ ∧
    run {pair with receipts := [pay 60]} 29 true firstTime = some ⟨before,.unknown,none⟩ ∧
    openAt (pair.dates true eight) 29 (atDay 5) = true ∧
    openAt (pair.dates true eight) 29 firstTime = false ∧
    openAt (pair.dates true eight) 30 firstTime = true ∧
    openAt (pair.dates true eight) 30 six = false ∧
    run pair 79 true eight = run {pair with receipts := [pay 60]} 79 true eight := by
  repeat' first | apply And.intro | rfl

def unitStory := {item with statements := [observed,{observed with observed := eight}]}

theorem wholeCycle :
    series unitStory [(0,pre),(0,eight),(0,atDay 9),(1,pre)] =
      [(true,[some ⟨openThing,.yes,some true⟩,some ⟨⟨⟨0,1,0⟩,[],some true⟩,.yes,some false⟩,
        some ⟨⟨⟨1,0,0⟩,[],some false⟩,.unknown,none⟩,none])] ∧
    (unitStory.dates true (atDay 9)).stops = [(⟨0,1⟩,atDay 9)] ∧
    run {item with receipts := []} 0 true pre = some ⟨openThing,.yes,some true⟩ ∧
    run {item with reading := .portions .yes (fun _ => [some ⟨0,1⟩])} 0 true pre = none ∧
    run {item with paper.divisible := .unknown} 0 true pre = none ∧
    run {item with paper.divisible := .conflict} 0 true pre = none ∧
    run {item with paper.terms := [some ⟨0,2⟩]} 0 true pre = none ∧
    run {item with receipts := [{handover with what.object := .thing 18}]} 0 true (atDay 9) = none ∧
    run {item with receipts := [{handover with what.units := 2}]} 0 true (atDay 9) = none ∧
    run {item with receipts := [handover,{handover with uid := 52,time := atDay 10}]}
      0 true (atDay 10) = none ∧
    run {item with statements := [observed,{observed with withheld := false}]} 0 true pre =
      some ⟨openThing,.conflict,none⟩ := by
  repeat' first | apply And.intro | rfl

def remark (cs : List Conduct) := run {pair with statements := cs} 79 true eight
def positive := act 79
def denies := {positive with awaitingProof := false}
def released := {positive with withheld := false}



theorem evidence :
    remark [] = some ⟨waiting,.unknown,none⟩ ∧
    remark [denies] = some ⟨waiting,.no,none⟩ ∧
    remark [positive,denies] = some ⟨waiting,.conflict,none⟩ ∧
    remark [denies,positive,positive] = some ⟨waiting,.conflict,none⟩ ∧
    remark [denies,released] = some ⟨waiting,.conflict,none⟩ ∧
    remark [positive,positive] = some ⟨waiting,.yes,some true⟩ ∧
    remark [act 80,act 79 pre,act 79 post,{positive with document := 36},
      {positive with debt.key := 72},{positive with payee := 4}] =
      some ⟨waiting,.unknown,none⟩ ∧
    remark [positive,{denies with document := 36},{denies with payee := 4},
      {denies with unit := 80},{denies with observed := post}] =
      some ⟨waiting,.yes,some true⟩ ∧
    run {pair with statements := [act 59]} 59 true eight = some ⟨clear,.yes,none⟩ ∧
    run {pair with file.calendar.due := eight} 79 true eight = some ⟨waiting,.yes,none⟩ := by
  repeat' first | apply And.intro | rfl

def substitute (e : Item Delivery) := {pair with receipts := [earlier30,e]}
def checkSecond (e : Item Delivery) := run (substitute e) 79 true eight

theorem badLog :
    checkSecond {pay 30 with uid := 50} = none ∧
    checkSecond {pay 30 with uid := 35} = none ∧
    checkSecond {pay 30 with uid := 42} = none ∧
    run (substitute {pay 30 with uid := 42}) 79 true pre = some ⟨waiting,.unknown,none⟩ ∧
    checkSecond {pay 30 with time := firstTime} = none ∧
    run {pair with receipts := [pay 30,earlier30]} 79 true eight = none ∧
    checkSecond {pay 30 with what.recipient := 4} = none ∧
    checkSecond {pay 30 with what.object := .money 2} = none ∧
    checkSecond {pay 30 with what.forKey := 72} = none ∧
    checkSecond (pay 0) = none ∧
    run {pair with file := prior} 79 true eight = none ∧
    run {pair with receipts := earlier30 :: pay 30 :: [{pay 1 with uid := 52,time := pre}]}
      79 true eight = none ∧
    checkSecond (pay 80) = some ⟨⟨⟨100,0,10⟩,[],some false⟩,.yes,none⟩ ∧
    ((substitute (pay 80)).dates true eight).stops = [(⟨0,30⟩,firstTime),(⟨30,100⟩,six)] := by
  repeat' first | apply And.intro | rfl

def expires := {(file false).g with expires := some six,endVisible := false}
def limited := {pair with file.g := expires,paper.grant := expires}
def versions (ev : Evidence) := {pair with file.p.authenticSignature := ev}

theorem atReceipt :
    authority limited.file earlier30 true = true ∧
    authority limited.file (pay 30) true = false ∧
    (limited.dates true eight).stops = [(⟨0,30⟩,firstTime)] ∧
    run limited 59 true eight = some ⟨afterFirst,.unknown,none⟩ ∧
    series (versions .unknown) [(29,firstTime),(79,eight)] =
      [(false,[some ⟨before,.unknown,none⟩,some ⟨before,.yes,some true⟩]),
       (true,[some ⟨⟨⟨30,70,0⟩,[],some false⟩,.unknown,none⟩,
              some ⟨waiting,.yes,some true⟩])] ∧
    series (versions .conflict) [(79,eight)] = [] := by
  repeat' first | apply And.intro | rfl

def missing59 := {grant 60 with terms := [some ⟨0,59⟩,some ⟨60,100⟩]}



theorem paperScope :
    run {pair with paper := missing59} 79 true firstTime = some ⟨afterFirst,.unknown,none⟩ ∧
    run {pair with paper := missing59} 79 true six = none ∧
    run {pair with paper := grant 61} 60 true pre = none ∧
    run {pair with paper := grant 61} 79 true eight = some ⟨waiting,.yes,some true⟩ ∧
    run {pair with paper.grant.document := 36} 79 true eight = none ∧
    run {pair with paper.grant.representative := 4} 79 true eight = none ∧
    run {pair with paper.grant.debt.units := 99} 79 true eight = none ∧
    run {pair with paper.divisible := .no,reading := .whole} 79 true eight = none ∧
    run {pair with reading := Ranges.Tests.marked [some ⟨60,70⟩,none]} 79 true pre =
      some ⟨waiting,.unknown,none⟩ ∧
    run {pair with reading := Ranges.Tests.marked [some ⟨60,70⟩,none]} 79 true eight = none ∧
    run {pair with reading := Ranges.Tests.marked [some ⟨60,70⟩,some ⟨79,90⟩]} 79 true eight =
      some ⟨ended,.yes,some false⟩ := by
  repeat' first | apply And.intro | rfl



def at69 (a : Company.Notice) :=
  run {withReports with file.notices := [a],reading := Ranges.Tests.marked page} 69 true eight

theorem details :
    at69 first = some ⟨ended,.yes,some false⟩ ∧
    at69 {first with entry.what.method := .sealed} = some ⟨ended,.yes,some false⟩ ∧
    at69 {first with entry.what.method := .selfReport} = some ⟨waiting,.yes,some true⟩ ∧
    at69 {first with document := 36} = some ⟨waiting,.yes,some true⟩ ∧
    at69 {first with entry.what.who := 4} = some ⟨waiting,.yes,some true⟩ ∧
    at69 {first with entry.what.byWhom := 4} = some ⟨waiting,.yes,some true⟩ ∧
    at69 {first with entry.what.addressedTo := 4} = some ⟨waiting,.yes,some true⟩ ∧
    at69 {first with entry.what.forKey := 72} = some ⟨waiting,.yes,some true⟩ ∧
    at69 {first with entry.time := post} = some ⟨waiting,.yes,some true⟩ ∧
    at69 {first with entry.uid := 50} = none ∧
    run {pair with file.p.agreementNames := [4]} 79 true eight =
      some ⟨waiting,.yes,some true⟩ ∧
    run {pair with file.p.agreementNames := [3]} 79 true eight =
      some ⟨ended,.yes,some false⟩ ∧
    run {pair with file.p.handedByPrincipal := true} 79 true eight =
      some ⟨ended,.yes,some false⟩ ∧
    run {pair with file.p.lawException := true} 79 true eight =
      some ⟨ended,.yes,some false⟩ := by
  repeat' first | apply And.intro | rfl

def pause := {pair with gaps := [⟨eight,post⟩],statements := [act 79,act 79 post]}
theorem readings :
    run pause 79 true eight = some ⟨Ranges.Tests.interrupted,.yes,some false⟩ ∧
    run {pause with needReady := false} 79 true eight = some ⟨waiting,.yes,some true⟩ ∧
    run pause 79 true post = some ⟨waiting,.yes,some true⟩ ∧
    run {pair with reading := .whole} 79 true eight = some ⟨ended,.yes,some false⟩ ∧
    run {pair with file := file true,paper.grant := (file true).g} 79 true eight =
      some ⟨waiting,.yes,some true⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.WaitingHistory.Tests
