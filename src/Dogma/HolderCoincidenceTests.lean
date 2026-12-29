import Dogma.HolderCoincidenceClaim
import Dogma.PluralPayoutTests

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
namespace Dogma.Plural.HolderCoincidence.Tests
open Active External
open Active.Trials (wire)
open External.Schedule.Expense (Request duty)
open Payout.Tests (two pair single second withCash cut)

def proved (r : Request) : Record := ⟨r,.exactMarks,.yes,[]⟩
def five := Payout.Tests.first
def seven := wire 32 21 7 10 2 10
def atOnce (r : Request) := withCash r [five,seven]
def tie := proved (atOnce two)
def reverseTie := proved (withCash two [seven,five])
def whole : Payout.Answer :=
  ⟨⟨12,12,0,0⟩,some (.ordinary ⟨⟨12,2⟩,[11],⟨12,2⟩,⟨12,2⟩⟩)⟩



theorem payout55 :
    rows tie.r=[five,{second with time:=five.time}] ∧
    five.time=seven.time ∧ five.uid≠seven.uid ∧
    ticks tie.r.x.c 10 20=some 5 ∧ ticks tie.r.x.c 10 21=some 7 ∧
    Trace.ordered (rows tie.r)=false ∧ External.valid tie.r.x=false ∧
    Payout.run tie.r=none ∧ Payout.run reverseTie.r=none ∧
    Payout.run (atOnce Payout.Tests.divided)=none ∧ Payout.run two=some whole := by
  repeat' first | apply And.intro | rfl | decide

theorem bothOrders :
    Within (rows tie.r) [five,seven] ∧ Within (rows tie.r) [seven,five] ∧
    rows tie.r≠rows reverseTie.r ∧ Fit tie ∧ Fit reverseTie ∧
    inspect tie=some whole ∧ inspect reverseTie=some whole ∧
    (claim tie 11).bind Ratio.integer=some 6 ∧ (claim reverseTie 11).bind Ratio.integer=some 6 ∧
    claim tie 10=none ∧ claim tie 20=none ∧ claim tie 21=none ∧
    inspect (proved {tie.r with holder:=21})=some whole ∧
    inspect (proved {tie.r with holder:=22})=none := by
  refine ⟨original _,exchange five seven [] rfl,by decide,
    (check_iff ..).mp rfl,(check_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl

theorem everyOrder (ys : List Wire) (h : Within (rows tie.r) ys) :
    answer tie.r ys=whole ∧ unpaid tie.r ys 20=0 ∧ unpaid tie.r ys 21=0 ∧
    taken tie.r ys (fun w => w.uid==31) 20=5 ∧ taken tie.r ys (fun w => w.uid==32) 21=7 ∧
    taken tie.r ys (fun w => w.uid==32) 20=0 ∧ taken tie.r ys (fun w => w.uid==31) 21=0 := by
  have g := (check_iff tie).mp rfl
  have left := everyPart g h 20 (by decide)
  have right := everyPart g h 21 (by decide)
  exact ⟨((inspect_iff tie whole).mp rfl).2.2 _ h,(left allIn).2.symm,(right allIn).2.symm,
    (left _).1.symm,(right _).1.symm,(left _).1.symm,(right _).1.symm⟩

theorem witness : Ordinary tie ∧ (∀ ys, Within (rows tie.r) ys → Paid tie.r ys) := by
  have h := ((integer_iff tie 11 6).mp rfl).1
  exact ⟨h,h.1.payment⟩

def edges (r : Request) (es : List (Key × Key)) := {proved r with edges:=es}

theorem clocks :
    inspect {tie with timing:=.unresolved}=none ∧
    inspect {tie with dependenciesKnown:=.unknown}=none ∧
    inspect (edges tie.r [(31,32)])=none ∧ inspect (edges tie.r [(32,31)])=none ∧
    inspect (edges two [(31,32)])=some whole ∧ inspect (edges two [(32,31)])=none ∧
    inspect (edges two [(31,33)])=none ∧
    inspect (proved (withCash two [second,five]))=none ∧
    inspect (proved (cut tie.r 1))=some ⟨⟨0,0,0,12⟩,none⟩ ∧
    inspect (proved (cut tie.r 2))=some whole ∧
    inspect (proved (cut two 2))=some ⟨⟨5,5,0,7⟩,none⟩ ∧
    inspect (proved (cut two 4))=Payout.run two := by
  repeat' first | apply And.intro | rfl

def change (w : Wire) := proved (withCash two [five,w])
def letter (r : Request) (id pos : Nat) :=
  {r with x:={r.x with letters:=[Active.Mail.Tests.ask 20 id pos (some pos)]}}

theorem reject :
    inspect (change {seven with uid:=31})=none ∧
    inspect (proved (withCash two [five,five,seven]))=none ∧
    inspect (proved (letter tie.r 32 1))=none ∧
    inspect (proved {tie.r with x:={tie.r.x with complete:=.unknown}})=none ∧
    inspect (change (wire 32 99 7 10 2))=none ∧
    inspect (change (wire 32 21 0 10 2))=none ∧
    inspect (change (wire 32 21 7 10 2 10 (.money 2)))=none ∧
    inspect (change {seven with deal:=18})=some ⟨⟨5,5,0,7⟩,none⟩ ∧
    inspect (change {seven with what:={seven.what with forKey:=8}})=some ⟨⟨5,5,0,7⟩,none⟩ ∧
    inspect (proved {tie.r with expense:=.unknown})=some ⟨⟨12,12,0,0⟩,none⟩ ∧
    inspect (proved {tie.r with full:=.unknown})=some ⟨⟨12,12,0,0⟩,none⟩ := by
  repeat' first | apply And.intro | rfl

def shared := {tie.r with x:={tie.r.x with c:=External.Tests.sides 12}}
def equalRights := {tie.r with x:={tie.r.x with c:=External.Tests.sides 12 true false}}
def bothPay := change (wire 32 21 7 10 2 11)
def three := proved (atOnce Payout.Tests.divided)

theorem limits :
    inspect (change (wire 32 21 6 10 2))=some ⟨⟨11,11,0,1⟩,none⟩ ∧
    inspect (change (wire 32 21 8 10 2))=
      some {whole with external:=⟨13,12,0,0⟩} ∧
    inspect bothPay=some ⟨⟨5,5,7,0⟩,none⟩ ∧
    inspect (proved {bothPay.r with payer:=11})=some ⟨⟨7,7,5,0⟩,none⟩ ∧
    ticks equalRights.x.c 10 20=some 6 ∧ ticks equalRights.x.c 10 21=some 6 ∧
    inspect (proved equalRights)=some ⟨⟨12,11,0,1⟩,none⟩ ∧
    unpaid equalRights (rows equalRights) 20=1 ∧ unpaid equalRights (rows equalRights) 21=0 ∧
    Payout.rights shared=[20] ∧ inspect (proved shared)=some whole ∧
    taken shared (rows shared) (Portion.receiver 20) 20=5 ∧
    taken shared (rows shared) (Portion.receiver 21) 20=7 ∧
    inspect three=some ⟨⟨12,12,0,0⟩,some (.ordinary ⟨⟨12,3⟩,[11,12],⟨12,3⟩,⟨24,3⟩⟩)⟩ ∧
    (claim three 11).bind Ratio.integer=some 4 ∧ (claim three 12).bind Ratio.integer=some 4 := by
  repeat' first | apply And.intro | rfl

def deal (pos : Nat) : ShareBack.Contract.Deed :=
  ⟨duty tie.r,10,⟨10,pos⟩,.price [(11,8),(10,4)]⟩
def signed (pos : Nat) := External.Schedule.Expense.Tests.sign (deal pos) [11,10]
def terms (r : Request) (pos : Nat) := proved {r with signatures:=signed pos}

theorem special :
    award (terms tie.r 1)=some (.agreed (deal 1) (.costs [(11,8)])) ∧
    award (terms reverseTie.r 1)=award (terms tie.r 1) ∧
    award (terms tie.r 6)=some (.agreed (deal 6) (.costs [(11,8)])) ∧
    claim (terms tie.r 1) 11=none ∧ inspect (terms (cut tie.r 2) 6)=some whole ∧
    award (proved {tie.r with signatures:=signed 1++signed 6})=none ∧
    inspect (proved {tie.r with signatures:=External.Schedule.Expense.Tests.sign (deal 1) [10,21]})=some whole := by
  repeat' first | apply And.intro | rfl



def big := wire 35 20 12 10 2 10
def rival := wire 36 21 7 10 2 11
def race := withCash shared [big,rival]

theorem competition :
    Within (rows race) [rival,big] ∧
    book race [big,rival]=⟨12,12,0,0⟩ ∧ book race [rival,big]=⟨12,5,7,0⟩ ∧
    answer race [big,rival]=whole ∧ (answer race [rival,big]).internal=none ∧
    inspect (proved race)=none ∧ inspect (proved (withCash race [rival,big]))=none ∧
    inspect (proved (withCash race [big,wire 36 21 7 10 4 11]))=some whole ∧
    inspect (proved (withCash race [rival,wire 35 20 12 10 4 10]))=
      some ⟨⟨12,5,7,0⟩,none⟩ := by
  refine ⟨exchange big rival [] rfl,?_⟩
  repeat' first | apply And.intro | rfl



def small := {shared with x:={shared.x with c:=External.Tests.sides 10}}

theorem hiddenDifference :
    answer small [five,seven]=answer small [seven,five] ∧
    book small [five,seven]=⟨12,10,0,0⟩ ∧
    taken small [five,seven] (Portion.receiver 20) 20=5 ∧
    taken small [seven,five] (Portion.receiver 20) 20=3 ∧
    taken small [five,seven] (Portion.receiver 21) 20=5 ∧
    taken small [seven,five] (Portion.receiver 21) 20=7 ∧
    inspect (proved small)=none ∧ inspect (proved (withCash small [seven,five]))=none := by
  repeat' first | apply And.intro | rfl


def parallel := wire 37 20 5 10 2 11
theorem samePool :
    inspect (proved (withCash two [five,parallel,seven]))=none ∧
    book two [five,parallel,seven]=⟨12,12,0,0⟩ ∧
    book two [parallel,five,seven]=⟨12,7,5,0⟩ ∧
    inspect (proved (withCash two [five,seven,wire 37 20 5 10 3 11]))=some whole := by
  repeat' first | apply And.intro | rfl




def afterNotice := letter (withCash shared [five,second]) 72 3
def beforeNotice := letter (withCash shared [seven,wire 31 20 5 10 4 10]) 72 3
theorem uncertain :
    (¬ Within (rows shared) (rows afterNotice)) ∧
    (¬ Within (rows shared) (rows beforeNotice)) ∧
    Payout.run afterNotice=some ⟨⟨12,5,0,7⟩,none⟩ ∧ Payout.run beforeNotice=some whole ∧
    inspect (proved afterNotice)=none ∧ inspect (proved beforeNotice)=some whole ∧
    inspect (proved (letter shared 72 2))=none ∧
    inspect (proved (letter shared 72 3))=some whole ∧
    inspect {proved shared with timing:=.unresolved}=none := by
  refine ⟨fun h => (show stamps (rows shared)≠stamps (rows afterNotice) by decide) h.same,
    fun h => (show stamps (rows shared)≠stamps (rows beforeNotice) by decide) h.same,?_⟩
  repeat' first | apply And.intro | rfl

def payBack (id pos n : Nat) : Passive.Step :=
  ⟨id,17,⟨10,pos⟩,⟨7,.paid 11 10 (.money 1) n⟩⟩
def paid (r : Request) (es : List Passive.Step) :=
  proved {cut r 2 with internal:=es}
def seen (es : List Passive.Step) : Return :=
  ⟨⟨10,9⟩,.yes,es.map fun e => ⟨duty tie.r,e,e.time,.yes⟩⟩
def part := payBack 41 5 2
def rest := payBack 42 6 4
def allSix := payBack 43 6 6

theorem collection :
    account (paid tie.r []) 11 (seen [])=some ⟨0,6,0⟩ ∧
    account (paid tie.r [part]) 11 (seen [part])=some ⟨2,4,0⟩ ∧
    account (paid tie.r [part,rest]) 11 (seen [part,rest])=some ⟨6,0,0⟩ ∧
    account (paid reverseTie.r [allSix]) 11 (seen [allSix])=some ⟨6,0,0⟩ ∧
    account (paid tie.r [allSix,payBack 44 7 6]) 11 (seen [allSix,payBack 44 7 6])=
      some ⟨6,0,6⟩ ∧
    account (paid tie.r [allSix]) 10 (seen [allSix])=none ∧
    account (paid tie.r [allSix]) 11 (seen [allSix,allSix])=none ∧
    account (paid tie.r [allSix]) 11 (seen [rest])=none ∧
    account (paid tie.r [allSix]) 11 {seen [allSix] with complete:=.unknown}=none ∧
    account (paid tie.r [payBack 31 6 6]) 11 (seen [payBack 31 6 6])=none ∧
    account (paid tie.r [part,payBack 41 6 4]) 11 (seen [part,payBack 41 6 4])=none ∧
    award (paid tie.r [payBack 43 2 6])=none ∧
    account (paid (terms tie.r 6).r [allSix]) 11 (seen [allSix])=none := by
  repeat' first | apply And.intro | rfl

theorem oldCases :
    inspect (proved two)=Payout.run two ∧ inspect tie=Payout.run two ∧
    inspect (proved pair)=Payout.run pair ∧ inspect (proved single)=Payout.run single ∧
    Payout.run pair=Payout.run single ∧
    (claim tie 11).bind Ratio.integer=(Payout.claim single 2).bind Ratio.integer ∧
    Payout.cash pair=ShareBack.Fraction.Cash.inspect (Payout.Bridge.entry pair) .yes [] ∧
    Payout.Tests.IntegratedCheck.old single Revision.Integrated.journal 3=
      some (0,12,.title ⟨3,.equalPair,3,2,6,0⟩ (.payable 6)) ∧
    Payout.Tests.IntegratedCheck.old pair Revision.Integrated.journal 3=
      some (0,12,.gap .notSoleFull) ∧
    Payout.Tests.IntegratedCheck.old pair Revision.Integrated.journal 4=
      some (0,12,.gap .notSoleFull) ∧
    Payout.Tests.IntegratedCheck.old pair Revision.Integrated.strict 3=none := by
  refine ⟨old ((check_iff (proved two)).mp rfl) ((Trace.ordered_iff ..).mp rfl),
    rfl,rfl,rfl,rfl,rfl,Payout.Bridge.oldCash Payout.Tests.common,?_⟩
  have j := Payout.Tests.IntegratedCheck.journal
  exact ⟨j.1,j.2.1,j.2.2.1,j.2.2.2.1⟩

def scaled (s : Nat) :=
  proved (withCash (Payout.Tests.fractional s) [wire 31 20 7 10 2,seven])

theorem fractions :
    inspect (scaled 2)=some ⟨⟨14,14,0,0⟩,some (.ordinary ⟨⟨7,3⟩,[11,12],⟨7,3⟩,⟨14,3⟩⟩)⟩ ∧
    claim (scaled 2) 11=some ⟨7,3⟩ ∧ (claim (scaled 2) 11).bind Ratio.integer=none ∧
    inspect (scaled 0)=none ∧ inspect (scaled 1)=none ∧
    (claim (proved Payout.Tests.bookExample) 11).bind Ratio.integer=some 400 ∧
    (claim (proved Payout.Tests.bookExample) 12).bind Ratio.integer=some 400 := by
  repeat' first | apply And.intro | rfl

theorem proofCheck :
    (∃ p, (claim tie p).bind Ratio.integer=some 6 ∧
      (∀ j n, (claim tie j).bind Ratio.integer=some n ↔ j=p ∧ n=6)) ∧
    (∃ z, External.Schedule.World tie.r.x z) ∧
    (∀ z, External.Schedule.World tie.r.x z → Payout.snapshot tie.r z=whole.external) ∧
    inspect tie=inspect reverseTie ∧
    account (paid tie.r [allSix]) 11 (seen [allSix])=
      account (paid reverseTie.r [allSix]) 11 (seen [allSix]) := by
  have g := witness.1.1.fit
  obtain ⟨p,h,u,_⟩ := (pair_iff tie rfl rfl).mp witness.1
  have s := ((snapshot_iff tie whole.external).mp
    ⟨g,fun ys o => congrArg Payout.Answer.external (everyOrder ys o).1⟩).2
  refine ⟨⟨p,h,u⟩,s.1,s.2,rerun (ws:=[seven,five]) g (exchange five seven [] rfl),?_⟩
  exact (rerunAccount (b:=paid tie.r [allSix]) (ws:=[seven,five])
    ((check_iff ..).mp rfl) (.swap ..) (exchange five seven [] rfl) 11 (seen [allSix])).2

theorem receiptEvidence :
    (account (paid tie.r [allSix]) 11 (seen [allSix]))=some ⟨6,0,0⟩ ∧
    account (paid tie.r [allSix]) 11
      ⟨⟨10,9⟩,.yes,[⟨duty tie.r,allSix,⟨10,5⟩,.yes⟩]⟩=none ∧
    account (paid tie.r [allSix]) 11
      ⟨⟨10,9⟩,.yes,[⟨duty tie.r,allSix,⟨10,6⟩,.unknown⟩]⟩=none ∧
    account (paid tie.r [allSix]) 11
      ⟨⟨10,9⟩,.yes,[⟨duty Payout.Tests.divided,allSix,⟨10,6⟩,.yes⟩]⟩=none ∧
    account (paid (withCash two [five,seven,wire 44 21 1 10 8]) [allSix]) 11 (seen [allSix])=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.HolderCoincidence.Tests
