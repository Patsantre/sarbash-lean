import Dogma.AnswerSeriesBook
import Dogma.ReplyAmountTests
import Dogma.SeparateActsTests

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
namespace Dogma.Secondary.AnswerSeries.Tests
open Means Means.Instant Offset
open Dogma.Secondary.Trials (last cut call reply)
open Correspondence.Tests (note)
open Instant.Test (bank paid)
open Means.Instant.SeparateActs.Tests (Case make one three capped)
open Means.Instant.Several.ExtraSource (original sites)

def nextDay : Moment := ⟨7,1⟩
def sale7 := {Several.Tests.second with otherBirth:=⟨7,0⟩}
def afterTwo : Case := {b:=sale7,events:=[one,SeparateActs.Tests.two],residual:=57}
def messages (a z : Nat) := [reply a (some last),note z 6 ⟨5,11⟩ ⟨5,10⟩]



def sample (c : Case) (t : Moment) (es : List Answer) (money := 0)
    (permit := Evidence.yes) : Input :=
  let j := make c
  let f := j.file
  let a := f.docket
  let d := {f.demand with time:=t}
  let b := {bank money t with order:={(bank money t).order with permit:=permit}}
  let xs := Correspondence.seen es t
  let inv := {f.inventory with
    history:=⟨call,xs.head?⟩, demand:=d,
    pools:=f.inventory.pools.take 1 ++ [Several.Tests.separate "C" (.bank b)]}
  let story : AnswerTurn.Story := ⟨a.facts,a.relation,call,es,a.entries,a.papers,f.law⟩
  ⟨story,⟨d,b,f.extra,inv,some ⟨call,t,xs⟩⟩,j.clause,j.opening,j.funding,fun _ => true⟩

def exampleAt (t : Moment) (z := 100) := sample afterTwo t (messages 0 z)
def early := exampleAt cut
def later := exampleAt nextDay



def figures (i : Input) (p := AnswerTurn.Effect.keep) :=
  (review p .uncovered i).map fun rs => rs.map fun a =>
    let r := a.result
    [r.gate,r.cash,r.net,r.left,r.available,r.unpaidPart.lo,r.unpaidPart.hi,
      r.limits.block.lo,r.limits.block.hi]

def threeWays (i : Input) (p := AnswerTurn.Effect.keep) :=
  (ask p .uncovered i,ask p .exhaust i,ask p .complete i)
def blocked := (some Evidence.no,some Evidence.no,some Evidence.no)
def openAll := (some Evidence.yes,some Evidence.yes,some Evidence.yes)



theorem originalCase :
    early.story=later.story ∧
    figures early=some [[100,0,43,57,0,57,57,57,57]] ∧
    figures (exampleAt ⟨7,0⟩)=some [[100,0,43,57,57,57,57,0,0]] ∧
    figures later=some [[100,0,43,57,57,57,57,0,0]] ∧
    figures later .replace=some [[100,0,43,57,57,57,57,0,0]] ∧
    threeWays early=openAll ∧ threeWays later=blocked ∧
    threeWays (exampleAt cut 0)=blocked ∧
    threeWays (sample {afterTwo with asked:=57} cut (messages 0 100))=openAll ∧
    threeWays (sample {afterTwo with asked:=58} cut (messages 0 100))=blocked := by
  repeat' first | apply And.intro | rfl

def sheet (i : Input) := original (sites (book i).acts.file)
def ledger := Register.apply (Register.apply {} (.net 31 7 8 40)) (.net 41 7 8 3)
def sale : Several.Entry := ⟨"sale",.net sale7⟩
def groupA : Several.Pool := ⟨"A",57,[⟨"loan",.net capped⟩,sale]⟩

theorem verified : signed later=true := by rfl
theorem prepared : SeparateActs.prepare (version later (sheet later))=some (0,ledger) := by rfl
theorem available : Several.ExtraSource.ready (book later).acts.file=true := by rfl
theorem sheets : SeparateActs.EvidenceBook.sheets (book later)=[sheet later] := by rfl
theorem gate (p : AnswerTurn.Effect) : AnswerTurn.gate p (packet later)=100 := by cases p <;> rfl

theorem validBranch (p : AnswerTurn.Effect) : Branch p later (sheet later) 100 ledger := by
  have k : Signed later := (signed_iff _).mp verified
  have b := (SeparateActs.prepare_iff ..).mp prepared
  have h := (Several.ExtraSource.ready_iff ..).mp available
  have f := (SeparateActs.EvidenceBook.sheets_iff (book later) (sheet later)).mp
    (by rw [sheets]; exact .head _)
  exact ⟨k,(AnswerTurn.extent_iff p _ _ k.1).mp (gate p),h,0,f,b⟩



theorem saleWitness (p : AnswerTurn.Effect) :
    let q := sheet later
    let j := version later q
    Branch p later q 100 ledger ∧
    (∀ v, review p v later=some [⟨q,ledger,SeparateActs.report v j 100 ledger⟩]) ∧
    ledger.offset 7=43 ∧ ledger.offset 8=43 ∧ ledger.offset 9=0 ∧
    once j ledger groupA sale=57 ∧
    AllowedOnce j ledger groupA sale 57 ∧ SeparateActs.Plan j ledger 57 ∧
    ¬ SeparateActs.Plan j ledger 58 ∧
    ∀ v z, (SeparateActs.report v j 100 ledger).limits.allows z=true ↔ z=0 := by
  let q := sheet later
  let j := version later q
  have h := validBranch p
  have val : once j ledger groupA sale=57 := by rfl
  have hit : AllowedOnce j ledger groupA sale 57 :=
    (once_iff ..).mp (Nat.le_of_eq val.symm)
  have groups : groupA ∈ j.file.inventory.pools := by
    change groupA ∈ [groupA,Several.Tests.separate "C" (.bank (bank 0 nextDay))]
    exact .head _
  have member : sale ∈ groupA.rows := .tail _ (.head _)
  have best : SeparateActs.maximum j ledger=57 := by rfl
  refine ⟨h,review_single h sheets,rfl,rfl,rfl,val,hit,?_,?_,
    eitherWay h groupA groups sale member hit⟩
  · exact (SeparateActs.plan_iff j ledger 57).mpr (Nat.le_of_eq best.symm)
  · rw [SeparateActs.plan_iff,best]
    decide

theorem oldGap (p : AnswerTurn.Effect) (v : Means.Reading) :
    AnswerTurn.ask p v early.story early.cut=none ∧
    AnswerTurn.ask p v later.story later.cut=none ∧
    (¬∃ n s, AnswerTurn.FactsAt p later.story later.cut n s) ∧
    SeparateActs.EvidenceBook.ask .uncovered (book early)=some .no ∧
    SeparateActs.EvidenceBook.ask .uncovered (book later)=some .no ∧
    Correspondence.question .primary {} .receipt
      (AnswerTurn.series later.story later.cut)=some .yes ∧
    ask p v early=some .yes ∧ ask p v later=some .no := by
  refine ⟨rfl,rfl,(AnswerTurn.missing_iff p v _ _).mp rfl,rfl,rfl,rfl,?_⟩
  cases p <;> cases v <;> exact ⟨rfl,rfl⟩



theorem lostSecond :
    ¬∃ f : SeparateActs.EvidenceBook.Study → Option Evidence, ∀ z : Nat,
      f (book (exampleAt cut z))=ask .keep .uncovered (exampleAt cut z) := by
  rintro ⟨f,h⟩
  have bad : some Evidence.no=some Evidence.yes := (h 0).symm.trans (h 100)
  cases bad

def correction := sample afterTwo cut (messages 80 0)
def confirm := sample afterTwo cut (messages 57 57)
def repeated := sample afterTwo cut [reply 57 (some last),reply 57 (some last)]
def pending := sample afterTwo cut [reply 80 (some last),note 0 6 ⟨6,6⟩ ⟨5,10⟩]
def late := sample afterTwo cut [reply 0 (some ⟨5,10⟩),note 0 6 ⟨5,12⟩ ⟨5,11⟩]
def equalSlot := sample afterTwo cut [reply 0 (some last),note 100 6 last ⟨5,2⟩]

theorem changes :
    Correspondence.letters (packet confirm)=messages 57 57 ∧
    Correspondence.letters (packet repeated)=[reply 57 (some last)] ∧
    preliminary .keep confirm=some 57 ∧ preliminary .replace confirm=some 57 ∧
    figures confirm=some [[57,0,43,57,0,14,57,14,57]] ∧
    figures repeated .replace=some [[57,0,43,57,0,14,57,14,57]] ∧
    figures correction=some [[80,0,43,57,0,37,57,37,57]] ∧
    figures correction .replace=some [[0,0,43,57,0,0,0,0,0]] ∧
    ask .keep .uncovered correction=some .yes ∧
    ask .replace .uncovered correction=some .no ∧
    preliminary .replace pending=some 80 ∧
    preliminary .replace (sample afterTwo cut (messages 0 0))=some 0 ∧
    preliminary .keep (sample {} last [])=some 0 ∧
    preliminary .keep (sample {} ⟨5,10⟩ [])=some 100 ∧
    preliminary .replace late=some 100 ∧ ask .replace .uncovered late=some .yes := by
  repeat' first | apply And.intro | rfl

def modified (x : Answer) := sample afterTwo cut [reply 0 (some last),x]
def secondLetter := note 100 6 ⟨5,11⟩ ⟨5,10⟩
def substitute := {early with story:=(exampleAt cut 0).story}
def mismatch := {early with cut:={early.cut with inventory:=correction.cut.inventory}}
def tied := modified (note 100 6 ⟨6,2⟩ ⟨5,10⟩)

theorem reject :
    signed equalSlot=false ∧ ask .keep .uncovered equalSlot=none ∧
    ask .replace .uncovered equalSlot=none ∧
    signed (modified {secondLetter with uid:=5})=false ∧
    signed (modified {secondLetter with uid:=51})=false ∧
    signed (modified {secondLetter with uid:=41})=false ∧
    signed (modified {secondLetter with what:={secondLetter.what with recipient:=3}})=false ∧
    signed (modified {secondLetter with what:={secondLetter.what with toId:=4}})=false ∧
    signed (modified {secondLetter with what:={secondLetter.what with refused:=101}})=false ∧
    signed tied=false ∧ signed substitute=false ∧
    signed {early with cut:={early.cut with witness:=none}}=false ∧
    ask .keep .uncovered mismatch=none ∧
    ask .keep .uncovered {later with cut:={later.cut with bank:=early.cut.bank}}=none := by
  repeat' first | apply And.intro | rfl

def moneyAt (n : Nat) (p := Evidence.yes) := sample afterTwo cut (messages 0 100) n p
def partialSale : Case := {afterTwo with b:={sale7 with opposite:=(Several.Tests.next 56).opposite}}
def mixed (k : Nat) (p := Evidence.yes) :=
  sample partialSale nextDay (messages 0 100) k p
def shared (k : Nat) :=
  sample {afterTwo with initialFund:=80,residual:=37} nextDay (messages 0 100) k
def uncertain := sample {afterTwo with a:={SeparateActs.Tests.capped with otherRight:=.unknown}}
  nextDay (messages 0 100)
def samePair (cl : SeparateActs.Clause) :=
  sample {afterTwo with rule:=cl,residual:=60} nextDay (messages 0 100)
def unused (cl : SeparateActs.Clause) :=
  sample {afterTwo with events:=[],residual:=100,rule:=cl} nextDay (messages 0 100)
def smallLetters (money : Nat) :=
  sample {a:=Instant.Test.noOther,b:=sale7,events:=[paid false 43 81 ⟨6,4⟩]}
    cut (messages 57 43) money



def served : Register.Event := {three with time:=⟨7,2⟩}
def third (delivered : Bool) :=
  let t := if delivered then (⟨7,3⟩ : Moment) else nextDay
  let c := {afterTwo with residual:=if delivered then 0 else 57}
  let i := sample c t (messages 0 100)
  let paper := {Several.Tests.letter with
    time:=nextDay
    what:={Several.Tests.letter.what with amount:=57}}
  let a := {i.story with
    entries:=afterTwo.events ++ [served]
    papers:=fun k => if k=32 then some paper else i.story.papers k}
  let l := i.cut.inventory
  let files := if delivered then l.filings ++ [⟨"paper32",served,some paper⟩] else l.filings
  {i with story:=a,cut:={i.cut with inventory:={l with filings:=files}}}

theorem potentialAndPosted :
    (third false).story=(third true).story ∧
    figures (third false)=some [[100,0,43,57,57,57,57,0,0]] ∧
    figures (third true)=some [[100,0,100,0,0,0,0,0,0]] ∧
    figures (unused .each)=some [[100,0,0,100,100,100,100,0,0]] ∧
    figures (unused .single)=some [[100,0,0,100,97,100,100,3,3]] ∧
    figures (samePair .single)=some [[100,0,40,60,57,60,60,3,3]] ∧
    figures (samePair (.aggregate 40))=some [[100,0,40,60,57,60,60,3,3]] ∧
    figures (sample {afterTwo with rule:=.single} nextDay (messages 0 100))=none := by
  repeat' first | apply And.intro | rfl

theorem bankOrOffset :
    figures (moneyAt 57)=some [[100,0,43,57,57,57,57,0,0]] ∧ threeWays (moneyAt 57)=blocked ∧
    threeWays (moneyAt 57 .no)=openAll ∧
    figures (moneyAt 56)=some [[100,0,43,57,56,57,57,1,1]] ∧
    threeWays (moneyAt 56)=(some .yes,some .no,some .yes) ∧
    possible .keep .uncovered (moneyAt 56) 1=some true ∧
    possible .keep .exhaust (moneyAt 56) 0=some true ∧
    possible .keep .complete (moneyAt 56) 57=some true ∧
    possible .keep .complete (moneyAt 56) 1=some false ∧
    figures (shared 0)=some [[100,0,43,57,37,57,57,20,20]] ∧
    figures (shared 20)=some [[100,0,43,57,57,57,57,0,0]] ∧
    figures (mixed 1)=some [[100,0,43,57,57,57,57,0,0]] ∧
    figures (mixed 1 .no)=some [[100,0,43,57,56,57,57,1,1]] := by
  repeat' first | apply And.intro | rfl

theorem jointEvidence :
    figures (mixed 1 .unknown)=some [[100,0,43,57,56,57,57,1,1],
                                      [100,0,43,57,57,57,57,0,0]] ∧
    threeWays (mixed 1 .unknown)=(some .unknown,some .no,some .unknown) ∧
    ask .keep .uncovered (mixed 1 .conflict)=some .conflict ∧
    (SeparateActs.EvidenceBook.sheets (book uncertain)).length=2 ∧
    (SeparateActs.EvidenceBook.outcomes .uncovered (book uncertain)).length=1 ∧
    ask .keep .uncovered uncertain=none ∧ possible .keep .uncovered uncertain 0=none ∧
    figures (smallLetters 0)=some [[57,43,0,57,0,14,57,14,57]] ∧
    figures (smallLetters 0) .replace=some [[43,43,0,57,0,0,43,0,43]] ∧
    ask .keep .uncovered (smallLetters 0)=some .yes ∧
    ask .replace .uncovered (smallLetters 0)=some .unknown ∧
    ask .replace .uncovered (smallLetters 57)=some .no := by
  repeat' first | apply And.intro | rfl


theorem refutePayment :
    ¬∀ i q n s, Branch .keep i q n s →
      s.money (version i q).file.main.b.key=0 →
      SeparateActs.Plan (version i q) s (Register.room s (version i q).file.main) →
      s.offset (version i q).file.main.b.key=(version i q).file.main.b.units := by
  intro wrong
  have h := validBranch .keep
  have can : SeparateActs.maximum (version later (sheet later)) ledger=57 := by rfl
  have bad : 43=100 := wrong later (sheet later) 100 ledger h rfl
    ((SeparateActs.plan_iff ..).mpr (Nat.le_of_eq can.symm))
  contradiction



def short := sample afterTwo cut (messages 0 56) 56

theorem refuteFull :
    figures short=some [[56,0,43,57,56,13,56,0,0]] ∧
    ¬∀ i q n s, Branch .keep i q n s → 0<n →
      (∀ v z, (SeparateActs.report v (version i q) n s).limits.allows z=true ↔ z=0) →
      SeparateActs.Plan (version i q) s (Register.room s (version i q).file.main) := by
  refine ⟨by rfl,?_⟩
  let q := sheet short
  let j := version short q
  have row : review .keep .uncovered short =
      some [⟨q,ledger,SeparateActs.report .uncovered j 56 ledger⟩] := by rfl
  obtain ⟨n,h,e⟩ := (row_iff row q ledger _).mp (List.Mem.head _)
  have num : n=56 := congrArg Several.Outcome.gate e
  subst n
  have bound : SeparateActs.maximum (version short q) ledger=56 := by rfl
  have left : Register.room ledger (version short q).file.main=57 := by rfl
  intro wrong
  have needed := wrong short q 56 ledger h (by decide)
  rw [blocked_iff h,SeparateActs.plan_iff,SeparateActs.plan_iff,bound,left] at needed
  exact (by decide : ¬57 ≤ 56) (needed (by decide))



def sources (i : Input) :=
  (review .keep .uncovered i).map fun rs => rs.map fun a =>
    ((offers i a).map fun t => t.2.2, a.result.available)

theorem separateMeans :
    sources early=some [([0,0,0],0)] ∧
    sources later=some [([0,57,0],57)] ∧
    sources (moneyAt 57)=some [([0,0,57],57)] ∧
    sources (sample afterTwo nextDay (messages 0 100) 57)=some [([0,57,57],57)] ∧
    sources (mixed 1 .unknown)=some [([0,56,0],56),([0,56,1],57)] ∧
    sources (shared 20)=some [([0,37,20],57)] ∧
    sources (third true)=some [([0,0,0],0)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.AnswerSeries.Tests
