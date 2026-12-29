import Dogma.NoticeThingMail
import Dogma.DischargeMomentTests

set_option autoImplicit false
namespace Dogma.Repeat.NoticeThing.Tests
open Personal.Promise Immediate

def atPos (p : Nat) : Moment := ⟨3,p⟩
def sale : Sale.Terms := ⟨11,27,⟨1,0⟩,0,1,9,1,70,7,8⟩
def article := Sale.transfer sale

def give (b : Bond) : Transfer :=
  let p : Item Delivery := ⟨101,b.deal,atPos 3,⟨b.key,b.debtor,b.creditor,b.object,b.units⟩⟩
  let e : Item Accepted.Decision := ⟨102,b.deal,atPos 5,⟨b.creditor,b.key,101,.yes⟩⟩
  ⟨⟨b,sale.concluded,none⟩,⟨⟨b,atPos 3,[⟨.term,7⟩]⟩,⟨p,7,true⟩,false,e,[],false⟩,
    .paid,{Window.lossCover with catalogue := [b]},none⟩
def thing := give article
def job := give {article with object := .work 9,units := 2}

def test (x : Transfer) := duty (.handover x)
def entry (x : Transfer) :=
  (Natural.read x.cover x.file x.time [x.act] ⟨.unknown,.unknown⟩ 1 none).map
    fun z => (z.account.openAmount,z.special)
def modifyAct (x : Transfer) (a : Item Delivery) :=
  {x with record := {x.record with goods := {x.record.goods with act := a}}}



theorem family (o : Object) (n : Nat) (pos : 0 < n)
    (kind : (∃ j, o = .thing j ∧ n = 1) ∨ ∃ j, o = .work j) :
    let x := give {article with object := o,units := n}
    test x = some x.notice := by
  let x := give {article with object := o,units := n}
  apply (fromAct_iff x).mpr
  refine ⟨rfl,kind,rfl,rfl,(Accepted.Completion.direct ..).mpr ?_,(Transfer.live_iff ..).mp ?_⟩
  · refine ⟨rfl,rfl,⟨⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,pos⟩,rfl,Or.inr ⟨rfl,Nat.le_refl _⟩,
      (Standard.correct_iff ..).mp rfl⟩,rfl,rfl⟩
  · have named : x.named = true := by
      rw [Transfer.named,beq_iff_eq]
      rfl
    rw [Transfer.live]
    simp only [named]
    rfl

theorem twoSubjects :
    thing.file.defaultAt = none ∧ job.file.defaultAt = none ∧
    thing.file.debt ≠ Sale.fee sale ∧
    entry thing = some (0,none) ∧ entry job = some (0,none) ∧
    Accepted.Completion.read .delivery thing.record (atPos 2) = [.noConclusion] ∧
    Accepted.Completion.read .delivery thing.record (atPos 3) = [.ended] ∧
    Accepted.Completion.read .delivery job.record (atPos 3) = [.ended] ∧
    test thing = some (.goods article thing.act 2 100) ∧
    test job = some (.goods job.file.debt job.act 2 100) ∧
    test (give {article with object := .work 812,units := 17}) ≠ none := by
  repeat' first | apply And.intro | rfl | decide

def piece := modifyAct job {job.act with what := {job.act.what with units := 1}}
def late := modifyAct thing {thing.act with time := atPos 4}
def flawed := {thing with record := {thing.record with faulty := true}}
def atWrongSite :=
  {thing with record := {thing.record with goods := {thing.record.goods with place := 6}}}



theorem zeroCounterexample :
    entry piece = some (1,none) ∧ test piece = none ∧
    entry late = entry thing ∧
    Accepted.Completion.read (.decision .acceptance) late.record (atPos 6) = [.ended] ∧
    Accepted.Completion.read .delivery late.record (atPos 6) = [.noConclusion] ∧
    test late = none ∧ entry flawed = entry thing ∧ test flawed = none ∧
    entry atWrongSite = entry thing ∧ test atWrongSite = none ∧
    test {thing with record := {thing.record with
      goods := {thing.record.goods with received := false}}} = none ∧
    test {thing with record := {thing.record with otherGround := true}} = none := by
  repeat' first | apply And.intro | rfl

def changed (a : Delivery) := modifyAct thing {thing.act with what := a}
def sameKeys := {give {article with object := .thing 88} with cover := thing.cover}
def otherSource := {give {article with source := 59} with cover := thing.cover}

theorem substitution :
    test (changed {thing.act.what with object := .thing 88}) = none ∧
    test (changed {thing.act.what with object := .work 9}) = none ∧
    test (changed {thing.act.what with giver := 5}) = none ∧
    test (changed {thing.act.what with recipient := 2}) = none ∧
    test (changed {thing.act.what with forKey := 8}) = none ∧
    test (modifyAct thing {thing.act with deal := 12}) = none ∧
    test (modifyAct job {job.act with what := {job.act.what with object := .work 8}}) = none ∧
    sameKeys.completed = true ∧ eligible sameKeys.frame = true ∧
    test sameKeys = none ∧ otherSource.completed = true ∧ test otherSource = none ∧
    test {thing with cover := {thing.cover with catalogue := [article,otherSource.file.debt]}} = none := by
  repeat' first | apply And.intro | rfl

def guaranty (i : Personal.Instrument) :=
  test {thing with cover := {thing.cover with guaranty := i}}
def endAt (p : Nat) := test {thing with stopped := some (atPos p)}
def instrument := thing.cover.guaranty

theorem beforeAct :
    endAt 2 = none ∧ endAt 3 = none ∧ endAt 4 = some thing.notice ∧
    test {thing with cover := {thing.cover with signed := atPos 3}} = none ∧
    test {thing with cover := {thing.cover with signed := atPos 4}} = none ∧
    test {thing with cover := {thing.cover with spent := 39}} = some thing.notice ∧
    test {thing with cover := {thing.cover with spent := 40}} = none ∧
    guaranty {instrument with debtor := 5} = none ∧
    guaranty {instrument with creditor := 5} = none ∧
    guaranty {instrument with surety := 0} = none ∧
    guaranty {instrument with effectiveFrom := 4} = none ∧
    guaranty {instrument with activeOn := fun d => decide (d < 3)} = none ∧
    guaranty {instrument with covers := fun _ => false} = none ∧
    guaranty {instrument with scope := .specified 8} = none ∧
    guaranty {instrument with formation := .oralAgreement} = none := by
  repeat' first | apply And.intro | rfl

def replacement : Substitute.Episode :=
  ⟨⟨90,7,0,1,atPos 2,true,.substitute,.thing 88,1,false⟩,90,
    {thing.act with what := {thing.act.what with object := .thing 88}},true,none⟩
def forgiveness : Mercy.Pact :=
  ⟨90,11,7,1,0,true,true,atPos 3,1,⟨false,true,false⟩,true⟩
def other (d : Personal.End.Other.Document) :=
  Personal.End.Other.Original.read
    ⟨article,⟨7,100,1,2,thing.cover.signed,atPos 8,atPos 3,40⟩⟩
    article (atPos 3) d {} []

theorem equallyEnded :
    other (.instead replacement) = some 0 ∧ other (.pardon forgiveness []) = some 0 ∧
    test {modifyAct thing replacement.sending with cause := .substitute} = none ∧
    test {thing with cause := .substitute} = none ∧
    test {thing with cause := .release} = none ∧
    test {thing with cause := .offset} = none ∧
    test {thing with cause := .impossible} = none := by
  repeat' first | apply And.intro | rfl

def scope : Scope := ⟨.yes,.yes⟩
def packet (ls : List Letter) (t := atPos 8) : Mail := ⟨t,scope,scope,ls⟩
def sent : Message := ⟨101,7,0,2,⟨atPos 4,.yes⟩,none⟩
def post (m := sent) (e : Option Evidence := none) : Letter :=
  ⟨thing.notice.reference,m,e⟩
def openTime := post sent (some .unknown)
def sendAt (p : Nat) (v : Evidence) :=
  post {sent with got := some ⟨atPos p,v⟩}
def inspectMail (s : Mail) := review (.handover thing) s
def pair (s : Mail) := (inspectMail s).map fun r => (r.sent,r.delivered)
def partialBook (ls : List Letter) :=
  {packet ls with sent := ⟨.yes,.unknown⟩,delivered := ⟨.yes,.unknown⟩}

theorem deliveryTime :
    inspectMail (packet [openTime]) =
      some ⟨thing.notice,[(openTime,.undated .unknown)],.performed,.unknown⟩ ∧
    inspectMail (packet [post]) =
      some ⟨thing.notice,[(post,.absent)],.performed,.missed⟩ ∧
    inspectMail (partialBook [post]) =
      some ⟨thing.notice,[(post,.gap)],.performed,.unknown⟩ ∧
    inspectMail (packet [sendAt 8 .no]) =
      some ⟨thing.notice,[(sendAt 8 .no,.dated ⟨atPos 8,.no⟩)],.performed,.missed⟩ ∧
    inspectMail (packet [sendAt 8 .unknown]) =
      some ⟨thing.notice,[(sendAt 8 .unknown,.dated ⟨atPos 8,.unknown⟩)],.performed,.unknown⟩ ∧
    pair (packet [sendAt 8 .yes]) = some (.performed,.performed) ∧
    pair (packet [post sent (some .yes)]) = some (.performed,.performed) ∧
    pair (packet [post sent (some .no)]) = some (.performed,.missed) ∧
    pair (packet [post sent (some .conflict)]) = some (.performed,.conflict) ∧
    pair (packet []) = some (.missed,.missed) ∧
    pair (partialBook []) = some (.unknown,.unknown) ∧
    pair ⟨atPos 3,⟨.no,.yes⟩,⟨.no,.yes⟩,[]⟩ = some (.pending,.pending) := by
  repeat' first | apply And.intro | rfl

def retry := post {sent with sent := ⟨atPos 5,.no⟩,got := some ⟨atPos 6,.yes⟩}
def tryOne (l : Letter) := inspectMail (packet [l])

theorem identityAndClock :
    tryOne (post {sent with sender := 1}) = none ∧
    tryOne (post {sent with recipient := 1}) = none ∧
    tryOne (post {sent with recipient := 3} (some .unknown)) = none ∧
    tryOne (post {sent with debt := 8}) = none ∧
    tryOne (post {sent with payment := 102}) = none ∧
    tryOne {openTime with about := {openTime.about with instrument := 200}} = none ∧
    tryOne {openTime with about := {openTime.about with creditor := 5}} = none ∧
    tryOne {openTime with about := job.notice.reference} = none ∧
    tryOne (post {sent with sent := ⟨atPos 3,.yes⟩}) = none ∧
    tryOne (sendAt 4 .yes) = none ∧ tryOne (sendAt 3 .yes) = none ∧
    tryOne {sendAt 6 .yes with undated := some .unknown} = none ∧
    inspectMail (packet [] (atPos 2)) = none ∧
    inspectMail (packet [openTime] (atPos 4)) = none ∧
    pair (packet [openTime] (atPos 5)) = some (.performed,.unknown) ∧
    inspectMail (packet [openTime,sendAt 6 .yes]) = none ∧
    pair (packet [openTime,retry]) = some (.performed,.performed) ∧
    (review (.handover job) (packet [{openTime with about := job.notice.reference}])).map
      Report.delivered = some .unknown ∧ test thing = some thing.notice := by
  repeat' first | apply And.intro | rfl

open Immediate.Termination.Tests
def oldResult (i : Revision.Integrated.Request) (n : Life.EventId) :=
  (strictMoney i n).toOption.map fun r => r.bind forget

def cashMail (l : Letter) := do
  let z ← (Revision.Integrated.evaluate split Revision.Integrated.strict).toOption
  let r ← review (.money z 4) (packet [l] ⟨1,9⟩)
  return (r.sent,r.delivered,r.mail)

def moneyLetter : Letter :=
  ⟨⟨1,2,none⟩,⟨4,17,2,4,⟨⟨1,5⟩,.yes⟩,none⟩,some .unknown⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem priorMoney :
    oldResult split 3 = some none ∧
    oldResult split 4 = some (some ⟨⟨4,17,1,4,.paid 2 1 2 1⟩,2,4⟩) ∧
    oldResult Immediate.Termination.Tests.other 4 = some none ∧
    cashMail moneyLetter = some (.performed,.unknown,[(moneyLetter,.undated .unknown)]) ∧
    cashMail {moneyLetter with about := {moneyLetter.about with instrument := 99}} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.NoticeThing.Tests
