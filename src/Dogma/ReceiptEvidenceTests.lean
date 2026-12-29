import Dogma.ReceiptEvidenceLaw
import Dogma.LinkedRefundTests



set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 19500000
namespace Dogma.ReceiptEvidence.Tests
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases RefundDoubt RefundDoubt.Other RefundDoubt.Other.Linked
open NoticeLedger (Copy Letter facts audit)
open SecondLook.Trials (build pay debit demand packet msg askQ)
open Linked.Examples (author quoteQ freePair after17 onlyK bothFor usedK usedD justK justD)

def input (told : Option Bool := some false) (kn : Option Bool := some false)
    (four : Option Bool := some false) (five : Option Bool := none)
    (ds : List Integrated.Document := []) (cash : List Life.Event := [])
    (tags : List Model.Recourse := []) (amount := 5) (source := 12)
    (right : Option Bool := some true) (order := 16) (ceil := 100) :=
  let i := build ([pay 10 2 1 100,pay 11 2 1 4,pay 12 2 1 5,pay 15 1 2 4,
      {pay 16 1 2 amount with order:=order},pay 20 4 1 39,pay 25 4 1 61] ++ cash)
    ([debit 15 11 .refund,debit 16 source .refund] ++ tags) ds
    (a:=right) (told:=told) (knows:=kn) (cover:=ceil)
  let a := i.base.facts
  let g := fun j => if j=11 then some ⟨1,11,{refund:=four}⟩
                    else if j=12 then some ⟨1,12,{refund:=five}⟩ else a.grounds j
  {i with base:={i.base with facts:={a with grounds:=g}}}

def sealed : Copy := ⟨⟨.yes,.yes⟩,[],[],false⟩
def openCopy : Copy := {sealed with scope:=⟨.yes,.unknown⟩}
def torn : Copy := {sealed with scope:=⟨.yes,.no⟩,index:=[806]}
def denied : Copy := {torn with denies:=true}
def file (outgoing incoming : Copy) (ms : List Letter := []) : NoticeLedger.File :=
  ⟨⟨1,70⟩,ms,outgoing,incoming⟩
def gap := file openCopy sealed
def lost := file torn sealed
def hearsay := file torn openCopy
def told := input
def opening := input none
def doc := demand 39 20 33
def filed := input none (ds:=[doc])
def reduced := input none (ds:=[doc]) (cash:=[pay 41 2 4 17]) (tags:=[debit 41])
def together := askQ (ids:=[20,25]) (unit:=.together)
def byPost := askQ (ids:=[20,25]) (tr:=.dispatch)
def separatePost := {byPost with basis:=.regressOnly}
def answerFor (i : Request) (f := gap) (q := quoteQ) (m := Linked.Mode.ordinary)
    (v := Bases.Reading.separate) := ReceiptEvidence.run m v i f q

def prior (i : Request) (f := gap) (q := quoteQ) :=
  LocalReasons.fromList .ordinary .separate i f.raw q

def via (i : Request) (q : Question) (p : Path) :=
  (Channel.inquire i gap.raw q p).toOption.bind fun r => r.2.toOption



theorem surety33 :
    gap.raw = {packet [] 70 with sent:=⟨.yes,.unknown⟩} ∧
    gap.raw.outcome .delivery = .missed ∧ gap.raw.outcome .dispatch = .unknown ∧
    prior told (file sealed sealed) author = some freePair ∧
    prior told gap author = none ∧ prior told gap quoteQ = none ∧
    Channel.enough gap.raw author = true ∧ via told author .refund = none ∧
    via told quoteQ .repeatRegress = none ∧
    answerFor told gap author = some freePair ∧ answerFor told = some freePair ∧
    answerFor opening gap author = some freePair ∧ answerFor opening = some freePair ∧
    answerFor (input (amount:=6)) = none := by
  repeat' first | apply And.intro | rfl

def reasonsFor (i : Request) (m := Linked.Mode.ordinary) :=
  (ReceiptEvidence.inspect m .separate i lost quoteQ).2.map fun p =>
    p.2.map fun r => (r.1.id,r.2.1.map Model.Recourse.source,
      match r.2.2 with
      | .ok _ => some E.Status.supported
      | .error (.condition s) => some s
      | _ => none)

def rejected (n : Nat) (s : E.Status) : Except Integrated.Error Integrated.Report :=
  .error (.history (.primary (.recovery n (.condition s))))

def reversed := input none (four:=none) (five:=some false)
def ref (i : Request) := ReceiptEvidence.report .ordinary .separate i lost quoteQ

theorem grounds :
    (ref opening).first = rejected 15 .excluded ∧
    (ref opening).reviewed = some (rejected 15 .excluded) ∧
    reasonsFor opening = some [(15,[11],some .excluded),(16,[12],some .unknown)] ∧
    reasonsFor reversed = some [(15,[11],some .unknown),(16,[12],some .excluded)] ∧
    (ref reversed).first = rejected 15 .unknown ∧
    (ref reversed).positions = some freePair ∧
    (ref opening).positions = some freePair ∧
    (ref reduced).positions = some after17 ∧
    reasonsFor reduced = some [(15,[11],some .excluded),(16,[12],some .unknown),
      (41,[20],some .supported)] := by
  repeat' first | apply And.intro | rfl

def blank := file openCopy openCopy
def nobody := file torn denied
def noSend := file denied sealed
def sent : Letter := ⟨7,{msg 13 14 with sent:=⟨⟨1,13⟩,.yes⟩,got:=none}⟩
def positive := file torn sealed [sent]
def blocked : List RefundDoubt.Position :=
  [⟨20,39,none,0,39,false,false⟩,⟨25,61,none,0,61,false,false⟩]

theorem dispatch :
    (facts lost .delivery).occurred = .no ∧ facts lost .dispatch = ⟨.unknown,[806],[]⟩ ∧
    answerFor opening lost = some freePair ∧ answerFor opening lost byPost = none ∧
    answerFor opening gap byPost = none ∧
    (facts noSend .dispatch).occurred = .no ∧ answerFor opening noSend byPost = some freePair ∧
    audit positive = true ∧ positive.raw.outcome .dispatch = .performed ∧
    answerFor opening positive = some freePair ∧ answerFor opening positive author = some freePair ∧
    answerFor opening positive byPost = some blocked ∧
    answerFor opening positive separatePost = some onlyK ∧
    answerFor opening (file sealed sealed) byPost = some freePair ∧
    answerFor opening (file denied sealed [sent]) byPost = none := by
  repeat' first | apply And.intro | rfl

theorem silence :
    audit blank = true ∧ (facts blank .delivery).occurred = .unknown ∧
    answerFor opening blank = none ∧ answerFor told hearsay = none ∧
    answerFor opening (file torn torn) = none ∧
    audit nobody = true ∧ (facts nobody .delivery).occurred = .no ∧
    answerFor opening nobody = some freePair ∧ answerFor reduced nobody = some after17 ∧
    answerFor opening (file torn {sealed with scope:=⟨.no,.yes⟩}) = none ∧
    answerFor (input (some true)) lost = none ∧
    answerFor opening (file {torn with index:=[]} sealed) = none ∧
    answerFor opening (file {torn with scope:=⟨.conflict,.no⟩} sealed) = none := by
  repeat' first | apply And.intro | rfl

def regressed (n : Nat) := input none (ds:=[doc]) (cash:=[pay 41 2 4 n]) (tags:=[debit 41])
def two (e : Life.Event) (m : Model.Recourse) :=
  input none (ds:=[doc]) (cash:=[pay 41 2 4 17,e]) (tags:=[debit 41,m])
def second := two (pay 43 1 4 1) (debit 43 25 .refund)
def refund := input none (cash:=[pay 41 1 4 17]) (tags:=[debit 41 20 .refund])
def rest (n : Nat) := [usedD 20 39 n,bothFor 25 61]



theorem partialPayment :
    answerFor filed lost author = some (rest 0) ∧
    answerFor reduced lost author = some after17 ∧
    answerFor (regressed 18) lost = some (rest 18) ∧
    answerFor (regressed 39) lost = some (rest 39) ∧
    answerFor (regressed 40) lost = none ∧
    answerFor refund lost author = some [usedK 20 39 17,bothFor 25 61] ∧
    answerFor reduced lost together = some [usedD 20 39 17,justD 25 61] ∧
    answerFor second lost = some [usedD 20 39 17,usedK 25 61 1] ∧
    answerFor second lost together = none ∧
    answerFor (two (pay 43 1 4 1) (debit 43 20 .refund)) lost = none := by
  repeat' first | apply And.intro | rfl


theorem twoInOneDay :
    answerFor (two (pay 43 2 4 21) (debit 43)) lost = some (rest 38) ∧
    answerFor (two (pay 43 2 4 22) (debit 43)) lost = some (rest 39) ∧
    answerFor (two (pay 43 2 4 23) (debit 43)) lost = none ∧
    answerFor (two {pay 41 2 4 1 with order:=43} (debit 41)) lost = none ∧
    answerFor (two {pay 43 2 4 1 with order:=41} (debit 43)) lost = none ∧
    answerFor (input (order:=15)) lost = none ∧
    answerFor (input (source:=11)) lost = none ∧
    answerFor (input (ceil:=99)) lost = none ∧
    answerFor (input (tags:=[debit 16 12 .refund])) lost = none := by
  repeat' first | apply And.intro | rfl

def other := input none (some true) none (some false) [doc] [pay 41 2 4 17] [debit 41]
def unclear := input none none none (some false) [doc] [pay 41 2 4 17] [debit 41]

theorem knowledge :
    answerFor (input none none) lost author = none ∧
    answerFor (input none none) lost = some freePair ∧
    answerFor (input none (some true)) lost author = some onlyK ∧
    answerFor (input none (some true)) lost = some freePair ∧
    answerFor (input (right:=none)) lost = none ∧
    answerFor (input (right:=some false)) lost = some [justD 20 39,bothFor 25 61] ∧
    answerFor other lost = none ∧
    answerFor other lost quoteQ .compareLiteral = some after17 ∧
    answerFor other lost author .compareLiteral = none ∧
    answerFor unclear lost quoteQ .compareLiteral = none ∧
    reasonsFor other .compareLiteral =
      some [(15,[11],some .unknown),(16,[12],some .excluded),(41,[20],some .excluded)] := by
  repeat' first | apply And.intro | rfl

def receipt (l : Letter) : Copy := {sealed with index:=[801],papers:=[⟨801,l⟩]}
def one (l : Letter) := file torn (receipt l) [l]
def beforePay : Letter := ⟨7,msg 13 14 .yes⟩
def between : Letter := ⟨8,msg 18 23⟩
def afterPay : Letter := ⟨9,msg 19 26⟩
def twice (x y : Letter) := file torn
  {sealed with index:=[801,802],papers:=[⟨801,x⟩,⟨802,y⟩]} [x,y]

theorem deliveryTimes :
    answerFor opening (one beforePay) = some blocked ∧
    answerFor opening (one between) = some freePair ∧
    answerFor opening (one between) author = some [bothFor 20 39,justK 25 61] ∧
    answerFor reduced (one between) author = some [usedD 20 39 17,justK 25 61] ∧
    answerFor opening (one afterPay) author = some freePair ∧
    answerFor opening (twice between afterPay) author = some [bothFor 20 39,justK 25 61] ∧
    answerFor opening (twice beforePay between) = some blocked ∧
    answerFor opening (twice between ⟨8,msg 19 26⟩) = none ∧
    answerFor opening (twice between ⟨9,msg 19 23⟩) = none ∧
    answerFor opening (one ⟨7,msg 18 20⟩) = none ∧
    answerFor opening (one ⟨7,msg 13 14 .yes 2 3⟩) = none ∧
    answerFor opening (file torn {receipt beforePay with denies:=true} [beforePay]) = none ∧
    answerFor opening (file torn sealed [between]) = none ∧
    answerFor told (one between) = none := by
  repeat' first | apply And.intro | rfl



def provedPost := file {sealed with index:=[806],papers:=[⟨806,sent⟩]} sealed [sent]
def noPost := file sealed sealed

theorem counterexample :
    NoticeLedger.candidates lost [sent] = [noPost.observed,provedPost.observed] ∧
    NoticeLedger.compatible lost noPost.observed = true ∧
    NoticeLedger.compatible lost provedPost.observed = true ∧
    audit noPost = true ∧ audit provedPost = true ∧
    answerFor opening noPost = some freePair ∧ answerFor opening provedPost = some freePair ∧
    answerFor opening noPost byPost = some freePair ∧
    answerFor opening provedPost byPost = some blocked ∧
    answerFor reduced provedPost = some after17 ∧ answerFor reduced provedPost byPost = none ∧
    answerFor reduced positive = some after17 ∧ answerFor reduced positive byPost = none := by
  repeat' first | apply And.intro | rfl



theorem revised :
    answerFor reduced gap author = some after17 ∧
    answerFor (regressed 18) gap author = some [⟨20,39,some .repeatRegress,18,21,false,true⟩,
      ⟨25,61,none,0,61,true,true⟩] ∧
    answerFor reduced (one between) author = some [usedD 20 39 17,justK 25 61] ∧
    answerFor reduced (one between) quoteQ = some after17 ∧
    answerFor reduced (one ⟨8,msg 18 23 .unknown⟩) quoteQ = none := by
  repeat' first | apply And.intro | rfl


theorem witness :
    ∃ c, Witness .ordinary .separate (NoticeLog.complete reduced lost.raw author)
        lost.raw author c ∧ Other.table lost.raw author c = after17 ∧
      c.sheet.stamp = .conditional 15 .excluded ∧
      (∃ d, duty c.sheet.book 10 = some d ∧ Series.sources c.sheet.book d = [20,25]) ∧
      ∀ a, a ∈ after17 ↔ ∃ x ∈ c.costs, Matches .separate lost.raw author c x a := by
  have ok : ReceiptEvidence.run .ordinary .separate reduced lost author = some after17 :=
    partialPayment.2.1
  obtain ⟨c,w,h⟩ := existsCase ok
  obtain ⟨d,dk,_,ids,_⟩ := Bases.source _ _ _ _ _ _ w.series
  have stamp := congrArg (Option.map Frame.stamp) ((frame_iff ..).mpr w.ready)
  have st : some (Bases.Stamp.conditional 15 .excluded) = some c.sheet.stamp := stamp
  refine ⟨c,w,h,(Option.some.inj st).symm,⟨d,dk,ids.symm⟩,fun a => ?_⟩
  rw [←h]
  exact each w a

end Dogma.ReceiptEvidence.Tests
