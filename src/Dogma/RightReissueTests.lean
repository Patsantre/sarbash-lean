import Dogma.RightReissueDefence
import Dogma.OneRightTrials
import Dogma.RetainedRightEdge
import Dogma.AttachedDefenceEdge

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

namespace Dogma.RightReissue.Tests
open Backing.Return Backing.Return.RetainedRight Backing.Return.RetainedRight.Common
open Backing.Return.Tests (transfer)
open Backing.Return.RetainedRight.Tests (title held right file divisible takeRight
  payment moneyBack refund counter certificate)
open Cession (Right Share)


def close := transfer 7 10 20 30 3 1 right
def again := transfer 7 20 10 30 4 1 right
def spent := file right [accept takeRight,accept payment,accept close] 20
def replacement := add (add spent again) moneyBack
def title451 := {title with b:={title.b with source:=451}}
def held451 := {held with b:={held.b with source:=451}}
def renewed : Origin :=
  ⟨title451,again,divisible,⟨certificate title451 0,held451,401,⟨4,1⟩⟩,33⟩

def legacy (o : Origin) (f : File) (r : Right) (n : Nat) :=
  certify .relative .no o f r (refund n) divisible

theorem oldIssue :
    (shares held close divisible).map (fun s => s.prior.b.units) = some 0 ∧
    (together .relative .no spent).map (fun x => (x.1.debt.balance,x.1.cover)) = [(0,.absent)] ∧
    legacy Trials.auth spent held 11 = [] ∧
    (legacy Trials.auth replacement held 11).map (fun (a,b,c,d,p) =>
      (a.taken,a.back,a.debt.balance,b.debt.balance,c.back,c.debt.balance,c.cover,
       d.debt.balance,p.prior.b.source,p.prior.b.units)) =
      [(60,30,30,35,41,19,RetainedRight.Tests.rest 19,35,450,19)] ∧
    Trials.auth.issueRow.uid = 101 ∧ again.uid = 401 := by
  repeat' first | apply And.intro | rfl

def sources (o : Origin) (r : Right) :=
  (legacy o replacement r 11).map fun (_,_,a,b,p) =>
    (a.debt.balance,b.debt.balance,p.prior.b.source,p.acquired.b.source)

theorem twoOrigins :
    sources Trials.auth held = [(19,35,450,450)] ∧
    sources renewed held451 = [(19,35,451,451)] ∧
    sources Trials.auth held451 = [] ∧ sources renewed held = [] := by
  repeat' first | apply And.intro | rfl


namespace Deposit
open AttachedDefence AttachedDefence.Tests
open Personal.Plea.Bargain.Tests (got)
def paper : Papers := .earnest (goodFaith 69) defaulted
def receipt (k : Key) : AttachedDefence.File :=
  {keep 69 with sale:={x with record:={x.record with events:=[{got 69 with uid:=k}]}}}
def duplicate := receipt 104
def changed := receipt 105
def mail (f : AttachedDefence.File) := dispatch f 1 ⟨5,1⟩ (some ⟨5,3⟩)

theorem gap :
    AttachedDefence.Admissible duplicate paper ∧ Possible duplicate paper .silent 1 ∧
    ¬ SameSale duplicate paper (directAct 1) ⟨6,1⟩ := by
  refine ⟨(AttachedDefence.admissible ..).mp rfl,(AttachedDefence.transfer ..).mp
    ⟨1,rfl,by decide,by decide⟩,?_⟩
  intro h
  have k := (PartialExchange.read_iff ..).mpr h.2.2.2
  have no : PartialExchange.read (ledger duplicate paper) (directAct 1).time=none := rfl
  rw [no] at k
  contradiction

theorem renumber :
    (ledger duplicate paper).rows.map Item.uid = [104,104] ∧
    AttachedDefence.run duplicate paper .silent (some (mail duplicate)) ⟨5,3⟩ =
      effect duplicate 69 0 ∧
    directResult duplicate paper (directAct 1) = none ∧
    Sale.available duplicate paper .silent = none ∧
    Sale.hear duplicate paper .silent (some (mail duplicate)) ⟨5,3⟩ = none ∧
    Sale.comparable duplicate paper (directAct 1) ⟨6,1⟩ = false ∧
    (ledger changed paper).rows.map Item.uid = [104,105] ∧
    Sale.comparable changed paper (directAct 1) ⟨6,1⟩ = true ∧
    Sale.available changed paper .silent = some 1 ∧
    directResult changed paper (directAct 1) = some ⟨0,0,1⟩ ∧
    Sale.hear changed paper .silent (some (mail changed)) ⟨5,2⟩ = idle changed 1 ∧
    Sale.hear changed paper .silent (some (mail changed)) ⟨5,3⟩ = effect changed 69 0 := by
  repeat' first | apply And.intro | rfl

theorem actual :
    ∃ l t y, l.what.action.size=(directAct 1).amount ∧
      Sale.hear changed paper .silent (some l) t=some y ∧ y.outcome=.exercised := by
  exact (Sale.linked changed paper .silent (directAct 1) ⟨6,1⟩
    ((AttachedDefence.admissible ..).mp rfl) rfl).mpr ⟨.inr (.inr rfl),by decide,_,show
      PartialExchange.effect (ledger changed paper) (directAct 1) ⟨6,1⟩=some ⟨0,0,1⟩ from rfl⟩
end Deposit

def grant (e : Event) (x : Right) : Document := ⟨e,.grant x,divisible⟩
def back (e : Event) (k : Key) : Document := ⟨e,.back k,divisible⟩
def firstDocs := [grant takeRight title,back close 101]
def documents (x : Right) (e : Event) : Book :=
  ⟨replacement.first.link,firstDocs ++ [grant again x,back e 401]⟩
def book (n : Nat) := documents title451 (refund n)
def test (n : Nat) := RightReissue.run .relative .no (book n) replacement (refund n)
def old : Lot := ⟨takeRight,held⟩
def live : Lot := ⟨again,held451⟩
def present (b : Book) (l : Lot) := check .relative .no b replacement (refund 11) l

def before : Report := ⟨right,60,30,⟨7,10,20,.restitution,30,30,by decide⟩,true,RetainedRight.Tests.rest 20⟩
def after : Report := ⟨right,60,41,⟨7,10,20,.restitution,19,19,by decide⟩,true,RetainedRight.Tests.rest 19⟩
def division : Share := ⟨certificate held451 19,certificate title451 11,601,⟨6,1⟩⟩
def correct : Finding := ⟨live,division,before,counter,after,counter⟩

theorem competition :
    replay (book 11) none (past spent) = some none ∧
    replay (book 11) none (past replacement) = some (some live) ∧
    test 11 = [correct] ∧ present (book 11) live = [correct] ∧
    present (book 11) old = [] ∧ present (book 11) ⟨again,held⟩ = [] ∧
    present (book 11) ⟨takeRight,held451⟩ = [] ∧
    present (documents title (refund 11)) old = [] ∧
    (present (documents title (refund 11)) ⟨again,held⟩).map
      (fun z => (z.part.prior.b.source,z.part.acquired.b.source)) = [(450,450)] ∧
    present (documents title (refund 11)) live = [] := by
  repeat' first | apply And.intro | rfl

theorem exact (z : Finding) :
    RightReissue.Admissible .relative .no (book 11) replacement (refund 11) z ↔ z=correct := by
  rw [←run_iff]
  change z ∈ test 11 ↔ _
  rw [competition.2.2.1]
  simp

theorem noOld {z : Finding} (h : z ∈ test 11) : takeRight.uid ≠ z.lot.receipt.uid := by
  exact (zeroPrefix (xs:=past spent) (ys:=[again,moneyBack]) h rfl rfl).2 takeRight (.head _)


def summary (n : Nat) :=
  (test n).map fun z =>
    (z.final.debt.balance,z.final.cover,z.final.rights.contractual,
     z.opposite.debt.balance,z.part.prior.b.source,z.part.acquired.b.source)



theorem changedVolume :
    (legacy Trials.auth replacement held 13).map (fun (_,_,c,_,p) =>
      (c.debt.balance,p.prior.b.source)) = [(17,450)] ∧
    (legacy renewed replacement held451 13).map (fun (_,_,c,_,p) =>
      (c.debt.balance,p.prior.b.source)) = [(17,451)] ∧
    summary 13 = [(17,.accessory .restitution 17,0,35,451,451)] ∧
    summary 9 = [(21,.accessory .restitution 20,0,35,451,451)] ∧
    summary 10 = [(20,.accessory .restitution 20,0,35,451,451)] ∧
    summary 11 = [(19,.accessory .restitution 19,0,35,451,451)] ∧
    summary 30 = [(0,.absent,0,35,451,451)] ∧ summary 31 = [] ∧ summary 0 = [] := by
  repeat' first | apply And.intro | rfl

def archived (docs : List Document) : Book := ⟨replacement.first.link,firstDocs ++ docs⟩
def forged (r : Right) := present (book 11) ⟨again,r⟩

theorem conflict :
    present (archived [back (refund 11) 401]) live = [] ∧
    present (archived [grant again title,grant again title451,back (refund 11) 401]) live = [] ∧
    present (archived [grant again title451,grant again title,back (refund 11) 401]) live = [] ∧
    present (archived [grant again title451,back (refund 11) 101]) old = [] ∧
    present (archived [grant again title451,back (refund 11) 101]) live = [] ∧
    present (archived [grant again title451,⟨refund 11,.back 401,{}⟩]) live = [] ∧
    forged {held451 with b:={held451.b with deal:=72}} = [] ∧
    forged {held451 with b:={held451.b with debtor:=71}} = [] ∧
    forged {held451 with b:={held451.b with basis:=.injury}} = [] ∧
    forged {held451 with terms:={held451.terms with due:=⟨11,2⟩}} = [] ∧
    present {book 11 with link:={replacement.first.link with provider:=99}} live = [] ∧
    present {book 11 with link:={replacement.first.link with
      main:={replacement.first.link.main with source:=41}}} live = [] := by
  repeat' first | apply And.intro | rfl

def useRow (e : Event) := RightReissue.run .relative .no (documents title451 e) replacement e
def withClose (row : Entry) :=
  {replacement with rows:=[accept takeRight,accept payment,row,accept again,accept moneyBack]}
def tryFile (f : File) := RightReissue.run .relative .no (book 11) f (refund 11)

theorem attacks :
    tryFile (withClose ⟨close,none⟩) = [] ∧
    tryFile (withClose ⟨close,some ⟨20,7,301,.no⟩⟩) = [] ∧
    tryFile (withClose ⟨close,some ⟨10,7,301,.yes⟩⟩) = [] ∧
    tryFile {replacement with cut:=⟨6,0⟩} = [] ∧
    (tryFile {replacement with cut:=⟨6,1⟩}).map
      (fun z => (z.final.debt.balance,z.final.debt.due)) = [(19,0)] ∧
    tryFile {replacement with invalid:=.unknown} = [] ∧
    tryFile {replacement with second:={replacement.second with inKind:=none}} = [] ∧
    useRow {refund 11 with deal:=18} = [] ∧
    useRow {refund 11 with what:={(refund 11).what with recipient:=21}} = [] ∧
    useRow {refund 11 with what:={(refund 11).what with object:=.right 46}} = [] ∧
    useRow {refund 11 with uid:=payment.uid} = [] ∧
    useRow {refund 11 with time:=⟨4,2⟩} = [] ∧
    (RightReissue.run .strict .no (book 11) replacement (refund 11)).map
      (fun z => (z.final.debt.balance,z.final.cover,z.opposite.cover)) = [(19,.absent,.absent)] := by
  repeat' first | apply And.intro | rfl



def short := transfer 7 10 20 29 3 1 right
def overlap : Book := ⟨replacement.first.link,
  [grant takeRight title,back short 101,grant again title451,back (refund 11) 401]⟩
def collision := {replacement with rows:=[accept takeRight,accept {payment with uid:=104},
  accept close,accept again,accept moneyBack]}
def reused := {refund 11 with uid:=104}
def collisionDocs := documents title451 reused

theorem attemptedRefutation :
    (together .relative .no (withClose (accept short))).map
      (fun (a,b) => (a.debt.balance,b.debt.balance)) = [(31,35)] ∧
    RightReissue.run .relative .no overlap (withClose (accept short)) (refund 11) = [] ∧
    resolve collisionDocs collision reused = some (live,{division with source:=104}) ∧
    RightReissue.run .relative .no collisionDocs collision reused = [] ∧
    (RightReissue.run .relative .no collisionDocs replacement reused).map
      (fun z => (z.part.source,z.final.debt.balance)) = [(104,19)] := by
  repeat' first | apply And.intro | rfl

def second (n : Nat) := transfer 7 10 20 n 6 2 right
def afterPart := add replacement (refund 11)
def twoDocs (n : Nat) := {book 11 with docs:=(book 11).docs ++ [back (second n) 401]}
def twoSteps (n : Nat) := RightReissue.run .relative .no (twoDocs n) afterPart (second n)

theorem repeatPart :
    tryFile afterPart = [] ∧
    check .relative .no (twoDocs 19) afterPart (second 19) live = [] ∧
    check .relative .no (twoDocs 19) afterPart (second 19) old = [] ∧
    (twoSteps 19).map (fun z => (z.lot,z.part.prior.b.units,z.final.debt.balance,
      z.final.cover,z.opposite.debt.balance)) = [(⟨again,division.prior⟩,0,0,.absent,35)] ∧
    twoSteps 20 = [] ∧
    (twoSteps 3).map (fun z => (z.final.debt.balance,Plea.returned z)) = [(16,14)] := by
  repeat' first | apply And.intro | rfl



def asserted : Bond := ⟨7,17,40,.restitution,10,20,.doAct,.right 45,30⟩
def call : Item AttachedDefence.Demand := ⟨910,88,⟨9,90⟩,⟨asserted,20,33,.collect,20⟩⟩
def petition : Plea.Request :=
  ⟨88,Personal.Plea.Catalogue.ban false,.admittedDebt,call,live⟩
def letter (n : Nat) : AttachedDefence.Letter :=
  ⟨911,88,⟨10,1⟩,⟨call,33,33,20,10,held451.b,⟨.decline,n⟩,some ⟨10,3⟩⟩⟩
def respond (n : Nat) (q : Plea.Request) (m : Option AttachedDefence.Letter) (pos : Nat) :=
  (Plea.hear .no (book n) replacement (refund n) q m ⟨10,pos⟩).map fun (z,y) =>
    (z.final.debt.basis,z.final.debt.due,y.available,y.outcome,y.opposed,y.refused,y.remaining)
def answerAt (n raised pos : Nat) := respond n petition (some (letter raised)) pos

theorem defence :
    respond 11 petition none 3 = [(.restitution,19,11,.openCall,0,0,20)] ∧
    answerAt 11 11 2 = [(.restitution,19,11,.ineffective,0,0,20)] ∧
    answerAt 11 11 3 = [(.restitution,19,11,.exercised,11,1,19)] ∧
    answerAt 11 10 3 = [(.restitution,19,11,.exercised,10,0,20)] ∧
    answerAt 11 12 3 = [(.restitution,19,11,.ineffective,0,0,20)] ∧
    answerAt 11 30 3 = [(.restitution,19,11,.ineffective,0,0,20)] ∧
    answerAt 9 9 3 = [(.restitution,21,9,.exercised,9,0,20)] ∧
    answerAt 30 30 3 = [(.restitution,0,30,.exercised,30,20,0)] ∧
    respond 11 {petition with position:=.waivedObjections} (some (letter 11)) 3 =
      answerAt 11 11 3 ∧
    respond 11 {petition with position:=.silent} (some (letter 11)) 3 = answerAt 11 11 3 := by
  repeat' first | apply And.intro | rfl

def message := (letter 11).what
def edit (s : AttachedDefence.Statement) := respond 11 petition (some {letter 11 with what:=s}) 3
def ignored := [((Obligations.Security.Basis.restitution),19,11,
  AttachedDefence.Outcome.ineffective,0,0,20)]
def changeDemand (d : AttachedDefence.Demand) :=
  respond 11 {petition with call:={call with what:=d}} none 3

theorem address :
    edit message = answerAt 11 11 3 ∧
    edit {message with toParty:=21} = ignored ∧
    edit {message with author:=34} = ignored ∧
    edit {message with debtor:=70} = ignored ∧
    edit {message with received:=none} = ignored ∧
    edit {message with ground:=held.b} = ignored ∧
    edit {message with ground:={held451.b with deal:=73}} = ignored ∧
    edit {message with answers:={call with uid:=909}} = ignored ∧
    respond 11 petition (some {letter 11 with deal:=89}) 3 = ignored ∧
    respond 11 petition (some {letter 11 with uid:=401}) 3 = ignored ∧
    respond 11 {petition with ticket:=old} none 3 = [] ∧
    changeDemand {call.what with against:=34} = [] ∧
    changeDemand {call.what with main:={asserted with deal:=18}} = [] ∧
    changeDemand {call.what with main:={asserted with basis:=.agreement}} = [] := by
  repeat' first | apply And.intro | rfl

def actualAnswer : AttachedDefence.Answer := ⟨call,11,.exercised,11,1,19⟩

theorem joined :
    (correct,actualAnswer) ∈
      Plea.hear .no (book 11) replacement (refund 11) petition (some (letter 11)) ⟨10,3⟩ ∧
    Plea.DebtorMay correct 11 ∧ ¬Plea.DebtorMay correct 12 ∧
    (∀ k n, correct.final.cover=.accessory k n ↔
      k=.restitution ∧ 0<n ∧ n=actualAnswer.remaining) := by
  have a : Plea.hear .no (book 11) replacement (refund 11) petition
      (some (letter 11)) ⟨10,3⟩ = [(correct,actualAnswer)] := rfl
  have m := List.mem_cons_self (correct,actualAnswer) []
  rw [←a] at m
  exact ⟨m,⟨by decide,by decide⟩,fun h => (by decide : ¬ 12+correct.final.debt.balance ≤
    Plea.gross correct) h.2,(Plea.fullEffect m rfl rfl).2.2.2.2⟩

theorem interval (n : Nat) :
    (∃ l t y, l.what.action.size=n ∧
      (correct,y) ∈ Plea.hear .no (book 11) replacement (refund 11) petition (some l) t ∧
      y.outcome=.exercised) ↔ 0<n ∧ n≤11 := by
  rw [Plea.possible_iff,and_iff_right ((exact correct).mpr rfl)]
  have called : Plea.Called (book 11) replacement (refund 11) correct petition :=
    (Plea.fits_iff ..).mp rfl
  rw [and_iff_right called]
  change (0<n ∧ n+19≤30) ↔ _
  omega

end Dogma.RightReissue.Tests
