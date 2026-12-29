import Dogma.ServiceViaLawDefence
import Dogma.ThirdInKindPost

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Dogma.ServiceViaLaw.Tests
open Replacement InnerGift GiftSeries
open ThirdInKind (event title referral Plea)
open ThirdInKind.Tests (act present ledger share terms debt receiptFor threaten free
  divided burden exception388 onAccount two lot will ten letter secondNotice later)




def job := Object.service 40
def workOrder (yes : Bool) := present (act job 10 703 2) 810 ⟨2,1⟩ yes
def done (n : Nat) (day := 2) (who := 30) : Item Delivery :=
  ⟨703,17,⟨day,1⟩,⟨7,who,20,.service 40,n⟩⟩
def full : Input := ⟨ledger job,workOrder false,some (done 10)⟩
def allTen := share job 10 0
def literal (i : Input) := verified i .citation {}
def left (i : Input) := (balanceAfter i).map (·.principal.units)
def refusal (i : Input) := {i with q := receiptFor i.q false}

theorem serviceEdge :
    Accepted full ∧ Attempt full.q ∧
    full.book.principal = ⟨7,17,5,.agreement,10,20,.doAct,.service 40,10⟩ ∧
    full.q.receipt = done 10 ∧ intake full.q = .unresolved ∧
    Cession.Third.transfer full.q.f {} terms 703 = none ∧
    Cession.Third.transfer (workOrder true).f {} terms 703 = some allTen ∧
    InnerGift.step full.book full.q = none ∧
    GiftSeries.cash (outside full.book) full.q = none ∧
    ThirdInKind.receive (outside full.book) full.q = none ∧
    ThirdInKind.verified full.book full.q .citation {} = none ∧
    law full.q (permit full.q) = some allTen ∧
    citation full = some ⟨.entitled 10,some allTen⟩ ∧
    author full = some (.intended,⟨.unreconciled,none⟩) ∧
    left full = some 0 ∧ literal full = some allTen ∧
    verified full .author {} = none ∧
    (refusal full).q.receipt = full.q.receipt ∧
    (refusal full).completed = full.completed ∧
    law (refusal full).q (permit (refusal full).q) = none ∧
    accepted (refusal full) = false ∧ literal (refusal full) = none := by
  refine ⟨(accepted_iff _).mp rfl,(attempt_iff _).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl

def four : Input :=
  ⟨ledger job,{present (act job 4 703 2) 810 ⟨2,1⟩ false with limits := divided},some (done 4)⟩
def fourOfTen := share job 4 6
def splitAtFour : Cession.Share :=
  ⟨⟨{debt job with units := 6},.ordinary,terms⟩,
    ⟨⟨7,17,5,.agreement,10,30,.doAct,.service 40,4⟩,.ordinary,terms⟩,703,⟨2,1⟩⟩

theorem partial_service :
    Accepted four ∧ Attempt four.q ∧ intake four.q = .mayRefuse ∧
    Foreign.PartialDefence.objections four.q.f.t = [.part] ∧
    left four = some 6 ∧ literal four = some fourOfTen ∧
    author four = some (.intended,⟨.unreconciled,none⟩) ∧
    Cession.explain (title four.q) (event four.q) four.q.cut (referral four.q {}) =
      .shifted splitAtFour ∧ Cession.Third.project splitAtFour = fourOfTen ∧
    fourOfTen.terms.due = ⟨7,0⟩ ∧ (∀ p, literal four = some p ↔ p = fourOfTen) := by
  refine ⟨(accepted_iff _).mp rfl,(attempt_iff _).mp rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro p
  rw [show literal four = some fourOfTen from rfl,Option.some.injEq,eq_comm]

def withLimits (i : Input) (l : Limits) := {i with q := {i.q with limits := l}}
def heavy := withLimits four {divided with greaterBurden := true}
def personalJob (i : Input) :=
  {i with q := {i.q with f := {i.q.f with t := {i.q.f.t with selectPerson := [.essence]}}}}
def danger : Input := {full with q := threaten full.q 30}

theorem different_questions :
    intake danger.q = .required ∧ intake (refusal danger).q = .required ∧
    literal (refusal danger) = none ∧
    intake (personalJob danger).q = .mayRefuse ∧
    (Foreign.PartialDefence.reply .listed (personalJob danger).q.f.t
      (some .accept)).authorized = some true ∧
    literal (personalJob danger) = some allTen ∧ literal (refusal (personalJob danger)) = none ∧
    Foreign.PartialDefence.objections (personalJob four).q.f.t = [.personal .essence,.part] ∧
    literal (personalJob four) = some fourOfTen ∧
    literal (withLimits full {personalBan := true}) = none ∧
    left heavy = some 6 ∧ citation heavy = some ⟨.entitled 4,none⟩ ∧ literal heavy = none ∧
    literal (withLimits four {}) = none ∧
    literal (withLimits four {divided with monetaryPartBan := true}) = some fourOfTen ∧
    verified four .citation burden = none ∧ ThirdInKind.permission four.q burden = some false ∧
    verified four .citation exception388 = none ∧ ThirdInKind.permission four.q exception388 = none := by
  repeat' first | apply And.intro | rfl



def postponed : Input :=
  ⟨ledger job,present (act job 10 703 3) 810 ⟨2,1⟩ false,some (done 10 3)⟩
def replacement : Input :=
  ⟨ledger job,present (act job 10 703 2 31) 810 ⟨2,1⟩ false,some (done 10 2 31)⟩
def otherTen := {allTen with acquired := {allTen.acquired with creditor := 31}}
def wrongDay : Input := {full with completed := some (done 10 3)}
def wrongPerson : Input := {full with completed := some (done 10 2 31)}
def laterDocument : Input :=
  {full with q := present (act job 10 703 2) 810 ⟨2,2⟩ false}

theorem substitution :
    literal wrongDay = none ∧ literal wrongPerson = none ∧
    literal {full with q := {full.q with receipt := done 10 3}} = none ∧
    literal {full with q := {full.q with receipt := done 10 2 31}} = none ∧
    literal {postponed with q := {postponed.q with cut := ⟨2,1⟩}} = none ∧
    literal postponed = some allTen ∧ (event postponed.q).move.date = ⟨3,1⟩ ∧
    author postponed = some (.intended,⟨.unreconciled,none⟩) ∧
    literal replacement = some otherTen ∧ author replacement = none ∧
    (event replacement.q).move.next = 31 ∧
    literal laterDocument = some allTen ∧ author laterDocument = none ∧
    (event laterDocument.q).move.date = ⟨2,1⟩ := by
  repeat' first | apply And.intro | rfl

def freeFour : Input :=
  {four with q := {free (act job 4 703 2) with limits := divided}}
def partlyPaid : Input :=
  {freeFour with q := {freeFour.q with f := {freeFour.q.f with otherCompensation := 1}}}
def agreed : Input := {full with q := workOrder true}
def separateDebt : Input := ⟨two job,onAccount job 10,some ⟨41,17,⟨5,1⟩,⟨7,30,20,job,10⟩⟩⟩

theorem voices :
    balanceAfter agreed = balanceAfter full ∧ citation agreed = citation full ∧
    literal agreed = some allTen ∧ author agreed = some (.given,⟨.noTransfer,none⟩) ∧
    verified agreed .author {} = none ∧
    literal separateDebt = some allTen ∧
    author separateDebt = some (.other,⟨.noTransfer,none⟩) ∧
    balanceAfter freeFour = balanceAfter four ∧ literal freeFour = some fourOfTen ∧
    author freeFour = some (.other,⟨.entitled 4,some fourOfTen⟩) ∧
    verified freeFour .author {} = some fourOfTen ∧
    literal partlyPaid = some fourOfTen ∧
    author partlyPaid = some (.other,⟨.notDetermined,none⟩) ∧
    (inner partlyPaid.q .splitAmount).right = .entitled 3 ∧
    (inner partlyPaid.q .indivisibleAct).right = .noTransfer ∧
    literal (original (ledger lot) (will false)) = some ten ∧
    author (original (ledger lot) (will false)) = author full := by
  repeat' first | apply And.intro | rfl





def atEight (i : Input) := {i with q := {i.q with cut := ⟨8,0⟩}}
def mail (ls : List Cession.Mail.Letter) : Cession.Mail.Box := ⟨.writing,ls,[]⟩
def objection (n : Nat) (t : Moment) : Plea :=
  ⟨some (debt job),⟨7,17,5,.agreement,10,30,.doAct,.service 40,n⟩,
    ⟨7,10,20,t,⟨5,1⟩,⟨6,0⟩,true⟩⟩
def atNotice := objection 4 ⟨4,2⟩
def reply (ls : List Cession.Mail.Letter) (r := Cession.Defence.Reading.basis)
    (e := atNotice) := hearing (atEight four) .citation {} (mail ls) r e

theorem notices :
    (event four.q).move = letter.about ∧ letter.about = secondNotice.about ∧
    reply [] = some (fourOfTen,true) ∧
    reply [secondNotice] = some (fourOfTen,true) ∧
    reply [secondNotice] .held = some (fourOfTen,false) ∧
    reply [secondNotice] .held {atNotice with plea := {atNotice.plea with available := ⟨4,2⟩}} =
      some (fourOfTen,true) ∧
    reply [secondNotice] .basis (objection 4 ⟨4,3⟩) = some (fourOfTen,false) ∧
    reply [secondNotice] .basis (objection 4 ⟨5,1⟩) = some (fourOfTen,false) ∧
    reply [letter,secondNotice] = some (fourOfTen,false) ∧
    reply [secondNotice,letter] = some (fourOfTen,false) ∧
    reply [{letter with about := (event postponed.q).move},secondNotice] = some (fourOfTen,true) ∧
    reply [{letter with names := 31},secondNotice] = some (fourOfTen,true) ∧
    reply [{letter with addressed := 11},secondNotice] = some (fourOfTen,true) ∧
    reply [{letter with sent := ⟨4,2⟩},secondNotice] = none ∧
    reply [] .basis (objection 10 ⟨4,2⟩) = none ∧
    reply [] .basis later = none ∧
    reply [] .basis {atNotice with debt := some {debt job with source := 6}} = none ∧
    reply [] .basis {atNotice with plea := {atNotice.plea with against := 31}} =
      some (fourOfTen,false) ∧
    hearing (atEight four) .author {} (mail []) .basis atNotice = none ∧
    hearing (atEight full) .citation {} (mail [secondNotice]) .basis (objection 10 ⟨4,2⟩) =
      some (allTen,true) := by
  repeat' first | apply And.intro | rfl



def differentActor (who : Person) : Input :=
  ⟨ledger job,act job 10 703 2 who,some (done 10 2 who)⟩
def staff : Input :=
  let q := full.q
  let frame := {q.f.t.frame with jobs := [Actor.staff]}
  {full with q := {q with f := {q.f with t := {q.f.t with frame}}}}
def quantity (n : Nat) : Input :=
  ⟨ledger job,{act job n 703 2 with limits := divided},some (done n)⟩

theorem attacks :
    literal {full with completed := none} = none ∧
    literal {four with completed := some (done 10)} = none ∧
    literal {full with completed := some {done 10 with uid := 704}} = none ∧
    literal {full with completed := some {done 10 with deal := 18}} = none ∧
    literal {full with completed := some (act lot 10 703 2).receipt} = none ∧
    literal {full with book := ledger lot} = none ∧
    literal {full with book := {full.book with principal := {debt job with source := 66}}} = none ∧
    literal {full with book := {full.book with history := [done 4 1]}} = none ∧
    literal (differentActor 10) = none ∧ literal (differentActor 20) = none ∧
    literal staff = none ∧ literal (quantity 0) = none ∧ literal (quantity 11) = none ∧
    literal (quantity 1) = some (share job 1 9) ∧
    literal {four with q := {four.q with terms := {terms with due := ⟨7,1⟩}}} = none ∧
    literal {four with q := ThirdInKind.Tests.setOfTen four.q} = none ∧
    literal {four with q := {four.q with f := {four.q.f with
      t := {four.q.f.t with divisible := false}}}} = none := by
  repeat' first | apply And.intro | rfl



theorem raw_insufficient :
    ¬ ∀ i j : Input, law i.q (permit i.q) = law j.q (permit j.q) → literal i = literal j := by
  intro k
  have e : some allTen = none := k full wrongPerson rfl
  cases e



theorem author_not_recoverable :
    ¬ ∃ f : Option GiftSeries.Account → Option Benefit.Statement → Option Portion,
      ∀ i, verified i .author {} = f (balanceAfter i) (citation i) := by
  rintro ⟨_,k⟩
  have e : some fourOfTen = none := (k freeFour).trans (k four).symm
  cases e

end Dogma.ServiceViaLaw.Tests
