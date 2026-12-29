import Dogma.NotifierClueTransfer

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Dogma.NotifierClue.Tests
open Assumption Assumption.Inbox




def deal : Pact := {Assumption.Trials.two with business := ⟨false,false,false⟩}
def assent : Clause.Pair :=
  ⟨⟨Clause.Examples.clause,6,⟨1,0⟩⟩,⟨Clause.Examples.clause,1,⟨1,1⟩⟩⟩
def votes : List Wills.Entry := [⟨deal.ref,6,⟨2,0⟩⟩,⟨deal.ref,7,⟨2,1⟩⟩]
def sent : Moment := ⟨3,1⟩
def before : Moment := ⟨3,2⟩
def hit : Moment := ⟨3,3⟩
def proofDate : Moment := ⟨4,1⟩
def next : Moment := ⟨4,2⟩
def power : Notifier.Power := ⟨deal.ref,6,8,⟨2,0⟩,sent⟩
def proxy := Notifier.Rule.authorised [power]
def note (who : Person) : Letter := ⟨deal.ref,who,1,sent,some hit,proofDate⟩

theorem premises :
    Notifier.Formed deal votes hit assent ⟨2,1⟩ ∧
    deal.ref = ⟨17,21,91,4,1,6,7⟩ ∧
    Notifier.From proxy deal (note 8) := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,(Clause.covers_iff ..).mp rfl⟩,rfl,(Notifier.source_iff ..).mp rfl⟩

def earlierPower := Notifier.Rule.authorised [{power with lastDate := ⟨3,0⟩}]
def delayed := {note 8 with established := next}



theorem replay :
    Notifier.events proxy deal votes before assent [note 8] = some none ∧
    Notifier.events proxy deal votes hit assent [note 8] = some (some hit) ∧
    Notifier.read proxy deal votes hit hit assent [note 8] = some .unknown ∧
    Notifier.read proxy deal votes hit proofDate assent [note 8] = some (.changed hit) ∧
    Notifier.events proxy deal votes hit assent [delayed] = some (some hit) ∧
    Notifier.read proxy deal votes hit proofDate assent [delayed] = some .unknown ∧
    Notifier.read proxy deal votes hit next assent [delayed] = some (.changed hit) ∧
    Notifier.read earlierPower deal votes hit proofDate assent [note 8] = some .wait := by
  repeat' first | apply And.intro | rfl



def district : Detail := ⟨11,42⟩
def number : Detail := ⟨12,300⟩
def pair : Clues := ⟨district,some number⟩
def single (x : Detail) : Clues := ⟨x,none⟩
def lookup (p : Person) (k : Key) : Option Datum :=
  if p == 7 || p == 9 || p == 10 then
    match k with
    | 11 => some ⟨42,before,some hit⟩
    | 12 => some ⟨if p == 9 then 301 else 300,hit,some proofDate⟩
    | 13 => some ⟨55,sent,some sent⟩
    | _ => none
  else none

def book : Inventory := ⟨[7,9],lookup,some hit,some hit⟩
def file : Dossier := ⟨proxy,deal,votes,assent,book,proofDate⟩
def letter (c : Clues) : Notice :=
  ⟨17,21,91,4,1,6,.indirect c,8,1,sent,some hit,proofDate⟩
def mail := letter pair

theorem representative :
    mail.letter 7 = note 8 ∧
    transfer file [mail] before = some .wait ∧
    transfer file [mail] hit = some (.changed hit) ∧
    transfer file [mail] proofDate = some (.changed hit) ∧
    known file [mail] hit hit = some .unknown ∧
    known file [mail] hit ⟨4,0⟩ = some .unknown ∧
    known file [mail] before proofDate = some .wait ∧
    known file [mail] hit proofDate = some (.changed hit) ∧
    known file [mail] proofDate proofDate = some (.changed hit) ∧
    known file [mail] hit before = none := by
  repeat' first | apply And.intro | rfl

theorem control :
    known {file with rule := .wording} [mail] hit proofDate = some (.changed hit) ∧
    known {file with rule := .parties} [mail] hit proofDate = some .wait ∧
    known {file with rule := earlierPower} [mail] hit proofDate = some .wait ∧
    known file [{mail with recipient := 8}] hit proofDate = some .wait ∧
    known file [{mail with sender := 9}] hit proofDate = some .wait ∧
    known file [{mail with debt := 22}] hit proofDate = some .wait ∧
    known file [{mail with version := 5}] hit proofDate = some .wait ∧
    known file [{mail with sent := ⟨2,0⟩}] hit proofDate = some .wait ∧
    known file [{mail with established := before}] hit proofDate = some .impossibleDates ∧
    known file [{mail with delivered := none}] hit proofDate = some .wait ∧
    transfer {file with votes := votes.take 1} [mail] hit = none ∧
    known {file with consent := ⟨assent.first,assent.first⟩} [mail] hit proofDate = some .unknown := by
  repeat' first | apply And.intro | rfl

theorem distinctions :
    candidates .facts book hit (single district) = [7,9] ∧
    resolve .facts book hit (single district) = none ∧
    transfer file [letter (single district)] hit = some .unknown ∧
    known file [letter (single district)] hit proofDate = some .unknown ∧
    resolve .facts book hit (single number) = some 7 ∧
    known file [letter (single number)] hit proofDate = some (.changed hit) ∧
    resolve .facts book hit pair = some 7 ∧
    resolve .facts book hit ⟨number,some district⟩ = some 7 ∧
    resolve .facts book hit ⟨district,some district⟩ = none ∧
    resolve .facts book hit (single ⟨12,301⟩) = some 9 ∧
    known file [letter (single ⟨12,301⟩)] hit proofDate = some .wait ∧
    resolve .facts {book with people := []} hit pair = none := by
  repeat' first | apply And.intro | rfl

def alter (p : Person) (x : Option Datum) : Inventory :=
  {book with lookup := fun q k => if q == p && k == 12 then x else lookup q k}

def postpone := alter 7 (some ⟨300,hit,some next⟩)
def newlyKnown := alter 7 (some ⟨300,⟨4,0⟩,some next⟩)
def immediate := {mail with established := hit}



theorem clocks :
    known file [immediate] hit hit = some .unknown ∧
    known file [immediate] hit proofDate = some (.changed hit) ∧
    resolve (.byDate hit) book hit pair = none ∧
    resolve (.byDate proofDate) book hit pair = some 7 ∧
    transfer {file with book := postpone} [mail] hit = some (.changed hit) ∧
    known {file with book := postpone} [mail] hit proofDate = some .unknown ∧
    known {file with book := postpone} [mail] hit next = some (.changed hit) ∧
    transfer {file with book := newlyKnown} [mail] hit = some .unknown ∧
    known {file with book := newlyKnown} [mail] hit next = some .unknown ∧
    known {file with book := newlyKnown} [mail] proofDate next = some .unknown := by
  repeat' first | apply And.intro | rfl

def alone := {book with people := [7]}
def doubleBook := book.add 10
def doubleFile := {file with book := doubleBook}



theorem namesakes :
    lookup 7 13 = lookup 9 13 ∧ lookup 7 11 = lookup 9 11 ∧
    candidates .facts alone hit pair = [7] ∧
    candidates .facts book hit pair = [7] ∧
    known {file with book := alone} [mail] hit proofDate = known file [mail] hit proofDate ∧
    known {file with book := book.add 7} [mail] hit proofDate = some (.changed hit) ∧
    candidates .facts doubleBook hit pair = [10,7] ∧
    fits .facts doubleBook hit pair 7 = true ∧ fits .facts doubleBook hit pair 10 = true ∧
    transfer doubleFile [mail] hit = some .unknown ∧
    known doubleFile [mail] hit proofDate = some .unknown ∧
    known doubleFile [mail] hit next = some .unknown := by
  repeat' first | apply And.intro | rfl

theorem via_gap :
    transfer doubleFile [mail] hit = some .unknown ∧
    known doubleFile [mail] hit proofDate = some .unknown := by
  have x : Matches .facts doubleBook hit pair 7 := (fits_iff ..).mp rfl
  have y : Matches .facts doubleBook hit pair 10 := (fits_iff ..).mp rfl
  have h := twin_unresolved (m := mail) (c := pair) rfl rfl (by decide) (by decide)
    (matches_possible x) (matches_possible y) (by decide) .facts
  exact gap rfl h rfl



theorem missing_rival :
    resolve .facts book hit pair = some 7 ∧
    (¬ ∀ q, Compatible .facts book hit pair q → (q ∈ doubleBook.people ↔ q ∈ book.people)) ∧
    resolve .facts doubleBook hit pair = none := by
  refine ⟨rfl,?_,rfl⟩
  intro h
  have included10 := (h 10 ((possible_iff ..).mp rfl)).mp (by decide)
  exact (by decide : 10 ∉ book.people) included10

def crossed : Inventory :=
  {book with lookup := fun p k => if p == 7 && k == 11 then some ⟨43,sent,some hit⟩ else lookup p k}



theorem no_splicing :
    resolve .facts crossed hit (single number) = some 7 ∧
    resolve .facts crossed hit (single district) = some 9 ∧
    candidates .facts crossed hit pair = [] ∧
    known {file with book := crossed} [mail] hit proofDate = some .unknown ∧
    candidates .facts (alter 9 none) hit pair = [7,9] ∧
    known {file with book := alter 9 none} [mail] hit proofDate = some .unknown ∧
    known {file with book := alter 9 (some ⟨301,hit,some next⟩)} [mail] hit proofDate =
      some .unknown ∧
    known {file with book := alter 9 (some ⟨301,hit,some next⟩)} [mail] hit next =
      some (.changed hit) := by
  repeat' first | apply And.intro | rfl

theorem bounds :
    resolve .facts book hit pair = some 7 ∧
    resolve .facts {book with through := some before} hit pair = none ∧
    resolve .facts {book with through := none} hit pair = none ∧
    transfer {file with book := {book with certified := none}} [mail] hit = some (.changed hit) ∧
    known {file with book := {book with certified := none}} [mail] hit next = some .unknown ∧
    known {file with book := {book with certified := some before}} [mail] hit next = some .unknown ∧
    known {file with book := {book with certified := some next}} [mail] hit proofDate = some .unknown ∧
    known {file with book := {book with certified := some next}} [mail] hit next = some (.changed hit) ∧
    known file [mail] proofDate next = some (.changed hit) ∧
    transfer file [mail] next = some .unknown ∧ known file [mail] next next = some .unknown := by
  repeat' first | apply And.intro | rfl

def later7 := fromLetter {note 7 with sent := hit, delivered := some proofDate}
def pending8 := {mail with established := next}
def letters87 := [later7,pending8]



theorem mixed :
    transfer file letters87 proofDate = some (.changed hit) ∧
    known file letters87 proofDate proofDate = some .unknown ∧
    known file letters87 proofDate next = some (.changed hit) ∧
    known file letters87.reverse proofDate next = some (.changed hit) ∧
    known {file with rule := .parties} letters87 proofDate proofDate = some (.changed proofDate) ∧
    known file [later7,{pending8 with sender := 9}] proofDate proofDate = some (.changed proofDate) ∧
    known file [later7,mail] proofDate proofDate = some (.changed hit) ∧
    known {file with book := postpone} [later7,mail] proofDate proofDate = some .unknown ∧
    known {file with book := postpone} [later7,mail] proofDate next = some (.changed hit) ∧
    known doubleFile [later7,mail] proofDate next = some .unknown ∧
    known doubleFile [fromLetter (note 7),mail] proofDate next = some (.changed hit) := by
  repeat' first | apply And.intro | rfl



theorem loss :
    ¬ ∃ g : Letter → Option Progress, ∀ b : Inventory,
      g (mail.letter deal.ref.incoming) = known {file with book := b} [mail] hit proofDate := by
  rintro ⟨g,h⟩
  have bad := (h book).symm.trans (h doubleBook)
  change (some (Progress.changed hit) : Option Progress) = some .unknown at bad
  cases bad



theorem instance8 (b : Inventory) (seen : Moment) :
    (transfer {file with book := b} [mail] hit = some (.changed hit) ↔
      Identifies .facts b hit pair 7) ∧
    (known {file with book := b} [mail] hit seen = some (.changed hit) ↔
      hit.through seen = true ∧ hit.through proofDate = true ∧
      proofDate.through seen = true ∧ Identifies (.byDate seen) b hit pair 7) := by
  apply at_receipt (f := {file with book := b}) (m := mail) (s := ⟨2,1⟩) (c := pair)
    (d := hit) (t := hit) rfl premises.1 _ rfl rfl rfl rfl seen
  exact (relevant_iff ..).mp ((Notifier.tells_iff ..).mp rfl)

theorem separate_evidence :
    resolve (.byDate proofDate) book hit pair = some 7 ∧
    identify (.byDate proofDate) book pending8 = none ∧
    known file [pending8] hit proofDate = some .unknown ∧
    known file [pending8] hit next = some (.changed hit) ∧
    identify (.byDate proofDate) postpone mail = none ∧
    Notifier.read proxy deal votes hit proofDate assent [note 8] = some (.changed hit) ∧
    known {file with book := postpone} [mail] hit proofDate = some .unknown := by
  repeat' first | apply And.intro | rfl




theorem moved_receipt :
    Notifier.events proxy deal votes hit assent [{note 8 with delivered := some before}] =
      some (some before) ∧
    Notifier.read proxy deal votes hit proofDate assent [{note 8 with delivered := some before}] =
      some (.changed before) ∧
    known file [fromLetter {note 8 with delivered := some before}] hit proofDate =
      some (.changed before) ∧
    transfer file [{mail with delivered := some before}] hit = some .unknown ∧
    known file [{mail with delivered := some before}] hit proofDate = some .unknown ∧
    known file [{mail with delivered := some before}] hit next = some .unknown := by
  repeat' first | apply And.intro | rfl

end Dogma.NotifierClue.Tests
