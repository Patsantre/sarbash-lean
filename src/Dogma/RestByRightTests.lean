import Dogma.RestByRight
import Dogma.TransitAssentTests
import Dogma.LoanClosingTests

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
namespace Dogma.Substitute.Receipt.RestByRight.Tests
open Property (Book)
open Closing (Assignment)
open Bilateral (primary)
open Bilateral.History.Trial (start)
open Property.Tests (claim gift presented note since eve spare)
open Property.Transit.Tests (early)
open Closing.Tests (deal old paper prior independent)

def clear : Standing := ⟨true,true⟩
def history (p : Pact) (x : Option Deed) (us : List Hand) : History :=
  ⟨p,[p],[⟨p.giver,p.key⟩,⟨p.receiver,p.key⟩],x,us⟩

def take : Moment := ⟨5,0⟩
def agree : Moment := ⟨2,0⟩



def issue : Bilateral.History.DealFile :=
  ⟨some ⟨11,77,⟨1,0⟩,⟨53,8,1,100⟩⟩,42,⟨12,77,since,⟨42,53,8,.money 1,100⟩⟩⟩
def debt : Bond := ⟨42,77,12,.agreement,8,53,.doAct,.money 1,100⟩
def before100 : Book := ⟨[debt,spare],none⟩
def offered (o : Object) (n : Nat) : File :=
  let e : Item Delivery := ⟨14,77,take,⟨42,8,53,o,n⟩⟩
  let p : Terms := ⟨13,42,8,53,agree,true,.substitute,o,n,false⟩
  ⟨p,[p],[⟨8,13⟩,⟨53,13⟩],⟨{e with time:=agree},13,e⟩,false⟩
def chattel := offered (.thing 17) 1
def coins := offered (.money 1) 40
def register (f : File) :=
  Property.Transit.record since debt f none before100 [spare] take
def pact17 : Pact := ⟨13,42,8,53,agree,.substitute,none,[17]⟩
def hand17 : Hand := ⟨chattel.trace,8,some ⟨13,.thing 17,53,take⟩⟩
def repay (u : Hand) := loan issue before100 [spare] (history pact17 none [u]) clear

theorem replayItem :
    Bilateral.History.atIssue .exactAmount issue agree = some debt ∧
    debt.direct chattel.trace.receipt = false ∧
    Loan.check issue chattel eve = some (debt,false) ∧
    Loan.check issue chattel take = some (debt,true) ∧
    register chattel = some ⟨some take,⟨[spare],none⟩⟩ ∧
    register coins = register chattel ∧
    register {coins with votes := [⟨8,13⟩,⟨53,15⟩]} = none ∧
    balanceAt debt {episode coins with terms := {coins.offer with intent := .ordinary}} take = 60 ∧
    repay hand17 eve = some ⟨none,before100,.waiting,[]⟩ ∧
    repay hand17 take = some ⟨some take,⟨[spare],none⟩,.waiting,[17]⟩ ∧
    repay {hand17 with owner := 9} take = some ⟨none,before100,.waiting,[]⟩ := by
  repeat' first | apply And.intro | rfl



def part (a : Assignment) (n : Nat) :=
  {a with bargain := {a.bargain with quantity := n}}
def gift52 := part gift 52
def offer8 (n : Nat) : Pact := ⟨103,41,10,20,agree,.substitute,some (claim,n),[]⟩
def case8 (n : Nat) (a : Assignment) :=
  history (offer8 n) (some ⟨a,(early note).trace⟩) []
def record8 (n : Nat) (a : Assignment) :=
  post since Property.Tests.original presented [spare] (case8 n a) clear take
def one : Cession.Right := {claim with b := {claim.b with units := 1}}
def split8 := Cession.splitAt claim gift.move 52

theorem replayPart :
    Closing.authorize gift52 = true ∧ Closing.pass gift52 = .shifted split8 ∧
    Closing.binds Property.Tests.original (early note) gift52 = false ∧
    Property.Transit.record since Property.Tests.original (early note) (some gift52) presented [spare] take = none ∧
    record8 52 gift52 = some ⟨some take,⟨[spare],some one⟩,.checked (.shifted split8),[]⟩ ∧
    record8 53 gift52 = some ⟨none,⟨[Property.Tests.original,spare],some one⟩,.checked (.shifted split8),[]⟩ ∧
    record8 53 gift = some ⟨some take,⟨[spare],none⟩,.checked (.shifted (Cession.splitAt claim gift.move 53)),[]⟩ ∧
    split8.acquired.terms.due = ⟨12,1⟩ ∧ split8.prior.b.creditor = 10 ∧
    split8.acquired.b.creditor = 20 ∧ split8.acquired.b.units = 52 := by
  repeat' first | apply And.intro | rfl


def due : Moment := ⟨8,1⟩
def p80 (n : Nat) (ks : List Key) : Pact :=
  ⟨600,8,10,20,⟨4,3⟩,.substitute,some (old,n),ks⟩
def transfer : Deed := ⟨part deal 52,paper.trace⟩
def file80 := history (p80 52 []) (some transfer) []
def initial : Book := ⟨[primary,independent],some old⟩
def keep := {old with b := {old.b with units := 1}}
def moved := Cession.splitAt old deal.move 52
def run (f : History) (v : Standing) := loan start initial [independent] f v
def live : Decision := ⟨none,initial,.waiting,[]⟩
def closed : Decision := ⟨some due,⟨[independent],some keep⟩,.checked (.shifted moved),[]⟩
def smaller : Decision :=
  ⟨none,⟨[primary,independent],some keep⟩,.checked (.shifted moved),[]⟩

theorem atReceipt :
    primary.units = 80 ∧ independent.units = 16 ∧
    run file80 clear ⟨4,3⟩ = some live ∧ run file80 clear ⟨4,5⟩ = some live ∧
    run file80 clear prior = some live ∧ run file80 clear due = some closed ∧
    closed.book.asset = some keep ∧ keep.b.creditor = 10 ∧ keep.b.units = 1 ∧
    closed.acquired = some {old with b := {old.b with creditor := 20, units := 52}} ∧
    run (history (p80 53 []) (some transfer) []) clear due = some smaller ∧
    run {file80 with deed := none} clear due = some live ∧
    loan start closed.book [] file80 clear due = none := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Admissible since primary initial [independent] file80 ∧
    Provided primary initial file80 clear due ∧
    ¬Provided primary initial file80 clear prior := by
  refine ⟨(check_iff ..).mp rfl,(completion_iff ..).mp rfl,?_⟩
  intro g
  have impossible : false = true := (completion_iff ..).mpr g
  cases impossible

def hand (i k : Key) (receive vest : Moment) : Hand :=
  let e : Item Delivery := ⟨i,7,receive,⟨8,10,20,.thing k,1⟩⟩
  ⟨⟨{e with time:=⟨4,5⟩},600,e⟩,10,some ⟨600,.thing k,20,vest⟩⟩
def last : Moment := ⟨8,2⟩
def seven := hand 15 7 take take
def nine := hand 16 9 prior last
def two (us : List Hand) := history {(p80 52 [7,9]) with portion := none} none us
def noNote : Book := ⟨[primary,independent],none⟩
def goodsAt (us : List Hand) := loan start noNote [independent] (two us) clear
def mixed := history (p80 52 [7,9]) (some transfer) [nine,seven]

theorem several :
    goodsAt [nine,seven] eve = some ⟨none,noNote,.waiting,[]⟩ ∧
    goodsAt [nine,seven] take = some ⟨none,noNote,.waiting,[7]⟩ ∧
    goodsAt [seven,nine] due = some ⟨none,noNote,.waiting,[7]⟩ ∧
    goodsAt [seven,nine] last = some ⟨some last,⟨[independent],none⟩,.waiting,[7,9]⟩ ∧
    goodsAt [seven,nine] last = goodsAt [nine,seven] last ∧
    goodsAt [seven] last = some ⟨none,noNote,.waiting,[7]⟩ ∧
    goodsAt [seven,{nine with vesting := none}] last = goodsAt [seven] last ∧
    goodsAt [seven,hand 16 7 prior last] last = none ∧
    goodsAt [seven,hand 15 9 prior last] last = none ∧
    goodsAt [seven,hand 16 9 prior take] last = goodsAt [seven] last := by
  repeat' first | apply And.intro | rfl

theorem mixedLast :
    run mixed clear prior = some {live with goods := [7]} ∧
    run mixed clear due = some {smaller with goods := [7]} ∧
    run mixed clear last = some {closed with goods := [7,9], concluded := some last} ∧
    run {mixed with hands := [seven,hand 16 9 prior prior]} clear due =
      some {closed with goods := [7,9]} ∧
    run {mixed with hands := [seven,hand 16 9 prior prior]} clear prior =
      some {live with goods := [7,9]} ∧
    run {mixed with deed := none} clear last = some {live with goods := [7,9]} := by
  repeat' first | apply And.intro | rfl

def change (a : Assignment) := {file80 with deed := some {transfer with x := a}}
def invalid : Standing := ⟨true,false⟩
def voidPact : Standing := ⟨false,true⟩
def unmoved : Decision := {live with title := .ineffective}
def stat := {transfer.x with facts := {cashPartBan := true}}
def pactBan := {transfer.x with terms := {deal.terms with ban := true}}
def challenged := {pactBan with terms := {pactBan.terms with knowledge := ⟨true,false⟩, action := some ⟨2,deal.move,due,none⟩}}

theorem distinctions :
    run file80 invalid due = some unmoved ∧
    run file80 voidPact due = some smaller ∧
    loan start noNote [independent] file80 clear due = some ⟨none,noNote,.absent,[]⟩ ∧
    run (change stat) clear due = some {live with title := .checked .restricted} ∧
    Closing.authorize pactBan = false ∧ run (change pactBan) clear due = some closed ∧
    (dispute challenged due).inSuit = true ∧ (dispute challenged due).ground = false ∧
    (dispute challenged due).defeated = false ∧ (dispute challenged due).liabilityPreserved = true ∧
    run (change challenged) clear due = some closed ∧
    run (change {transfer.x with bargain := {transfer.x.bargain with willTake := false}}) clear due =
      some {live with title := .checked .noTrigger} := by
  repeat' first | apply And.intro | rfl

theorem uncertain :
    answers since primary initial [independent] file80 .yes .unknown due =
      [(clear,closed),(invalid,unmoved)] ∧
    answers since primary initial [independent] file80 .unknown .yes due =
      [(clear,closed),(voidPact,smaller)] ∧
    answers since primary initial [independent] file80 .yes .conflict due = [] := by
  repeat' first | apply And.intro | rfl

def diverted :=
  {transfer.x with move := {deal.move with next := 21}, bargain := {transfer.x.bargain with toParty := 21}}
def swapped := {old with terms := {old.terms with due := ⟨21,1⟩}}
def altered := {transfer.x with right := swapped}
def revise (p : Pact) := history p file80.deed []

theorem attempts :
    run (revise (p80 0 [])) clear due = none ∧
    run (revise (p80 54 [])) clear due = none ∧
    run (change (part deal 54)) clear due = some {live with title := .checked .restricted} ∧
    run (change (part deal 0)) clear due = some {live with title := .checked .noPortion} ∧
    Closing.authorize diverted = true ∧ run (change diverted) clear due = none ∧
    Closing.authorize altered = true ∧ run (change altered) clear due = none ∧
    adjudicate initial.asset clear altered = .mismatch ∧
    run (change {transfer.x with move := {deal.move with date := prior}}) clear due = none ∧
    run {file80 with votes := [⟨10,600⟩]} clear due = none ∧
    run {file80 with library := [file80.pact,p80 53 []]} clear due = none ∧
    run (revise {file80.pact with purpose := .immediate}) clear due = none ∧
    run (revise {file80.pact with debt := 91}) clear due = none ∧
    run {mixed with hands := [hand 14 7 take take,nine]} clear last = none ∧
    run {mixed with hands := [hand 8 7 take take,nine]} clear last = none ∧
    loan start noNote [independent] (two []) clear last = some ⟨none,noNote,.waiting,[]⟩ ∧
    loan start noNote [independent] (revise {(p80 52 []) with portion := none}) clear due = none := by
  repeat' first | apply And.intro | rfl

def question : Cession.Warranty.Finding :=
  ⟨17,31,10,8,9,.foundational 87,true,true,deal.move⟩
def claimsAt (fs : List Cession.Warranty.Finding) (day : Nat) :=
  Cession.Warranty.Classification.notes deal.move fs due.day day [] false .broad .context

theorem absentClaim :
    outstanding noNote primary.key = 80 ∧
    claimsAt [question] 8 = [] ∧
    claimsAt [question] 9 = [⟨deal.move,20,10,.foundational 87,.invalid⟩] ∧
    claimsAt [{question with assignment := {deal.move with id := 15}}] 9 = [] ∧
    claimsAt [{question with established := false}] 9 = [] := by
  repeat' first | apply And.intro | rfl

theorem noApparentTitle :
    let z := Decision.mk none noNote .absent []
    z.acquired = none ∧ outstanding z.book primary.key = primary.units ∧
    (∀ k, Cession.Warranty.Classification.Request.mk deal.move 20 10 (.foundational k) .invalid ∈
      claimsAt [question] 9 ↔ ∃ f ∈ [question],
        Cession.Warranty.reaches deal.move due.day 9 f = true ∧ f.why = .foundational k) := by
  refine ⟨rfl,rfl,fun k => ?_⟩
  have ok : post since primary noNote [independent] file80 clear due =
      some ⟨none,noNote,.absent,[]⟩ := rfl
  exact (absenceReview (a:=transfer) (s:=moved) (r:=old) (n:=52) ok rfl rfl rfl rfl rfl
    [question] 9 (by decide) k).2.2.2.2.1



def figures (z : Decision) :=
  (outstanding z.book primary.key,held z.book.asset 10,held z.acquired 20,
    outstanding z.book independent.key)

theorem refute :
    (run file80 clear due).map figures = some (0,1,52,16) ∧
    (run file80 voidPact due).map figures = some (80,1,52,16) ∧
    (run file80 invalid due).map figures = some (80,53,0,16) ∧
    (run file80 clear prior).map figures = some (80,53,0,16) ∧
    (run {file80 with deed := none} clear last).map figures = some (80,53,0,16) ∧
    (run mixed clear due).map figures = some (80,1,52,16) ∧
    (run mixed clear last).map figures = some (0,1,52,16) ∧
    (loan start noNote [independent] file80 clear due).map figures = some (80,0,0,16) := by
  repeat' first | apply And.intro | rfl

theorem extraChecks :
    run (revise (p80 52 [7,7])) clear due = none ∧
    loan start noNote [independent] (history {(p80 52 []) with portion := none} none []) clear due = none ∧
    run {file80 with deed := some {transfer with trace := {paper.trace with agreement := 601}}} clear due = none ∧
    loan start {initial with debts := [primary,primary]} [primary] file80 clear due = none ∧
    loan start {initial with asset := some {old with b := {old.b with creditor := 21}}}
      [independent] file80 clear due = none ∧
    repay {hand17 with vesting := some ⟨13,.thing 17,54,take⟩} take =
      some ⟨none,before100,.waiting,[]⟩ ∧
    repay {hand17 with vesting := some ⟨15,.thing 17,53,take⟩} take =
      some ⟨none,before100,.waiting,[]⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Substitute.Receipt.RestByRight.Tests
