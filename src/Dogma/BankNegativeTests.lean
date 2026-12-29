import Dogma.BankNegativeAccount
import Dogma.GuaranteeDefaultTests
import Dogma.GuaranteeTriggerTests

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

namespace Dogma.Guarantee.BankNegative.Trial
open Ceiling.Delay
open Ceiling.Delay.Trial (x t suit title data)
open Ledger (money)
def filing := suit.submitted
def last : Moment := ⟨16,9⟩
def w : Review.Dates := ⟨12,16⟩
def terms : Terms := ⟨{data with proof:=none},.broad,.absence⟩



def unpaid := {x with paid:=[]}
def denial := {unpaid with chosen:={unpaid.chosen with positive:=false}}
def solo (a : Ceiling.Delay.Case) : Book := ⟨a,none⟩

theorem refusal :
    active denial t=true ∧ Review.cleared (inquiry denial) denial.request .demand=true ∧
    Unified.fullFile (inquiry denial) denial.request=true ∧
    Review.Parcel.recognized (Ceiling.Delay.record denial) t denial.chosen=true ∧
    register (solo denial) t=some ⟨100,100,100⟩ ∧
    protect unpaid .different filing=some suit ∧
    Ceiling.Delay.report denial t .different .common=none ∧ protect denial .different filing=none ∧
    enforce denial .different t title=none ∧
    claim (solo unpaid) filing .different=some suit ∧
    claim (solo denial) filing .different=some suit ∧
    execution (solo denial) t .different title=some 100 := by
  repeat' first | apply And.intro | rfl

def earlier := money 42 15 2 9 60
def transfer (n : Nat) := money 43 16 7 8 n
def other := {Call.amended with requested:=60,main:={Call.amended.main with demand:=9}}
def peer : Entry :=
  ⟨other,x.stamps.map fun a => {a with demand:=9},⟨5,9,3,⟨15,1⟩,true⟩⟩
def mixed := {x with paid:=[earlier,transfer 40]}
def paired (a : Ceiling.Delay.Case) : Book := ⟨a,some peer⟩



theorem twoCalls :
    register (paired mixed) t=some ⟨100,0,0⟩ ∧
    Ceiling.Delay.Trial.due mixed=some (w,true,some 100,40,.delay) ∧
    protect mixed .different t=some {suit with amount:=60,submitted:=t} ∧
    review (paired mixed) t .different=some ⟨w,0,false,false⟩ ∧
    claim (paired mixed) t .different=none ∧
    claim (paired {mixed with paid:=[earlier,transfer 39]}) t .different=
      some {suit with amount:=1,submitted:=t} := by
  repeat' first | apply And.intro | rfl

def pair (ask : Nat) (yes : Bool) (more : Ledger.History := []) :=
  paired {x with
    request:={x.request with requested:=ask},paid:=earlier::more,
    chosen:={x.chosen with positive:=yes}}

def act (n : Nat) := {title with suit:={suit with amount:=n},awarded:=n}
def refused := pair 40 false
def approved := pair 40 true
def run (b : Book) (j := act 40) (d := terms) := answer b t .different d (some j)

theorem stages :
    review approved last .different=some ⟨w,40,false,false⟩ ∧
    claim approved last .different=none ∧
    review refused x.chosen.made .different=some ⟨w,40,true,false⟩ ∧
    claim refused x.chosen.made .different=some {suit with amount:=40,submitted:=x.chosen.made} ∧
    claim approved filing .different=some (act 40).suit ∧
    claim refused filing .different=some (act 40).suit ∧
    run approved=some ⟨⟨w,40,false,true⟩,true,some (60,none,some 60)⟩ ∧
    run refused=some ⟨⟨w,40,true,true⟩,true,some (60,none,some 60)⟩ := by
  repeat' first | apply And.intro | rfl



theorem requests :
    claim (pair 39 false) filing .different=some (act 39).suit ∧
    claim (pair 40 false) filing .different=some (act 40).suit ∧
    claim (pair 41 false) filing .different=some (act 40).suit ∧
    run (pair 41 false)=run refused ∧
    run (pair 39 false) (act 39)=some ⟨⟨w,39,true,true⟩,true,some (59,none,some 59)⟩ ∧
    review (pair 101 false) t .different=none := by
  repeat' first | apply And.intro | rfl

def byLast (u : Nat) := pair 40 true [transfer u]
def price (b : Book) := answer b t .different terms none

theorem punctual :
    price (byLast 39)=some ⟨⟨w,1,false,true⟩,false,some (2,none,some 2)⟩ ∧
    price (byLast 40)=some ⟨⟨w,0,false,false⟩,false,some zero⟩ ∧
    price (reverse (byLast 40).x peer)=some ⟨⟨w,0,false,false⟩,false,some zero⟩ ∧
    spent (byLast 40).x t=100 ∧
    price (byLast 41)=none ∧
    price (pair 40 false [transfer 40])=some ⟨⟨w,0,true,false⟩,false,some zero⟩ := by
  repeat' first | apply And.intro | rfl

def late (n : Nat) := pair 40 false [money 44 18 2 8 n]
def collect (b : Book) (j := act 40) (time := t) := execution b time .different j

theorem subsequent :
    collect (late 39) (act 40) ⟨18,0⟩=none ∧
    collect (late 39) (act 40) ⟨18,1⟩=some 40 ∧
    collect (late 39) (act 40) ⟨18,2⟩=some 1 ∧
    collect (late 40)=some 0 ∧ collect (late 41)=none ∧
    run (late 39)=some ⟨⟨w,1,true,true⟩,true,some (41,none,some 41)⟩ ∧
    run (late 40)=some ⟨⟨w,0,true,true⟩,true,some (40,none,some 40)⟩ ∧
    (run (late 39)).bind Answer.total=some 42 ∧
    (run (late 40)).bind Answer.total=some 40 ∧ run (late 41)=none := by
  repeat' first | apply And.intro | rfl

def j40 := act 40
def modifySuit (p : Ceiling.Delay.Demand) := {j40 with suit:=p}
theorem awards :
    collect refused {j40 with awarded:=39}=none ∧
    collect refused {j40 with awarded:=40}=some 40 ∧
    collect refused {j40 with awarded:=41}=none ∧
    collect refused (act 39)=none ∧ collect refused (act 41)=none ∧
    collect refused (modifySuit {j40.suit with original:=9})=none ∧
    collect refused (modifySuit {j40.suit with creditor:=2})=none ∧
    collect refused (modifySuit {j40.suit with respondent:=2})=none ∧
    collect refused (modifySuit {j40.suit with instrument:=6})=none ∧
    collect refused {j40 with inForce:=.unknown}=none ∧
    run refused {j40 with inForce:=.unknown}=
      some ⟨⟨w,40,true,true⟩,false,some (60,none,some 60)⟩ := by
  repeat' first | apply And.intro | rfl



def both := paired {refused.x with paid:=[]}
def first := reverse both.x peer
def j60 := {act 60 with suit:={(act 60).suit with original:=9}}

theorem concurrent :
    collect both=some 40 ∧ collect first j60=some 60 ∧ collect first=none ∧
    collect both j60=none ∧
    review (paired {(pair 41 false).x with paid:=[]}) t .different=none := by
  repeat' first | apply And.intro | rfl

def financial (n : Nat) : Outside :=
  ⟨{Call.Trigger.Trial.c with debt:={builder with units:=n}},
    {Call.Trigger.Trial.a with without:=200,actual:=60},33⟩
def dispute (b : Book) (o : Outside) := evaluate b t .different terms (some j40) o
def expected : Answer := ⟨⟨w,40,true,true⟩,true,some (60,none,some 60)⟩

theorem externalDebt :
    dispute refused (financial 39)=((some 39,some 140),some expected) ∧
    dispute refused (financial 40)=((some 40,some 140),some expected) ∧
    dispute refused (financial 41)=((some 41,some 140),some expected) ∧
    dispute refused (financial 300)=((some 300,some 140),some expected) ∧
    dispute refused {(financial 100) with principal:=Call.Trigger.Trial.ok}=
      ((some 0,some 140),some expected) ∧
    dispute refused {(financial 40) with damage:={(financial 40).damage with actual:=200}}=
      ((some 40,some 0),some expected) ∧
    dispute refused {(financial 40) with lossID:=34}=
      ((some 40,none),some expected) ∧
    (dispute refused (financial 300)).2.bind Answer.total=some 100 ∧
    earlier.what.units+expected.total.getD 0=160 := by
  repeat' first | apply And.intro | rfl




def missed (y : Ceiling.Delay.Case) := {y with stamps:=[Review.old]}
def forged (y : Ceiling.Delay.Case) := {y with chosen:={y.chosen with bank:=2}}
def reject (b : Book) := claim b filing .different

theorem counter :
    register (solo (missed denial)) t=some ⟨100,100,100⟩ ∧
    Review.cleared (inquiry (missed denial)) denial.request .demand=true ∧
    Unified.fullFile (inquiry (missed denial)) denial.request=false ∧
    reject (solo (missed denial))=none ∧
    reject (solo (forged denial))=none ∧
    reject (paired (forged refused.x))=none ∧
    reject (paired (missed refused.x))=none ∧
    reject (paired {refused.x with noPause:=.unknown})=none ∧
    reject ⟨refused.x,some {peer with stamps:=[]}⟩=none ∧
    reject ⟨both.x,some ⟨both.x.request,both.x.stamps,both.x.chosen⟩⟩=none := by
  repeat' first | apply And.intro | rfl

def misdirected := {transfer 40 with what:={(transfer 40).what with beneficiary:=2}}
def priorLate := paired {(pair 41 false).x with paid:=[{earlier with time:=⟨16,2⟩}]}

theorem receipts :
    register priorLate t=some ⟨100,40,40⟩ ∧ review priorLate t .different=none ∧
    run (pair 40 false [misdirected])=some expected ∧
    run (pair 40 false [{transfer 39 with uid:=earlier.uid}])=none ∧
    run (pair 40 false [transfer 20,money 43 17 1 8 20])=none ∧
    run (pair 40 false [money 43 16 0 8 1])=none ∧
    run (pair 40 false [money 43 16 2 7 1])=none ∧
    collect (byLast 39)=none ∧ collect (byLast 39) (act 1)=some 1 ∧
    collect (byLast 40)=none := by
  repeat' first | apply And.intro | rfl




def own := {Ceiling.Delay.Trial.loss with origin:=debt (basis refused)}
def documented : Terms := {terms with data:={data with proof:=some own}}
def unknown : Terms := {terms with data:={data with noPenalty:=.unknown}}
def limited := paired (Ceiling.Delay.Trial.seal {refused.x with limit:=.additional 40})

theorem damages :
    run refused j40 documented=some ⟨⟨w,40,true,true⟩,true,some (60,some 100,some 160)⟩ ∧
    (run refused j40 documented).bind Answer.total=some 200 ∧
    run refused j40 {terms with data:=data}=some expected ∧
    run refused j40 unknown=some ⟨⟨w,40,true,true⟩,true,none⟩ ∧
    run limited=some ⟨⟨w,40,true,true⟩,true,none⟩ ∧
    answer refused last .different terms none=some ⟨⟨w,40,true,false⟩,false,some zero⟩ ∧
    price (paired mixed)=some ⟨⟨w,0,false,false⟩,false,some zero⟩ := by
  repeat' first | apply And.intro | rfl



def partialPay (y : Ceiling.Delay.Case) := solo {y with paid:=[money 44 18 2 8 60]}
theorem partialPayment :
    collect (partialPay unpaid) title ⟨18,1⟩=some 100 ∧
    collect (partialPay unpaid) title ⟨18,2⟩=some 40 ∧
    collect (partialPay denial) title ⟨18,1⟩=some 100 ∧
    collect (partialPay denial) title ⟨18,2⟩=some 40 ∧
    collect (partialPay denial) {title with awarded:=99}=none := by
  repeat' first | apply And.intro | rfl

def special (n : Nat) :=
  run (solo (Ceiling.Delay.Trial.seal {denial with limit:=.additional n})) title

theorem separateLimit :
    special 39=some ⟨⟨w,100,true,true⟩,true,some (150,none,some 39)⟩ ∧
    special 40=some ⟨⟨w,100,true,true⟩,true,some (150,none,some 40)⟩ ∧
    special 41=some ⟨⟨w,100,true,true⟩,true,some (150,none,some 41)⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.BankNegative.Trial
