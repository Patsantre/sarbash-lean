import Dogma.LoanAccrualPeriods
import Dogma.CreditPriceTests
import Dogma.LoanLateTests

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

namespace Dogma.LoanAccrual.Tests
open Bilateral (issued stated primary)
open Bilateral.History.Trial (pay)

def usual : Mode := ⟨.citation,.received,.separate⟩
def breach := {usual with beginAt:=.overdue}
def broad := {usual with exemption:=.broad}
def causal := {usual with exemption:=.causal}
def business := {usual with circle:=.businessAssumption}
def preferred := {usual with circle:=.agreementPreferred}

def day (n : Nat) : Moment := ⟨n,3⟩
def firms : Context := {debtor:=.commercialCompany,creditor:=.commercialCompany,prerequisites:=.yes}
def votes (p : Terms) := [(p.debt.debtor,p),(p.debt.creditor,p)]
def sign (x : File) (p : Terms) := {x with paper:=p,approvals:=votes p}
def setFee (x : File) (e : Interest.Term) := sign x {x.paper with fee:=e}
def special (x : File) (e : Interest.Term) := {x with facts:={x.facts with law:=e}}
def wire (i n : Nat) (t : Moment) := {pay i n 0 with time:=t}
def part := wire 2 37 ⟨5,2⟩
def last := wire 3 43 ⟨8,1⟩
def paper : Terms := ⟨primary,.issue,day 3,.includeFee,false⟩
def loan : File := ⟨paper,votes paper,firms,some stated,issued,[part],day 6⟩
def complete (x : File) := {x with paid:=[part,last],cut:=day 8}

theorem loanTimes :
    run loan usual ⟨1,0⟩=none ∧
    figures loan usual ⟨1,1⟩=some (80,.yes,.no) ∧
    figures loan breach (day 3)=some (80,.yes,.no) ∧
    figures loan usual ⟨3,4⟩=some (80,.yes,.yes) ∧
    figures loan usual ⟨5,1⟩=some (80,.yes,.yes) ∧
    figures loan usual ⟨5,2⟩=some (43,.yes,.yes) ∧
    run loan breach (day 6)=some
      ⟨43,.specialContract,.received ⟨1,1⟩,.yes,.yes,.yes⟩ ∧
    figures loan usual ⟨6,4⟩=none ∧
    figures {loan with paid:=[pay 2 37 2]} usual (day 3)=some (43,.yes,.no) ∧
    figures {loan with paid:=[pay 2 37 2]} usual ⟨3,4⟩=some (43,.yes,.yes) ∧
    figures (complete loan) usual (day 6)=some (43,.yes,.yes) ∧
    figures (complete loan) usual ⟨8,1⟩=some (0,.no,.no) := by
  repeat' first | apply And.intro | rfl

def check (x : File) := figures x usual (day 6)
def fine := sign loan {paper with penalty:=true}

theorem independent :
    check (setFee loan .excludeFee)=some (43,.no,.yes) ∧
    check (setFee loan .silent)=some (43,.unknown,.yes) ∧
    check (setFee loan .unknown)=some (43,.unknown,.yes) ∧
    check (special loan .excludeFee)=some (43,.conflict,.yes) ∧
    check {loan with facts:={firms with prerequisites:=.unknown}}=some (43,.yes,.unknown) ∧
    check {loan with facts:={firms with prerequisites:=.no}}=some (43,.yes,.no) ∧
    check {loan with facts:={firms with prerequisites:=.conflict}}=some (43,.yes,.conflict) ∧
    check fine=some (43,.yes,.no) ∧
    check {fine with facts:={firms with retainInterest:=true}}=some (43,.yes,.yes) ∧
    check (setFee fine .excludeFee)=some (43,.no,.no) := by
  repeat' first | apply And.intro | rfl

def hold (prevents : Bool) : Redress.Delay.Span :=
  ⟨primary,⟨0,80⟩,day 5,day 6,prevents,false⟩
def withSpans (ss : List Redress.Delay.Span) :=
  {loan with facts:={firms with obstacles:=ss}}
def status := withSpans [hold false]
def blocked := withSpans [hold true]
def openAtTest (i : Nat) := Redress.Delay.openAt (calendar status (day 5)) i (day 5)

theorem readings :
    figures status broad (day 5)=some (43,.no,.no) ∧
    figures status usual (day 5)=some (43,.no,.yes) ∧
    figures status causal (day 5)=some (43,.yes,.yes) ∧
    figures blocked broad (day 5)=some (43,.no,.no) ∧
    figures blocked usual (day 5)=some (43,.no,.no) ∧
    figures blocked causal (day 5)=some (43,.no,.no) ∧
    figures blocked usual (day 6)=some (43,.yes,.yes) ∧
    figures (withSpans [hold false,hold false]) usual (day 5)=some (43,.no,.yes) ∧
    openAtTest 36=false ∧ openAtTest 37=true ∧ openAtTest 79=true ∧ openAtTest 80=false := by
  repeat' first | apply And.intro | rfl

def attacked (p : Item Delivery) := check {loan with paid:=[p]}

theorem reject :
    check {loan with agreement:=none}=none ∧
    check {loan with delivery:={issued with what:={issued.what with units:=79}}}=none ∧
    check (sign loan {paper with debt:={primary with source:=2}})=none ∧
    check {loan with paper:={paper with due:=day 7}}=none ∧
    check {loan with approvals:=[(10,paper),(10,paper)]}=none ∧
    attacked {part with what:={part.what with recipient:=21}}=none ∧
    attacked {part with what:={part.what with object:=.money 2}}=none ∧
    attacked {part with deal:=99}=none ∧ attacked {part with uid:=stated.uid}=none ∧
    check {loan with paid:=[part,wire 2 37 (day 6)]}=none ∧
    check {loan with paid:=[part,wire 4 44 (day 6)]}=none ∧
    check {loan with paid:=[part,last]}=none ∧
    check (withSpans [{hold true with part:=⟨37,50⟩}])=none ∧
    check (withSpans [{hold true with debt:={primary with key:=9}}])=none := by
  repeat' first | apply And.intro | rfl

def supply : Bond := ⟨9,7,12,.agreement,20,10,.doAct,.service 4,1⟩
def given : Item Delivery := ⟨1,7,⟨1,1⟩,⟨9,20,10,.service 4,1⟩⟩
def terms : Terms := ⟨{primary with source:=12},.service supply true,day 3,.silent,false⟩
def work : File := ⟨terms,votes terms,firms,none,given,[part,last],day 8⟩
def exempt := setFee work .excludeFee
def nowDue := sign work {terms with due:=given.time}
def together := {nowDue with paid:=[wire 2 80 given.time]}
def sole := {work with facts:={firms with debtor:=.individualBusiness}}
def privateDeal := {work with facts:={firms with debtor:=.household}}
def quote (x : File) (v : Mode) :=
  Price.servicePrice x v .refinancing Interest.line

theorem serviceTimes :
    run work usual (day 2)=some ⟨80,.companies,.received given.time,.yes,.yes,.no⟩ ∧
    run work breach (day 2)=some ⟨80,.companies,.after (day 3),.yes,.no,.no⟩ ∧
    figures work breach (day 3)=some (80,.no,.no) ∧
    figures work breach ⟨3,4⟩=some (80,.yes,.yes) ∧
    figures work usual (day 5)=some (43,.yes,.yes) ∧
    figures work usual (day 8)=some (0,.no,.no) ∧
    figures exempt usual (day 2)=some (80,.no,.no) ∧
    figures exempt usual (day 5)=some (43,.no,.yes) ∧
    quote work usual=some (8,578) ∧ quote work breach=some (8,338) ∧
    quote (setFee work .excludeFee) usual=none ∧
    quote {work with paid:=[part]} usual=none ∧
    figures {work with paid:=[part]} usual (day 6)=some (43,.yes,.yes) ∧
    quote {work with paid:=[wire 2 80 (day 3)]} usual=some (3,160) ∧
    quote {work with paid:=[wire 2 80 (day 3)]} breach=some (3,0) := by
  repeat' first | apply And.intro | rfl

theorem hypothesis :
    figures sole usual (day 2)=some (80,.no,.no) ∧
    figures sole business (day 2)=some (80,.yes,.no) ∧
    figures privateDeal business (day 2)=some (80,.no,.no) ∧
    figures work preferred (day 2)=some (80,.no,.no) ∧
    figures (setFee work .includeFee) preferred (day 2)=some (80,.yes,.no) ∧
    figures (special work .excludeFee) usual (day 2)=some (80,.no,.no) ∧
    figures (special work .unknown) usual (day 2)=some (80,.unknown,.no) ∧
    figures (special exempt .includeFee) usual (day 2)=some (80,.conflict,.no) ∧
    run together usual given.time=some ⟨0,.companies,.outside,.yes,.no,.no⟩ ∧
    run nowDue usual (day 2)=some ⟨80,.companies,.outside,.yes,.no,.yes⟩ ∧
    quote together usual=none ∧ quote nowDue usual=none ∧
    figures {work with paid:=[wire 2 80 given.time]} usual given.time=some (0,.no,.no) ∧
    check {work with paid:=[wire 2 80 ⟨1,0⟩]}=none ∧
    check (sign work {terms with fromAct:=.service supply false})=none ∧
    check (sign work {terms with fromAct:=.service {supply with source:=3} true})=none ∧
    check (sign work {terms with debt:={terms.debt with object:=.thing 1}})=none ∧
    check {work with delivery:={given with what:={given.what with recipient:=12}}}=none ∧
    check {work with paper:=exempt.paper}=none := by
  repeat' first | apply And.intro | rfl

def windows : List (Nat × Nat) := [(1,5),(4,9),(4,9)]
def ticks (x : File) (m : Mode) := days x m (fun _ => 3) windows
def citedTwice := special (complete loan) .includeFee

theorem collisions :
    run citedTwice usual (day 5)=some ⟨43,.both,.received issued.time,.yes,.yes,.yes⟩ ∧
    ticks citedTwice usual .useFee=[7,6,5,4,3,2,1] ∧
    ticks citedTwice breach .useFee=[7,6,5,4,3,2,1] ∧
    ticks citedTwice usual .delay=[7,6,5,4] ∧
    ticks work usual .useFee=[7,6,5,4,3,2,1] ∧
    ticks work breach .useFee=[7,6,5,4] ∧
    ticks exempt usual .useFee=[] ∧ ticks exempt usual .delay=[7,6,5,4] ∧
    ticks together usual .useFee=[] := by
  repeat' first | apply And.intro | rfl

open Interest.Deferred.Tests (full draft edit entrepreneur)
def prior := Interest.Deferred.Tests.part

theorem former :
    Price.sale full usual=some (8,1000) ∧
    Price.sale prior usual=some (8,760) ∧ Price.sale prior breach=some (8,360) ∧
    Price.sale entrepreneur usual=none ∧ Price.sale entrepreneur business=some (8,760) ∧
    Price.sale (edit prior {draft with onCredit:=.excludeFee}) usual=none ∧
    Price.sale {prior with project:={draft with onCredit:=.includeFee}} usual=none ∧
    Price.sale (edit prior {draft with dueDay:=1}) usual=none ∧
    Bilateral.History.Late.further Bilateral.History.Late.Tests.agreement
      Bilateral.History.Late.Tests.later=some (40,some true,some true) := by
  repeat' first | apply And.intro | rfl


def mixed := {work with paid:=[wire 2 37 given.time,last]}




theorem boundary :
    run mixed usual (day 2)=none ∧
    figures {work with paid:=[]} usual (day 2)=some (80,.yes,.no) ∧
    figures (sign {work with paid:=[]} {terms with debt:={terms.debt with object:=.thing 2}})
      usual (day 2)=none ∧
    figures (sign {work with paid:=[]} {terms with fromAct:=.service supply false})
      usual (day 2)=none ∧
    figures {work with paid:=[wire 2 80 ⟨1,2⟩]} usual given.time=some (80,.yes,.no) ∧
    quote {work with paid:=[wire 2 80 ⟨1,2⟩]} usual=some (1,0) := by
  repeat' first | apply And.intro | rfl



theorem notByDates :
    ∃ x y : File, Verified x ∧ Verified y ∧ Gap x ∧ Gap y ∧
      x.debt=y.debt ∧ x.delivery=y.delivery ∧ x.paid=y.paid ∧
      x.paper.due=y.paper.due ∧ x.facts=y.facts ∧
      figures x usual (day 5)=some (43,.yes,.yes) ∧
      figures y usual (day 5)=some (43,.no,.yes) := by
  refine ⟨work,exempt,(admissible_iff ..).mp rfl,(admissible_iff ..).mp rfl,
    (gap_iff ..).mp rfl,(gap_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl

end Dogma.LoanAccrual.Tests
