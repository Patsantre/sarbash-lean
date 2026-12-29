import Dogma.InKindNextBalance
import Dogma.TakeoverOrderTests



set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

namespace Dogma.Assumption.Takeover.InKindNext.Tests
open Secondary Secondary.Means.Instant
open Secondary.Trials (call last reply)
open Takeover.Tests (a file early)
open Takeover.Order.Tests (law rule former)
open Offset

def goods := {a with subject := {a.subject with object := .thing 31}}
def pactCase := file goods
def rel := switched pactCase early

def facts (opposite : Nat) (kind := 31) : Facts :=
  let p := Means.Trials.passive opposite
  {Test.facts with
    principal := {Test.facts.principal with b := rel.debt, fungible := true}
    opposite := {p with b := {p.b with object := .thing kind}, fungible := true}
    otherRight := if opposite = 0 then .no else .yes}

def delivery (n : Nat) (t : Moment := ⟨2,0⟩) (i := 10) : Register.Event :=
  ⟨i,17,t,.payment ⟨7,2,1,.thing 31,n⟩⟩

def issue (entries : List Register.Event) (first refused next : Nat)
    (opposite := 0) (kind := 31) : File :=
  let c := {call with what := {call.what with amount := first}}
  let b : Docket := {
    facts := facts opposite kind, relation := rel,
    history := ⟨c,some (reply refused (some last))⟩, entries, bank := Test.bank 100 }
  ⟨pactCase,law [],{},b,⟨8,17,Secondary.Trials.cut,⟨1,3,7,3,31,next⟩⟩,.yes⟩

def unit := issue [delivery 99] 1 1 1
def branch (counter : Bool) : Choice := ⟨⟨true,counter,false,false⟩,false⟩
def evaluated (e : Evidence) : Option (Takeover.Order.Decision (Option Presentation.Prefix.Outcome)) :=
  some (.ordinary (some (.assessed e)))



def tally (f : File) (counter := false) :=
  (line f (branch counter)).map fun r =>
    (f.opening.credited,r.booked.cash,r.booked.net,r.booked.principalLeft,
      r.canOffset,r.canDebit,(ends r.maySeek).foldr max 0)

def amend (f : File) (d : Writ) : File :=
  {f with second := {f.second with what := d}}
def request (f : File) (r : Request) : File :=
  {f with book := {f.book with history := {f.book.history with
    request := {f.first with what := r}}}}
def answer (f : File) (r : Option Answer) : File :=
  {f with book := {f.book with history := {f.book.history with answer := r}}}
def records (f : File) (xs : List Register.Event) : File :=
  {f with book := {f.book with entries := xs}}
def changeFacts (f : File) (g : Facts) : File :=
  {f with book := {f.book with facts := g}}
def treatment (f : File) (v : Means.Reading) : File :=
  {f with view := {f.view with treatment := v}}

theorem lastUnit :
    primary pactCase 31 call.time = some rel ∧
    rel.debt.answer = ⟨1,2,.doAct,.thing 31,100⟩ ∧ rel.additional = 3 ∧
    primary pactCase 32 call.time = none ∧ primary (file a) 31 call.time = none ∧
    question unit = evaluated .yes ∧ tally unit = some (99,0,0,1,0,0,1) ∧
    question (amend unit {unit.second.what with amount := 2}) = evaluated .no ∧
    question (amend unit {unit.second.what with amount := 0}) = some (.ordinary none) ∧
    question (records unit [delivery 100]) = some (.ordinary (some (.spent 0))) ∧
    question (records unit [delivery 101]) = some (.ordinary (some (.spent 1))) := by
  repeat' first | apply And.intro | rfl



def shifted (t : Moment) := issue [delivery 99 t] 100 100 1
def later := shifted ⟨6,4⟩

theorem timing :
    question (shifted ⟨2,0⟩) = some (.ordinary (some (.oversized 1))) ∧
    question (shifted ⟨2,1⟩) = some (.ordinary none) ∧
    question later = evaluated .yes ∧ tally later = some (0,99,0,1,0,0,1) ∧
    question (amend later {later.second.what with amount := 2}) = evaluated .no ∧
    question (shifted Secondary.Trials.cut) = some (.ordinary none) ∧
    tally (shifted ⟨6,6⟩) = some (0,0,0,100,0,0,100) ∧
    question (records unit [delivery 99 ⟨6,4⟩]) = evaluated .unknown ∧
    question (records unit [delivery 99,delivery 1 ⟨6,4⟩ 11]) = evaluated .no ∧
    tally (records unit [delivery 99,delivery 1 ⟨6,4⟩ 11]) = some (99,1,0,0,0,0,0) := by
  repeat' first | apply And.intro | rfl

def waiting (endAt : Option Moment) (r : Option Answer := none) :=
  answer (request unit {unit.first.what with deadline := endAt}) r
def soon := some (Moment.mk 6 6)

theorem silence :
    question (waiting (some ⟨6,4⟩)) = evaluated .yes ∧
    question (waiting (some Secondary.Trials.cut)) = evaluated .no ∧
    question (waiting none) = evaluated .no ∧
    question (waiting soon (some (reply 1 (some last)))) = evaluated .yes ∧
    question (waiting soon (some (reply 1 none))) = evaluated .no ∧
    question (waiting soon (some (reply 1 soon))) = evaluated .no ∧
    question (waiting soon (some (reply 1 (some Secondary.Trials.cut)))) = some (.ordinary none) ∧
    question (waiting (some last) (some (reply 0 (some last)))) = evaluated .no ∧
    question (waiting (some last) (some (reply 0 (some ⟨5,10⟩)))) = evaluated .yes ∧
    question {waiting (some last) with complete := .unknown} = some (.ordinary none) ∧
    question (issue [delivery 98] 2 1 2) = evaluated .no ∧
    question (issue [delivery 98] 2 1 1) = evaluated .yes := by
  repeat' first | apply And.intro | rfl

def covered := issue [delivery 99] 1 1 1 1
def performed :=
  records covered [delivery 99,delivery 1 ⟨6,4⟩ 11]
def paper : Item Statement := ⟨31,18,⟨6,2⟩,⟨1,2,7,8,1,none⟩⟩
def sent : File :=
  {covered with book := {covered.book with papers := fun k => if k = 31 then some paper else none}}
def served (p : Person) := records sent [delivery 99,⟨14,18,⟨6,4⟩,.delivery 31 p⟩]

theorem actual :
    question covered = evaluated .no ∧ tally covered true = some (99,0,0,1,1,0,0) ∧
    tally sent true = tally covered true ∧ tally (served 3) true = tally covered true ∧
    tally (served 2) true = some (99,0,1,0,0,0,0) ∧
    tally performed true = some (99,1,0,0,0,0,0) ∧
    question (served 2) = evaluated .no ∧ question performed = evaluated .no ∧
    question (issue [delivery 99] 1 1 1 1 32) = evaluated .yes ∧
    tally (issue [delivery 99] 1 1 1 1 32) true = some (99,0,0,1,0,0,1) := by
  repeat' first | apply And.intro | rfl

def partialCover (next : Nat) := issue [delivery 98] 2 2 next 1
def opposite (p : Claim) := changeFacts covered {covered.book.facts with opposite := p}

theorem alternatives :
    question (partialCover 1) = evaluated .yes ∧
    question (partialCover 2) = evaluated .no ∧
    question (treatment (partialCover 1) .exhaust) = evaluated .no ∧
    question (treatment (partialCover 2) .complete) = evaluated .yes ∧
    question (opposite {(facts 1).opposite with fungible := false}) = evaluated .yes ∧
    question (opposite {(facts 1).opposite with term := .on ⟨6,6⟩}) = evaluated .yes ∧
    question (opposite {(facts 1).opposite with b := {(facts 1).opposite.b with creditor := 3}}) =
      evaluated .yes ∧
    question (changeFacts covered {covered.book.facts with barred := true}) = evaluated .yes ∧
    question (changeFacts covered {covered.book.facts with otherRight := .unknown}) =
      evaluated .unknown ∧
    question (changeFacts covered {covered.book.facts with otherRight := .conflict}) =
      evaluated .conflict := by
  repeat' first | apply And.intro | rfl

def joins (t : Moment) : File :=
  {unit with agreement := {pactCase with signed := ⟨goods,3,t⟩ :: pactCase.signed}}
def deferred (t : Moment) (timing := Timing.same) : File :=
  let f := issue [] 100 100 100
  let x := file {goods with delay := some t} early timing
  {f with agreement := x, book := {f.book with relation := switched x t}}

theorem agreement :
    question (deferred ⟨2,0⟩) = evaluated .yes ∧
    question (deferred ⟨2,1⟩) = evaluated .yes ∧
    question (deferred ⟨2,1⟩ .later) = none ∧
    question (deferred ⟨2,2⟩) = none ∧
    question {unit with agreement := file goods ⟨2,1⟩} = none ∧
    question (records (deferred ⟨2,0⟩) [delivery 99 ⟨1,9⟩]) = none ∧
    primary (joins ⟨3,2⟩).agreement 31 call.time = some rel ∧
    question (joins ⟨3,2⟩) = none ∧ question (joins ⟨6,6⟩) = evaluated .yes ∧
    question (changeFacts unit {unit.book.facts with
      principal := {unit.book.facts.principal with term := .on ⟨2,2⟩}}) = some (.ordinary none) ∧
    question {unit with sources := law [rule]} = some (.special .second rule) ∧
    question {unit with sources := law [former] .each} = some (.special .first former) ∧
    question {unit with sources := law [] .second .unknown} = some (.unresolved .second) ∧
    question {unit with book := {unit.book with bank := Test.bank 999 early}} = evaluated .yes := by
  repeat' first | apply And.intro | rfl

def changeReply (r : Reply) :=
  answer unit (some {reply 1 (some last) with what := r})
def original := (reply 1 (some last)).what


theorem substitutions :
    question (request unit {unit.first.what with debtor := 3}) = some (.ordinary none) ∧
    question (request unit {unit.first.what with key := 8}) = some (.ordinary none) ∧
    question (changeReply {original with toId := 4}) = some (.ordinary none) ∧
    question (changeReply {original with fromParty := 3}) = some (.ordinary none) ∧
    question (changeReply {original with refused := 2}) = some (.ordinary none) ∧
    question (amend unit {unit.second.what with debt := 8}) = some (.ordinary none) ∧
    question (amend unit {unit.second.what with against := 2}) = some (.ordinary none) ∧
    question (amend unit {unit.second.what with sender := 2}) = some (.ordinary none) ∧
    question (amend unit {unit.second.what with first := 4}) = some (.ordinary none) ∧
    question (amend unit {unit.second.what with kind := 32}) = some (.ordinary none) ∧
    question {unit with second := {unit.second with uid := 10}} = some (.ordinary none) ∧
    question {unit with second := {unit.second with time := call.time}} = some (.ordinary none) ∧
    question (records unit [delivery 99,delivery 1 ⟨6,4⟩ 10]) = some (.ordinary none) ∧
    question (records unit [{delivery 99 with what := .payment ⟨7,2,1,.thing 32,99⟩}]) =
      some (.ordinary none) ∧
    question (records unit [{delivery 99 with what := .payment ⟨7,2,1,.money 31,99⟩}]) =
      some (.ordinary none) ∧
    question (records later [{delivery 99 ⟨6,4⟩ with what := .payment ⟨7,2,1,.money 31,99⟩}]) =
      some (.ordinary none) := by
  repeat' first | apply And.intro | rfl


theorem witness :
    Reviewable unit ∧ (∃ c z, Permitted unit.view unit.rest unit.cut c z) ∧
      ∀ c z, Permitted unit.view unit.rest unit.cut c z → unit.n ≤ z :=
  (certain_iff unit).mp (by rfl)



theorem comparison :
    Takeover.Order.question pactCase unit.sources unit.view unit.book
      (Presentation.send 1) .yes = some (.ordinary none) ∧
    question unit = evaluated .yes ∧
    Later.seek ⟨true,false,false⟩ .unresolved .uncovered goods.subject 2 early
      Secondary.Trials.due unit.cut (issue [] 100 100 100).book.history
      (some ⟨3,unit.cut,100,⟨0,0,0⟩⟩) = some ⟨100,100,0,100⟩ ∧
    question (issue [] 100 100 100) = evaluated .yes := by
  repeat' first | apply And.intro | rfl



theorem counterexample :
    ∃ f c r, question f = evaluated .no ∧ line f c = some r ∧
      0 < r.booked.principalLeft ∧ r.canOffset = r.booked.principalLeft ∧
      r.booked.net = 0 ∧ f.opening.credited + r.booked.cash < f.agreement.text.subject.units := by
  refine ⟨covered,branch true,⟨⟨1,1,0,0⟩,1,⟨1,1⟩,1,0,⟨false,⟨0,0⟩⟩⟩,rfl,rfl,?_,rfl,rfl,?_⟩
  · exact Nat.zero_lt_succ 0
  exact Nat.lt_succ_self 99

end Dogma.Assumption.Takeover.InKindNext.Tests
