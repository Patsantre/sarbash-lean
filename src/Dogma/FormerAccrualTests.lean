import Dogma.FormerAccrualDemand
import Dogma.PaymentOrder

set_option autoImplicit false
namespace Dogma.FormerAccrual.Tests
open Personal.Amend.FormerRate (Loan Price Letter vote valid assess)
open Personal.Amend.FormerRate.Period
open Personal.Amend.FormerRate.Period.Portions
open Obligations.Surety (Component)

def parties : Personal.Amend.Chain.Parties := ⟨7,100,0,1,2⟩
def agreement (p : Price) (cut : Nat) (portion : Portion := .interest)
    (cap := 150) (test := Measure.gross) : Agreement :=
  ⟨⟨parties,⟨71,0,p⟩,cut,cut,cap,{},.final⟩,0,portion,test⟩

def letter (p : Price) (e : Evidence) (start : Nat) (risk harm : Bool)
    (received := 2) (effective := 2) : Edit :=
  let w : Letter := ⟨parties,⟨72,received,effective⟩,p,e⟩
  ⟨⟨parties,⟨72,2,p⟩,risk,harm,some w⟩,start,some start⟩
def agreed := Act.mutual true true
def ask (n : Nat) : Request := { link := parties, amount := n }



def readout (f : File) (q : Request) :=
  (evaluate f q).map fun a => (a.ground,a.left.face,a.left.free,a.available,a.grant)



def longLoan := agreement ⟨80,25,10⟩ 14
def old := (book longLoan).original
def extended (d : Nat) (e : Evidence := .no) := letter ⟨100,30,13⟩ e d true false
def mixed (d : Nat) (e : Evidence := .no) : File :=
  {terms := longLoan, edit := extended d e, act := agreed}

theorem eleventhDay :
    (extended 3).text.days = 10 ∧ (extended 2).text.days = 11 ∧
    (extended 2).row.link = longLoan.loan.link ∧
    vote longLoan.loan none (extended 2).row = .no ∧
    startOK (book longLoan) [extended 2] = true ∧
    valid longLoan.loan 0 (extended 2).row = true ∧
    matched (extended 2) = true ∧ (extended 2).row.timeRisk = true ∧
    accepted longLoan old = 20000 ∧
    (Portions.step longLoan (initial longLoan) (extended 2) false).basis = old ∧
    joint longLoan [extended 3] =
      (some (extended 3).text,[⟨(extended 3).text,old,20000⟩]) ∧
    ((extended 3).text.value .principal,(extended 3).text.value .both,
      (extended 3).text.edition.price.due) = (100000,130000,13) ∧
    (old.edition.key,old.edition.price.due,(State.mk (extended 3).text old 20000).limit
      (book longLoan)) = (71,10,20000) ∧
    check (book longLoan) 0 (extended 2) = false ∧
    joint longLoan [extended 2] = (none,[]) ∧
    (assess longLoan.loan [(extended 2).row]).map
      (fun r => (r.position.basis.price.due,r.payable)) = [(10,10000)] := by
  repeat' first | apply And.intro | rfl



theorem answerChanged :
    joint longLoan [extended 2 .yes] = (none,[]) ∧
    debtor (mixed 2) = some (extended 2).text ∧
    debtor (mixed 2 .yes) = some (extended 2).text ∧
    readout (mixed 3) (ask 33000) = [(.retained,30000,20000,20000,20000)] ∧
    readout (mixed 2) (ask 33000) = [(.retained,33000,20000,20000,20000)] ∧
    readout (mixed 2 .yes) (ask 33000) = [(.consent,33000,33000,33000,33000)] ∧
    readout (mixed 2) (ask 20000) = [(.retained,33000,20000,20000,20000)] ∧
    readout (mixed 2 .yes) (ask 20001) = [(.consent,33000,33000,33000,20001)] := by
  repeat' first | apply And.intro | rfl

def onDay (f : File) (u : Nat) : File :=
  {f with terms := {f.terms with loan := {f.loan with cut := u,known := u}}}

theorem calendarEleven :
    readout (onDay (mixed 2) 11) (ask 20000) = [(.retained,27000,20000,0,0)] ∧
    readout (onDay (mixed 2) 11) {ask 20000 with timing := .daily} =
      [(.retained,27000,20000,20000,20000)] ∧
    readout (onDay (mixed 2 .yes) 11) {ask 27001 with timing := .daily} =
      [(.consent,27000,27000,27000,27000)] ∧
    readout (onDay (mixed 2 .yes) 12) {ask 27001 with timing := .daily} =
      [(.consent,30000,30000,30000,27001)] := by
  repeat' first | apply And.intro | rfl


def extras : Extra := ⟨6000,10000,1500⟩
def rate (e : Evidence) : File :=
  {terms := agreement ⟨80,25,11⟩ 11 (.before .both),
   edit := letter ⟨80,30,11⟩ e 0 false false, act := agreed,
   originalExtra := extras, revisedExtra := extras, otherCover := fun _ => true}

def comparison (f : File) :=
  [Component.principal,.interest,.penalty,.damages,.courtCosts].map fun c =>
    (FormerAccrual.before f c,after f c)

theorem onlyRate (e : Evidence) : OnlyRate (rate e) :=
  ⟨⟨rfl,rfl,rfl⟩,rfl,by change 25 < 30; decide⟩

theorem rateEleven :
    registered (rate .no) = true ∧
    comparison (rate .no) =
      [(80000,80000),(22000,25600),(6000,6000),(4000,4000),(1500,1500)] ∧
    (past (rate .no) 11,future (rate .no) 11) = (2,9) ∧
    (rate .no).new.parts.interest = 26400 ∧
    readout (rate .no) (ask 22000) = [(.retained,25600,22000,22000,22000)] ∧
    readout (rate .no) (ask 22001) = [(.retained,25600,22000,22000,22000)] ∧
    readout (rate .yes) (ask 22001) = [(.consent,25600,25600,25600,22001)] ∧
    readout (rate .yes) (ask 25601) = [(.consent,25600,25600,25600,25600)] ∧
    readout (onDay (rate .yes) 10) (ask 22001) = [(.consent,23200,23200,0,0)] ∧
    readout (onDay (rate .yes) 10) {ask 22001 with timing := .daily} =
      [(.consent,23200,23200,23200,22001)] := by
  repeat' first | apply And.intro | rfl



def term (pct : Nat) (harm : Bool) (e : Evidence := .no) : File :=
  {terms := agreement ⟨80,pct,10⟩ 11 (.before .both),
   edit := letter ⟨80,pct,11⟩ e 0 true harm, act := agreed}

theorem onlyTerm (pct : Nat) (harm : Bool) (e : Evidence) : OnlyTerm (term pct harm e) :=
  ⟨⟨rfl,rfl,rfl⟩,rfl,by change 10 < 11; decide⟩

theorem extension :
    comparison (term 25 false) = [(80000,80000),(20000,22000),(0,0),(0,0),(0,0)] ∧
    readout (term 25 false) (ask 20001) = [(.retained,22000,20000,20000,20000)] ∧
    readout (term 25 false .yes) (ask 20001) = [(.consent,22000,22000,22000,20001)] ∧
    readout (onDay (term 25 false) 10) (ask 1) = [(.retained,20000,20000,0,0)] ∧
    readout (term 25 false .yes) {ask 20001 with capital := ⟨10,80⟩} =
      [(.consent,20000,20000,20000,20000)] ∧
    readout (term 25 false .yes) {ask 20001 with capital := ⟨11,80⟩} =
      [(.consent,22000,22000,22000,20001)] := by
  repeat' first | apply And.intro | rfl

theorem riskAlone :
    (term 0 false).edit.row.timeRisk = true ∧
    comparison (term 0 false) = [(80000,80000),(0,0),(0,0),(0,0),(0,0)] ∧
    readout (term 0 false) (ask 1) = [(.neutral,0,0,0,0)] ∧
    readout (term 0 true) (ask 1) = [(.retained,0,0,0,0)] ∧
    readout (term 0 true .yes) (ask 1) = [(.consent,0,0,0,0)] ∧
    (backing (term 0 true) .retained).edition.price.due = 10 ∧
    debtor (term 0 true) = some (term 0 true).new := by
  repeat' first | apply And.intro | rfl



def power : Unilateral.Rule := ⟨7,1,.alter,.agreement⟩
def single (rules : List Unilateral.Rule) (key : Key := 72) (day := 1) : Act :=
  let q : Unilateral.Question :=
    ⟨⟨7,⟨1,true,true⟩,⟨0,true,true⟩⟩,.alter,rules,[],true⟩
  .single .notAll q [⟨key,7,⟨day,0⟩,⟨1,0,.alter⟩⟩] 1 true

def unilateral (rules : List Unilateral.Rule) (key : Key := 72) (day := 1) :=
  {rate .yes with act := single rules key day}

theorem admissibility :
    debtor (unilateral []) = some (rate .yes).old ∧
    debtor (unilateral [power]) = some (rate .yes).new ∧
    readout (unilateral []) (ask 22001) = [(.blocked,22000,22000,22000,22000)] ∧
    readout (unilateral [power]) (ask 22001) = [(.consent,25600,25600,25600,22001)] ∧
    grounds (unilateral [power] 73) = [.blocked] ∧
    grounds (unilateral [power] 72 2) = [.blocked] ∧
    grounds {rate .yes with act := .mutual true false} = [.blocked] ∧
    grounds {term 0 true with act := .mutual false true} = [.blocked] ∧
    grounds {rate .no with act := single [power]} = [.retained] := by
  repeat' first | apply And.intro | rfl

def withCap (n : Nat) (m : Measure) : File :=
  {rate .no with terms := agreement ⟨80,25,11⟩ 11 (.before .both) n m}
def capitalOnly := {rate .no with terms := agreement ⟨80,25,11⟩ 11 (.before .principal)}

theorem separateLimits :
    readout (withCap 22 .gross) (ask 22001) = [(.retained,25600,22000,22000,22000)] ∧
    readout (withCap 22 .afterLimit) (ask 22001) = [(.neutral,25600,22000,22000,22000)] ∧
    readout (withCap 23 .afterLimit) (ask 22001) = [(.retained,25600,22000,22000,22000)] ∧
    readout (withCap 0 .gross) (ask 1) = [(.retained,25600,0,0,0)] ∧
    readout capitalOnly (ask 1) = [(.neutral,25600,0,0,0)] := by
  repeat' first | apply And.intro | rfl

theorem balances :
    readout (rate .no) {ask 22000 with byDebtor := 3600} =
      [(.retained,22000,22000,22000,22000)] ∧
    readout (rate .no) {ask 22000 with byDebtor := 3601} =
      [(.retained,21999,22000,21999,21999)] ∧
    readout (rate .no) {ask 22000 with bySurety := 3600} =
      [(.retained,22000,18400,18400,18400)] ∧
    readout (rate .no) {ask 1 with bySurety := 22000} =
      [(.retained,3600,0,0,0)] ∧
    readout (rate .no) {ask 1 with byDebtor := 25600} =
      [(.retained,0,22000,0,0)] ∧
    readout (rate .no) {ask 1 with capital := ⟨2,40⟩} =
      [(.retained,14800,13000,13000,1)] ∧
    readout (rate .no) {ask 1 with capital := ⟨2,80⟩} =
      [(.retained,4000,4000,4000,1)] ∧
    readout (rate .no) {ask 1 with capital := ⟨2,80⟩,byDebtor := 4000} =
      [(.retained,0,4000,0,0)] := by
  repeat' first | apply And.intro | rfl

theorem defective :
    evaluate (rate .no) {ask 1 with byDebtor := 25601} = [] ∧
    evaluate (rate .no) {ask 1 with bySurety := 22001} = [] ∧
    evaluate (rate .yes) {ask 1 with capital := ⟨2,81⟩} = [] ∧
    evaluate (rate .yes) {ask 1 with capital := ⟨12,1⟩} = [] ∧
    evaluate (rate .yes) {ask 1 with link := {parties with creditor := 9}} = [] ∧
    evaluate (rate .yes) (ask 0) = [] ∧
    debtor (rate .conflict) = some (rate .yes).new ∧
    evaluate (rate .conflict) (ask 1) = [] ∧
    evaluate {rate .yes with edit := {(rate .yes).edit with citedDay := some 1}} (ask 1) = [] ∧
    readout (rate .unknown) (ask 22001) =
      [(.retained,25600,22000,22000,22000),(.consent,25600,25600,25600,22001)] := by
  repeat' first | apply And.intro | rfl

def later (d : Nat) :=
  {rate .yes with edit := letter ⟨80,30,11⟩ .yes 0 false false d 2}

theorem sequence :
    grounds (later 1) = [.consent] ∧ grounds (later 11) = [.consent] ∧
    grounds (later 12) = [.retained] ∧
    readout (rate .no) {ask 22000 with source := .pact, reply := .pending} =
      [(.retained,25600,22000,0,0)] ∧
    readout (rate .no) {ask 22000 with source := .pact, reply := .refused, direct := 3601} =
      [(.retained,25600,22000,21999,21999)] ∧
    readout (rate .no) {ask 22000 with source := .statute, reply := .reasonableTimeExpired} =
      [(.retained,25600,22000,22000,22000)] := by
  repeat' first | apply And.intro | rfl



theorem noPooling :
    22001 ≤ Personal.Volume.value (prior (rate .no)) (covers (rate .no)) ∧
    22001 ≤ room (rate .no) .retained .principal ∧
    ¬ ∃ a ∈ evaluate (rate .no) (ask 22001), a.grant = 22001 := by
  refine ⟨by decide,by decide,?_⟩
  have h : evaluate (rate .no) (ask 22001) =
      [⟨.retained,(rate .no).new,(rate .no).old,⟨25600,22000⟩,22000,22000⟩] := rfl
  rw [h]; simp



def sheet : Components.Parts := ⟨1500,25600,80000,6000⟩
theorem requestAndPayment :
    evaluate (rate .no) (ask 22000) =
      [⟨.retained,(rate .no).new,(rate .no).old,⟨25600,22000⟩,22000,22000⟩] ∧
    Personal.Routes.post ⟨25600,22000⟩ (.claimP 22000) = some ⟨25600,22000⟩ ∧
    Amount.applyPayment {} sheet 22000 = ⟨1500,20500,0,0⟩ ∧
    Amount.remains {} sheet 22000 = ⟨0,5100,80000,6000⟩ ∧
    readout (rate .no) {ask 22000 with byDebtor := (Amount.applyPayment {} sheet 22000).charge} =
      [(.retained,5100,22000,5100,5100)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩




def riskFile (harm : Bool) : File :=
  {mixed 2 with edit := letter ⟨80,25,12⟩ .no 2 true harm}

theorem riskComparison :
    (joint longLoan [(riskFile false).edit]).2 =
      [⟨(riskFile false).new,old,20000⟩] ∧
    grounds (riskFile false) = [.neutral] ∧
    (joint longLoan [(riskFile true).edit]).2 =
      [⟨(riskFile true).new,old,20000⟩] ∧
    grounds (riskFile true) = [.retained] := by
  exact ⟨rfl,rfl,rfl,rfl⟩



def oneDay : File :=
  {terms := {agreement ⟨80,25,11⟩ 11 with firstDay := 10},
   edit := letter ⟨80,30,11⟩ .yes 10 false false, act := agreed}

theorem lastDay :
    readout oneDay (ask 2400) = [(.consent,2400,2400,2400,2400)] ∧
    readout oneDay {ask 2400 with capital := ⟨10,80⟩} = [(.consent,0,0,0,0)] ∧
    readout oneDay {ask 2400 with capital := ⟨10,79⟩} = [(.consent,30,30,30,30)] ∧
    readout (onDay oneDay 10) {ask 1 with timing := .daily} = [(.consent,0,0,0,0)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Dogma.FormerAccrual.Tests
