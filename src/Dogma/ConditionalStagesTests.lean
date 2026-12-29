import Dogma.ConditionalStagesControl
import Dogma.LoanConditionTests


set_option autoImplicit false
namespace Dogma.Conditions.Stages
namespace Bank




def project (l : Loan.File) (g : Stage) (day k : Nat) : File :=
  let a : Clause := ⟨⟨l.term.principal,g,.use,.callOnLoss k⟩,⟨l.term.signedDay,0⟩,⟨day,0⟩⟩
  let signedText := l.signatures.filter (fun p => p.2 == l.term && l.term.onLoss)
  ⟨a,signedText.map (fun p => (p.1,a)),l.citizen,l.mortgage,[],[]⟩

theorem signature (l g day k p) :
    (p,(project l g day k).text) ∈ (project l g day k).signatures ↔
    (p,l.term) ∈ l.signatures ∧ l.term.onLoss = true := by
  simp only [project, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨⟨x,y⟩,⟨m,h,z⟩,e⟩
    change y = l.term at h
    change x = p at e
    subst y; subst x
    exact ⟨m,z⟩
  · rintro ⟨m,z⟩
    exact ⟨(p,l.term),⟨m,rfl,z⟩,rfl⟩

theorem sameText (l g day k) :
    Agreed (project l g day k) ↔
      Loan.Agreed l ∧ l.term.signedDay ≤ day ∧ l.term.onLoss = true := by
  simp only [Agreed, signature]
  simp [project, Fits, Loan.Agreed, monetary_iff, Moment.through_iff,
    and_assoc, and_left_comm, and_comm]
  omega

theorem sameVeto (v l g day k price) :
    agree v (project l g day k) = .barred ↔
      Loan.acceleration l day price = some .excluded := by
  rw [veto, sameText, Loan.veto]
  simp [Blocks, Mortgage, project, and_assoc]

def valuation (l : Loan.File) (day k price : Nat) : History :=
  let entry : Item Fact := ⟨1,l.term.principal.deal,⟨day,0⟩,.fall k⟩
  ⟨if triggered (Loan.trigger l price) then [entry] else [],[],fun _ _ _ => .yes⟩

open Loan.Trials in
theorem falling :
    let f := project signedLoan .regular 5 88
    let now := Moment.mk 5 0
    let look := fun price => evaluate .quotation f (valuation signedLoan 5 88 price) now
    bars f f.text.signed = [.art340p2] ∧
    look 100 = ⟨.barred,.yes,some .no⟩ ∧ look 80 = ⟨.barred,.yes,some .yes⟩ ∧
    (look 80).invoke .both = none ∧
    agree .quotation {f with complete := [(f.text,f.text.signed),(f.text,now)]} = .barred ∧
    agree .quotation {f with citizen := false} = .incomplete := by
  repeat' first | apply And.intro | rfl

end Bank

namespace Tests
open Trials Control

def pay := sample .regular .duty .send true
def yesBill := history .send 4 true
def restrictionAt (f : File) (t : Moment) : Rule := ⟨55,f.text.toSubject,t,t⟩
def later := {pay with rules := [restrictionAt pay cut]}
def earlier := {pay with rules := [restrictionAt pay start]}
def unsealed := {pay with complete := [(pay.text,start)]}
def query (f : File) := evaluate .quotation f yesBill cut

theorem changeOfRule :
    query pay = ⟨.admitted .quotation,.no,some .yes⟩ ∧
    query later = ⟨.admitted .quotation,.yes,some .yes⟩ ∧
    bars later cut = [.additional 55] ∧
    (query later).invoke .both = none ∧
    (query later).invoke .signingOnly = some .quotation ∧
    query earlier = ⟨.barred,.no,some .yes⟩ ∧
    (query earlier).invoke .signingOnly = none ∧
    (query earlier).invoke .both = none ∧
    query unsealed = ⟨.admitted .quotation,.unknown,some .yes⟩ ∧
    (query unsealed).invoke .both = none ∧
    query {pay with complete := [(pay.text,cut)]} = ⟨.incomplete,.no,some .yes⟩ ∧
    query {later with complete := unsealed.complete} = query later := by
  repeat' first | apply And.intro | rfl

theorem scope :
    let r := restrictionAt pay cut
    let check := fun x => (query {pay with rules := [{r with scope := x}]}).invoke .both
    let a := pay.text.toSubject
    check a = none ∧ check {a with stage := .protective} = some .quotation ∧
    check {a with debt := {b with key := 8}} = some .quotation ∧
    check {a with cause := .invoice false} = some .quotation ∧
    check {a with change := .endRight} = some .quotation ∧
    (query {pay with signatures := [(10,pay.text)]}).agreement = .unconfirmed ∧
    (query {pay with signatures := [(10,pay.text),(20,{pay.text with change := .use})]}).agreement
      = .unconfirmed ∧
    (query (sealedFile {pay.text with debt := {b with basis := .injury}})).agreement
      = .unconfirmed ∧
    (query (sealedFile {pay.text with cause := .ballot 30 3 true})).agreement = .unconfirmed := by
  repeat' first | apply And.intro | rfl

theorem protective :
    let f := sample .protective .use .send true
    let look := fun xs =>
      (evaluate .quotation f {yesBill with breaches := xs} cut).invoke .both
    look [breach] = some .quotation ∧ look [] = none ∧
    look [{breach with debt := {b with deal := 18}}] = none ∧
    look [{breach with kind := .none}] = none ∧
    look [{breach with event := ⟨4,1⟩}] = none ∧
    look [{breach with event := cut}] = some .quotation ∧
    (evaluate .quotation pay {yesBill with breaches := []} cut).invoke .both
      = some .quotation := by
  repeat' first | apply And.intro | rfl

def probe (sign : Bool) (xs : List (Item Incident)) (full : Evidence) (t : Moment) :=
  (evaluate .quotation (sample .regular .duty .send sign)
    ⟨xs.map record,[],fun _ _ _ => full⟩ t).occurrence

theorem instant :
    let x := act .send
    let after := {x with time := ⟨4,1⟩}
    probe true [issued] .yes issued.time = some .yes ∧
    probe true [issued] .yes cut = some .no ∧
    probe true [x] .unknown cut = some .yes ∧
    probe true [{x with deal := 18}] .yes cut = some .no ∧
    probe true [{x with what := .invoice 10 20 7}] .yes cut = some .no ∧
    probe true [{x with what := .invoice 20 10 8}] .yes cut = some .no ∧
    probe true [x,x] .yes cut = none ∧
    probe true [x,after] .yes cut = some .yes ∧
    probe true [after] .yes after.time = none ∧
    probe false [] .yes ⟨3,9⟩ = none ∧
    probe false [] .unknown cut = some .unknown ∧
    probe false [] .conflict cut = some .conflict ∧
    probe false [issued] .yes cut = some .no ∧
    probe false [x] .yes cut = some .no ∧
    probe false [after] .yes cut = some .yes ∧
    probe false [{x with time := start}] .yes cut = some .no ∧
    probe false [{x with time := ⟨0,9⟩}] .yes cut = some .yes := by
  repeat' first | apply And.intro | rfl

theorem readings :
    let vote := history .vote 4 true
    let ask := fun v c => evaluate v (sample .regular c .vote true) vote cut
    ask .quotation .create = ⟨.silent,.no,some .yes⟩ ∧
    (ask .quotation .create).invoke .both = none ∧
    (ask .commentary .create).invoke .both = some .commentary ∧
    (ask .quotation .use).invoke .both = some .quotation ∧
    (ask .commentary .use).invoke .both = some .quotation ∧
    (ask .quotation .endRight).invoke .both = some .quotation ∧
    (ask .quotation .endDeal).invoke .both = none ∧
    (ask .commentary .endDeal).invoke .both = some .commentary := by
  repeat' first | apply And.intro | rfl

theorem otherEvent :
    let a := {pay.text with cause := .other 63, change := .alter}
    let onFact := fun k =>
      (evaluate .quotation (sealedFile a)
        ⟨[⟨8,b.deal,cut,k⟩],[],fun _ _ _ => .yes⟩ cut).invoke .both
    onFact (.recorded (.external 63)) = some .quotation ∧
    onFact (.recorded (.external 64)) = none ∧ onFact (.fall 63) = none ∧
    onFact (.act 20 63) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem actions :
    let ask := fun (sign : Bool) (p k : Nat) =>
      let a := {pay.text with cause := .action 10 9 sign}
      (evaluate .quotation (sealedFile a)
        ⟨[⟨8,b.deal,cut,.act p k⟩],[],fun _ _ _ => .yes⟩ cut).invoke .both
    ask true 10 9 = some .quotation ∧ ask true 20 9 = none ∧
    ask true 10 8 = none ∧ ask false 10 9 = none ∧ ask false 20 9 = some .quotation := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Conditions.Stages
