import Dogma.MixedPaymentLedger

set_option autoImplicit false
namespace Dogma.Amount.MixedPayment.Trial
open Components

def mixed : Scheme := ⟨.first,.second,.second,.last⟩
def doc : Item Clause :=
  ⟨9,17,⟨1,1⟩,⟨⟨loan 1000,2,1,[(.costs,.fee),(.costs,.body)]⟩,true,mixed⟩⟩
def pay := event 2 2 600
def later := event 3 3 200
def case81 : Input := ⟨loan 1000,awarded,.recorded doc .yes,⟨1,3⟩,[pay]⟩
def source := Ground.agreement 9 mixed
def firstPaid : Parts := ⟨200,150,250,0⟩
def due : Parts := ⟨0,150,250,0⟩
def nextPaid : Parts := ⟨0,75,125,0⟩
def firstBook : Journal := .post 2 firstPaid (.closed due)
def ordinaryBook : Journal := .post 2 ⟨200,300,100,0⟩ (.closed ⟨0,0,400,0⟩)

theorem amounts :
    pool mixed awarded.parts = ⟨200,800,0,0⟩ ∧
    budgets mixed awarded.parts 600 = ⟨200,400,0,0⟩ ∧
    fraction mixed awarded.parts 600 .charge = (120000,800) ∧
    fraction mixed awarded.parts 600 .capital = (200000,800) ∧
    allocate mixed awarded.parts 600 = some firstPaid ∧
    rest awarded.parts firstPaid = due ∧ due.total = 400 := by
  repeat' first | apply And.intro | rfl

theorem competition :
    evaluate case81 = some (source,firstBook) ∧
    evaluate {case81 with terms := .silent} = some (.ordinary,ordinaryBook) ∧
    evaluate {case81 with terms := .recorded doc .no} = some (.ordinary,ordinaryBook) ∧
    evaluate {case81 with terms := .unknown} = none ∧
    evaluate {case81 with terms := .recorded doc .unknown} = none ∧
    evaluate {case81 with terms := .recorded doc .conflict} = none := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Actual case81 ∧ Supported case81.bond case81.cut source case81.terms ∧
      Follows source.scheme case81.debt.parts case81.payments firstBook :=
  (evaluate_iff ..).mp competition.1

theorem only_agreement :
    selectRule case81.bond ⟨1,1⟩ case81.terms = some source ∧
    evaluate {case81 with payments := []} = none ∧
    evaluate {case81 with cut := ⟨1,1⟩} = none ∧
    evaluate {case81 with payments := [{pay with what := {pay.what with recipient := 8}}]} = none ∧
    evaluate {case81 with payments := [event 2 2 0]} = none ∧
    evaluate {case81 with payments := [event 2 2 1000]} = none ∧
    evaluate {case81 with payments := [event 2 2 200]} =
      some (source,.post 2 ⟨200,0,0,0⟩ (.closed ⟨0,300,500,0⟩)) := by
  repeat' first | apply And.intro | rfl

def submitted (d : Item Clause) := evaluate {case81 with terms := .recorded d .yes}

theorem challenges :
    submitted {doc with what := {doc.what with term := {doc.what.term with acceptedBy := 2}}} = none ∧
    submitted {doc with what := {doc.what with term :=
      {doc.what.term with loan := {loan 1000 with source := 3}}}} = none ∧
    submitted {doc with what := {doc.what with partialPayments := false}} = none ∧
    submitted {doc with what := {doc.what with term :=
      {doc.what.term with precedes := [(.fee,.body)]}}} = none ∧
    submitted {doc with time := pay.time} = none ∧
    submitted {doc with uid := pay.uid} = none ∧
    evaluate {case81 with payments := [pay,event 2 3 200]} = none ∧
    evaluate {case81 with payments := [later,pay]} = none ∧
    evaluate {case81 with payments := [pay,event 3 3 400]} = none := by
  repeat' first | apply And.intro | rfl

theorem two :
    evaluate {case81 with payments := [pay,later]} =
      some (source,.post 2 firstPaid (.post 3 nextPaid (.closed ⟨0,75,125,0⟩))) ∧
    evaluate {case81 with payments := [event 2 2 800]} =
      some (source,.post 2 ⟨200,225,375,0⟩ (.closed ⟨0,75,125,0⟩)) ∧
    evaluate {case81 with terms := .silent, payments := [pay,later]} =
      some (.ordinary,.post 2 ⟨200,300,100,0⟩ (.post 3 ⟨0,0,200,0⟩ (.closed ⟨0,0,200,0⟩))) := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    allocate mixed awarded.parts 199 = some ⟨199,0,0,0⟩ ∧
    allocate mixed awarded.parts 200 = some ⟨200,0,0,0⟩ ∧
    fraction mixed awarded.parts 201 .charge = (300,800) ∧
    fraction mixed awarded.parts 201 .capital = (500,800) ∧
    fraction mixed awarded.parts 201 .late = (0,1) ∧
    residualFraction mixed awarded.parts 201 .charge = (239700,800) ∧
    residualFraction mixed awarded.parts 201 .capital = (399500,800) ∧
    allocate mixed awarded.parts 201 = none ∧
    allocate mixed awarded.parts 208 = some ⟨200,3,5,0⟩ ∧
    allocate mixed awarded.parts 1001 = some awarded.parts := by
  repeat' first | apply And.intro | rfl

theorem not_whole : ¬ ∃ x, Shares mixed awarded.parts 201 x :=
  (no_integer_iff ..).mp rfl

theorem no_netting :
    evaluate {case81 with payments := [event 2 2 201,event 3 3 399]} =
      some (source,.fractional 2 awarded.parts 201) ∧
    evaluate {case81 with payments := [pay,event 3 3 1]} =
      some (source,.post 2 firstPaid (.fractional 3 due 1)) ∧
    evaluate case81 = some (source,firstBook) := by
  repeat' first | apply And.intro | rfl

theorem regroup :
    allocate ⟨.third,.third,.third,.third⟩ ⟨2,4,6,8⟩ 10 = some ⟨1,2,3,4⟩ ∧
    allocate ⟨.third,.first,.third,.first⟩ ⟨2,4,6,8⟩ 16 = some ⟨1,4,3,8⟩ ∧
    allocate ⟨.third,.first,.third,.first⟩ ⟨2,4,6,8⟩ 14 = none ∧
    allocate mixed ⟨0,0,0,0⟩ 1 = some ⟨0,0,0,0⟩ := by
  repeat' first | apply And.intro | rfl



theorem false_split :
    let x : Parts := ⟨200,200,200,0⟩
    Within x awarded.parts ∧ x.total = 600 ∧
    Ranked (pool mixed awarded.parts) 600 (pool mixed x) ∧
    ¬ Shares mixed awarded.parts 600 x := by
  refine ⟨?_,rfl,(ranked_iff ..).mp rfl,?_⟩
  · unfold Within
    decide
  · rw [← allocate_iff,amounts.2.2.2.2.1]
    decide


theorem eighths (p : Nat) :
    (∃ x, Shares mixed awarded.parts p x) ↔ 8 ∣ min (p-200) 800 := by
  have ok : (∃ x, Shares mixed awarded.parts p x) ↔ integral mixed awarded.parts p = true := by
    simp only [← allocate_iff,allocate]
    split <;> simp_all
  have grant : budgets mixed awarded.parts p = ⟨min p 200,min (p-200) 800,0,0⟩ := by
    change distribute ⟨200,800,0,0⟩ p = _
    simp [distribute]
    omega
  rw [ok]
  simp only [integral,numerator,grant,Bool.and_eq_true,decide_eq_true_eq]
  generalize min (p-200) 800 = n
  change (((200 ∣ 200 * min p 200 ∧ 800 ∣ 300*n) ∧ 800 ∣ 500*n) ∧ 0 ∣ 0*0) ↔ 8 ∣ n
  rw [and_iff_left (show 0 ∣ 0 * 0 by decide)]
  omega

end Dogma.Amount.MixedPayment.Trial
