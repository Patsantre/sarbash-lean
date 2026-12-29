import Dogma.AgainstLoan
set_option autoImplicit false
namespace Dogma.Plural.Against
open Passive ShareBack

theorem same_credit (v : View) (a : Case) (cut : Moment) (z : Book)
    (k : 0 < (post v a cut z).used) :
    (post v a cut z).book = credit z a.via (post v a cut z).used := by
  simp only [post] at *
  rw [if_neg (Nat.ne_of_gt k)]

def outcome (b : Debt) (p : Person) (z : Book) (t : Moment) (u : Terms) :=
  if single b z p then consequence b.file p t u else some Result.outsideSingle

theorem replaced (v : View) (a : Case) (cut : Moment) (z : Book)
    (k : 0 < (post v a cut z).used) (u : Terms) :
    outcome a.loan a.via (post v a cut z).book cut u =
      outcome a.loan a.via (credit z a.via (post v a cut z).used) cut u := by
  rw [same_credit v a cut z k]

theorem joint (v : View) (a : Case) (cut : Moment) (z : Book) (n : Nat)
    (h : 0 < (post v a cut z).used)
    (p : (post v a cut z).book.due = 0) (g : List Person) :
    demand a.loan (post v a cut z).book.due g n = false ∧
    entitled v a cut = true := by
  refine ⟨?_,((used_iff ..).mp ⟨rfl,h⟩).1⟩
  rw [←Bool.not_eq_true,Passive.demand_iff,p]
  intro x
  have w := x.2.2.2.2
  omega

namespace Trials
def cut : Moment := ⟨3,3⟩
def prior : Moment := ⟨3,1⟩
def price (n : Nat) : Offset.Claim :=
  {b:=⟨9,19,4,.agreement,20,10,.doAct,.money 1,n⟩,term:=.on ⟨3,0⟩}

def claim (b : Debt) (n : Nat) (stamp : Option Moment) (who := Speaker.borrower) : Case :=
  let notice : Item Offset.Statement :=
    match who with
    | .borrower => ⟨4,17,prior,⟨10,20,9,7,n,stamp⟩⟩
    | .lender => ⟨4,19,prior,⟨20,10,7,9,n,stamp⟩⟩
  ⟨b,10,.on ⟨2,0⟩,price n,notice,who,[]⟩

def work (n : Nat) (who := Speaker.borrower) := claim ShareBack.Trials.loan n (some cut) who
def result (c : Case) (es : List Step := []) (k := cut) (v := View.receipt) :=
  (ledger v c k es).map fun a => (a.book.due,a.counter,a.used,a.cash)
def distribution (c : Case) (es : List Step) :=
  (ledger .receipt c cut es).bind (fun a => outcome c.loan c.via a.book cut .ordinary)

theorem twoTitles :
    result {work 1200 with price:=main (work 1200)} [ShareBack.Pair.wire 1 10 20 400] = none ∧
    result {work 1200 with price:=main (work 1200)} [] = none ∧
    result (work 1200) [ShareBack.Pair.wire 1 10 20 400] = some (0,400,800,400) := by decide

theorem alternatives :
    result (work 1200) ShareBack.Trials.paid = some (0,1200,0,1200) ∧
    result (work 1200) = some (0,0,1200,0) ∧
    result (work 1200 .lender) = some (0,0,1200,0) ∧
    result (work 800) = some (400,0,800,0) ∧ result (work 1300) = some (0,100,1200,0) ∧
    result (work 800) [ShareBack.Pair.wire 1 10 20 400] = some (0,0,800,400) ∧
    distribution (work 1200) [] = some (.costs [(11,400),(12,400)]) ∧
    distribution (work 800) [] = some .outsideSingle ∧
    distribution (work 800) [ShareBack.Pair.wire 1 10 20 400] = some (.costs [(11,400),(12,400)]) ∧
    distribution (work 800) [ShareBack.Pair.wire 1 11 20 400] = some .outsideSingle := by
  repeat' first | apply And.intro | rfl

def priorFee (n : Nat) (q := 10) : Step :=
  ⟨3,19,⟨2,3⟩,⟨9,.paid 20 q (.money 1) n⟩⟩

theorem paidWork :
    result (work 1200) [priorFee 1200] = some (1200,0,0,0) ∧
    distribution (work 1200) [priorFee 1200] = some .outsideSingle ∧
    result (work 1200 .lender) [priorFee 400] = some (400,0,800,0) ∧
    result (work 1200) [priorFee 400] = some (400,0,800,0) ∧
    distribution (work 1200) [priorFee 400] = some .outsideSingle ∧
    result (work 1200) [priorFee 400 11] = some (0,0,1200,0) ∧
    result (work 1200) [{priorFee 400 with deal:=20}] = some (0,0,1200,0) ∧
    result (work 1200) [priorFee 400,priorFee 400] = none ∧
    result (work 1200) [{priorFee 400 with time:=⟨3,2⟩}] = none ∧
    result (work 1200) [ShareBack.Pair.wire 1 10 20 400,priorFee 400] =
      some (0,0,800,400) ∧
    distribution (work 1200) [ShareBack.Pair.wire 1 10 20 400,priorFee 400] =
      some (.costs [(11,400),(12,400)]) := by
  repeat' first | apply And.intro | rfl

def change (c : Case) (w : Offset.Statement) := {c with said:={c.said with what:=w}}
def stopped (c : Case) := result c = some (1200,800,0,0)

theorem checks :
    let c := work 800
    result c [] prior = some (1200,800,0,0) ∧
    result c [] prior .dispatch = some (400,0,800,0) ∧
    stopped (change c {c.said.what with received:=none}) ∧
    stopped (change c {c.said.what with fromParty:=11}) ∧
    stopped {c with via:=11} ∧
    stopped {c with bars:=[.agreement]} ∧
    stopped {c with price:={c.price with bars:=[.statute]}} ∧
    stopped {c with price:={c.price with term:=.on ⟨3,4⟩}} ∧
    stopped {c with price:={c.price with b:={c.price.b with object:=.money 2}}} ∧
    result (change c {c.said.what with amount:=300}) = some (900,500,300,0) ∧
    result c [ShareBack.Pair.wire 4 10 20 30] = none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Plural.Against
