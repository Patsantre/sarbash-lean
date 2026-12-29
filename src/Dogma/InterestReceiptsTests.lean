import Dogma.InterestReceiptsProofs

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace Dogma.Cession.Exchange.Bank.Receipts.Tests
open Exchange.Trials (payIn defect)
open Bank.Tests (loan credit delivered)

def sale60 := Exchange.Trials.f (.sale 1 60 ⟨7,1⟩) 100
def paid60 := payIn 60
def cut : Moment := ⟨22,3⟩
def seen : Moment := ⟨23,2⟩
def fee (id pos units : Nat) : Item Delivery :=
  ⟨id,100,⟨22,pos⟩,⟨102,6,9,.money 1,units⟩⟩
def three := fee 83 1 3
def four := fee 84 2 4
def seven := fee 83 1 7
def two := [paid60,loan.issue,three,four]

def book (es : Entries) : Book :=
  ⟨sale60,defect,cut,seen,[paid60],⟨sale60.right,es,some cut⟩⟩
def offer : Finance :=
  ⟨loan,⟨⟨101,100,82,.agreement,6,9,.doAct,.money 1,60⟩,.other,.commercialCompany,
    .loan,.silent,.includeFee⟩,9,.yes,⟨21,2⟩,sale60.right,.yes,some cut,102,21,7,60⟩

def note (e : Item Delivery) (a i : Nat := 0) (cap := 7) : Need :=
  ⟨{credit with receipt:=e,ceiling:=cap},88,seen,.yes,a,i⟩
def notes := [note three,note four]
def run (b := book two) (f := offer) (ns := notes) (v := Return.Test.list) :=
  (assess b f ns v).map Report.title

theorem split :
    demand (book two) offer notes .list = some ⟨6,3,.invalid (.due 60 7)⟩ ∧
    run = some (.invalid (.due 60 7)) ∧
    (base (book two) .list).map Report.title = some (.invalid (.due 60 0)) ∧
    run (book two) offer notes .together = some (.invalid .outside) ∧
    run (book two) offer [note three 2 0,note four 0 1] = some (.invalid (.due 60 4)) := by
  repeat' first | apply And.intro | rfl

def divertedTo (p : Person) := {four with what:={four.what with recipient:=p}}
def second (e : Item Delivery) := book [paid60,loan.issue,three,e]
def paired (e : Item Delivery) := run (second e) offer [note three,note e]



theorem recipient_iff (p : Person) :
    paired (divertedTo p) = some (.invalid (.due 60 7)) ↔ p = 9 := by
  constructor
  · intro h
    by_cases ok : p = 9
    · exact ok
    have j : divertedTo p ∈ receipts (second (divertedTo p)) offer :=
      (receipt_iff ..).mpr ⟨by simp [second,book],rfl,rfl,rfl⟩
    unfold paired run at h
    rw [diverted j ok] at h
    contradiction
  · rintro rfl
    rfl

def old (n : Need) (es := two) :=
  costs sale60 defect n.account n cut seen [paid60] .list (book es).s
def unchecked (e : Item Delivery) :=
  (auditCosts sale60 defect .list cut seen [paid60]
    [line (book two) (note three),line (book two) (note e)]).map Report.title

theorem counterexample :
    old (note three) = some (.invalid (.due 60 3)) ∧
    old (note four) = some (.invalid (.due 60 4)) ∧
    old (note (divertedTo 8)) (second (divertedTo 8)).s.entries = none ∧
    line (book two) (note four) = line (book two) (note (divertedTo 8)) ∧
    unchecked (divertedTo 8) = some (.invalid (.due 60 7)) ∧
    paired (divertedTo 8) = none ∧ run (second (divertedTo 8)) = none ∧
    run (second (divertedTo 8)) offer [note three] = none ∧
    (base (second (divertedTo 8)) .list).map Report.title = some (.invalid (.due 60 0)) := by
  repeat' first | apply And.intro | rfl

def one := [paid60,loan.issue,seven]
theorem singleton :
    old (note seven) one = some (.invalid (.due 60 7)) ∧
    run (book one) offer [note seven] = old (note seven) one ∧
    old (note seven) [] = some (.invalid (.due 60 7)) ∧
    run (book []) offer [note seven] = none ∧
    run (book two) offer [note three] = none ∧
    run (book two) offer [note four] = none ∧
    run (book two) offer [note four,note three] = none ∧
    run (book two) offer [note three,note three] = none ∧
    run (book two) offer [] = none := by
  repeat' first | apply And.intro | rfl

theorem forced_iff (fact : Evidence) :
    run (book two) offer [note three,{note four with forced := fact}] =
      some (.invalid (.due 60 7)) ↔ fact = .yes := by
  cases fact <;> decide

theorem term_iff (c : Interest.Term) :
    run (book two) {offer with terms:={offer.terms with contract:=c}} =
      some (.invalid (.due 60 7)) ↔ c = .includeFee := by
  cases c <;> decide

theorem groundsAndParties :
    run (book two) {offer with terms:={offer.terms with law:=.excludeFee}} = none ∧
    run (book two) {offer with terms:={offer.terms with purpose:=.price}} = none ∧
    run (book two) {offer with terms:={offer.terms with contract:=.silent,law:=.includeFee}} =
      some (.invalid (.due 60 7)) ∧
    run (book two) {offer with certified:=.unknown} = none ∧
    run (book two) {offer with bank:=8} = none ∧
    run (book two) {offer with relied:=.no} = none ∧
    run (book two) {offer with loan:={loan with terms:=none}} = none ∧
    run (book two) {offer with terms:={offer.terms with bond:={offer.terms.bond with source:=85}}} = none ∧
    run (book two) {offer with terms:={offer.terms with bond:={offer.terms.bond with units:=59}}} = none ∧
    run (book two) {offer with interest:=101} = none ∧
    run (book two) offer [note three,{note four with defect:=89}] = none ∧
    run {book two with u:={defect with failure:=.no}} = none ∧
    run {book two with u:={defect with failure:=.unknown}} = none ∧
    run {book two with u:={defect with contract:=25}} = none ∧
    run {book two with u:={defect with about:={defect.about with old:=8}}} = none := by
  repeat' first | apply And.intro | rfl

def renamed := {four with uid:=85}
def later := {four with time:=⟨22,3⟩}
theorem changes :
    run (second renamed) = none ∧ paired renamed = some (.invalid (.due 60 7)) ∧
    run (second later) = none ∧ paired later = some (.invalid (.due 60 7)) ∧
    run (second (fee 84 2 2)) = none ∧ paired (fee 84 2 2) = some (.invalid (.due 60 5)) ∧
    paired {four with deal:=99} = none ∧
    paired {four with what:={four.what with forKey:=101}} = none ∧
    paired {four with what:={four.what with giver:=5}} = none ∧
    paired {four with what:={four.what with object:=.money 2}} = none ∧
    paired {four with uid:=83} = none ∧ paired {four with uid:=71} = none ∧
    paired {four with uid:=81} = none ∧ paired {four with uid:=82} = none ∧
    paired {four with uid:=sale60.m.id} = none ∧
    run (book [paid60,loan.issue,three,four,four]) = none ∧
    run (book [paid60,loan.issue,three,four,divertedTo 8]) = none ∧
    run (book [paid60,{loan.issue with time:=⟨21,2⟩},three,four]) = none ∧
    run (book [paid60,three,four]) = none ∧
    run (book [paid60,loan.issue,three]) = none := by
  repeat' first | apply And.intro | rfl

theorem dates :
    paired {four with time:=⟨22,4⟩} = none ∧
    paired {four with time:=⟨22,1⟩} = none ∧
    paired {four with time:=⟨21,0⟩} = none ∧
    run {book two with t:=⟨22,1⟩} = none ∧
    run {book two with t:=⟨22,1⟩} offer [note three] = some (.invalid (.due 60 3)) ∧
    run {book two with seen:=⟨23,1⟩} = none ∧
    run (book two) {offer with known:=⟨23,3⟩} = none ∧
    run (book two) {offer with closed:=some ⟨22,2⟩} = none ∧
    run (book two) {offer with closed:=none} = none ∧
    run {book two with s:={(book two).s with complete:=none}} = none ∧
    run (book [paid60,delivered,loan.issue,three,four]) = none ∧
    run (book two) offer [note three,{note four with available:=⟨23,1⟩}] = none ∧
    run (book two) offer [note three,{note four with account:={(note four).account with known:=⟨22,1⟩}}] =
      none ∧
    run (book (two ++ [{four with uid:=91,time:=⟨22,4⟩}])) = some (.invalid (.due 60 7)) ∧
    run (book (two ++ [{four with time:=⟨22,4⟩}])) = none := by
  repeat' first | apply And.intro | rfl



def ten := {offer with rate:=1,divisor:=6}
def below := [note three 0 0 10,note four 0 0 10]
def settled (b : Book) (f : Finance) := do
  let q ← Interest.Bonds.issue (period b f) noCurve
  return (q.capital.units,q.charge.units,Dogma.balance f.terms.bond b.t b.s.entries,
    Dogma.balance q.charge b.t b.s.entries)

theorem fromPayments :
    settled (book two) ten = some (60,10,⟨0,60,0⟩,⟨7,3,0⟩) ∧
    demand (book two) ten below .list = some ⟨6,3,.invalid (.due 60 7)⟩ ∧
    run (book two) ten notes = none ∧
    run (book two) {offer with divisor:=0} = none ∧
    run (book two) {offer with rate:=0} = none ∧
    run (book two) {offer with rate:=6} [note three 0 0 6,note four 0 0 6] = none ∧
    paired (fee 84 2 5) = none ∧
    run (book two) offer [note three 3 0,note four 4 0] = some (.invalid (.due 60 0)) ∧
    run (book two) offer [note three 4 0,note four] = none ∧
    run (book two) offer [note three 1 3,note four] = some (.invalid .assess) := by
  repeat' first | apply And.intro | rfl

def principal (t : Moment) (n := 60) : Item Delivery :=
  ⟨85,100,t,⟨101,6,9,.money 1,n⟩⟩
def returned (t : Moment) (n := 60) := book [paid60,loan.issue,principal t n,three,four]



theorem payoff :
    run (returned ⟨21,3⟩) = none ∧
    run (returned ⟨22,0⟩) = some (.invalid (.due 60 7)) ∧
    settled (returned ⟨22,0⟩) offer = some (60,7,⟨60,0,0⟩,⟨7,0,0⟩) ∧
    run (returned ⟨22,0⟩ 61) = none ∧
    run (returned ⟨22,0⟩ 59) = some (.invalid (.due 60 7)) ∧
    run (returned ⟨21,3⟩ 30) ten below = none ∧
    settled (returned ⟨21,3⟩ 30) ten = some (30,5,⟨30,30,0⟩,⟨5,0,2⟩) ∧
    run (returned ⟨21,3⟩ 30) ten [note three 0 0 5,note four 0 0 5] = none ∧
    run (book [paid60,loan.issue,principal ⟨21,3⟩ 30,three,fee 84 2 2]) ten
      [note three 0 0 5,note (fee 84 2 2) 0 0 5] = some (.invalid (.due 60 5)) ∧
    run (book [paid60,loan.issue,three,{four with what:={four.what with forKey:=101}}])
      offer [note three] = some (.invalid (.due 60 3)) := by
  repeat' first | apply And.intro | rfl

def price (n : Nat) := {book [payIn n,loan.issue,three,four] with ps:=[payIn n]}
def remainder := {payIn 1 with uid:=72,time:=⟨9,2⟩}
def bothPrices := book [payIn 59,remainder,loan.issue,three,four]
theorem priceAndCover :
    run (price 29) = some (.invalid (.due 29 7)) ∧
    run (price 1) offer [note three 0 1,note four 0 1] = some (.invalid .assess) ∧
    run (price 2) offer [note three 0 1,note four 0 1] = some (.invalid (.due 2 5)) ∧
    run {bothPrices with ps:=[payIn 59,remainder]} = some (.invalid (.due 60 7)) ∧
    run {bothPrices with ps:=[payIn 59]} = none ∧ base {bothPrices with ps:=[payIn 59]} .list = none ∧
    run (book [payIn 59,loan.issue,three,four]) = none ∧
    base (book [payIn 59,loan.issue,three,four]) .list = none ∧
    run (book [loan.issue,three,four]) = none ∧
    (base (book [paid60]) .list).map Report.title = some (.invalid (.due 60 0)) := by
  repeat' first | apply And.intro | rfl



theorem witness : Facts (book two) ten below :=
  (available_iff (book two) ten below .list).mp (by rfl)

theorem distinctResults :
    relief (book two) ten below .list = some ⟨6,3,60,some 7⟩ ∧
    relief (book two) offer [note three 3 0,note four 4 0] .list = some ⟨6,3,60,some 0⟩ ∧
    relief (book two) offer [note three,{note four with forced:=.unknown}] .list =
      some ⟨6,3,60,none⟩ ∧
    relief (second (divertedTo 8)) offer [note three,note (divertedTo 8)] .list =
      some ⟨6,3,60,none⟩ ∧
    relief (book two) {offer with certified:=.no} notes .list = some ⟨6,3,60,none⟩ ∧
    relief (returned ⟨21,3⟩) offer notes .list = some ⟨6,3,60,none⟩ ∧
    relief (price 1) offer [note three 0 1,note four 0 1] .list = some ⟨6,3,1,none⟩ ∧
    relief (book two) offer notes .together = none ∧
    relief {book two with u:={defect with failure:=.unknown}} offer notes .list = none := by
  repeat' first | apply And.intro | rfl



theorem no_decoder : ¬∃ g : List Expense → Option Title, ∀ p : Person,
    g [line (book two) (note three),line (book two) (note (divertedTo p))] =
      paired (divertedTo p) := by
  rintro ⟨g,h⟩
  have w : paired (divertedTo 9) = paired (divertedTo 8) :=
    (h 9).symm.trans (h 8)
  exact (by decide : (8 : Person) ≠ 9)
    ((recipient_iff 8).mp (w.symm.trans ((recipient_iff 9).mpr rfl)))



def expectedOn (m : Moment) :=
  let r := {sale60.right with terms:={sale60.right.terms with due:=m}}
  let b := {book two with x:={sale60 with right:=r},s:={(book two).s with right:=r}}
  run b {offer with expected:=r}

theorem beforeIssue :
    expectedOn ⟨21,0⟩ = some (.invalid (.due 60 7)) ∧
    expectedOn ⟨21,1⟩ = none ∧ expectedOn ⟨21,2⟩ = none ∧
    expectedOn sale60.m.date = some (.invalid (.due 60 7)) ∧
    expectedOn ⟨5,0⟩ = none := by
  repeat' first | apply And.intro | rfl



def substitute : Need :=
  let other := {loan with issue:={loan.issue with uid:=95}}
  {note four with account:={(note four).account with loan:=other}}

theorem issueIdentity :
    old substitute = some (.invalid (.due 60 4)) ∧
    line (book two) substitute = line (book two) (note four) ∧
    run (book two) offer [note three,substitute] = none ∧
    run (book [paid60,loan.issue,{loan.issue with uid:=95,time:=⟨21,2⟩},three,four]) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Exchange.Bank.Receipts.Tests
