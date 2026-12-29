import Dogma.Substitute

set_option autoImplicit false
namespace Dogma.Substitute.Trials

def a := (EndScope.contract 17 90 true).bond
def b := (EndScope.contract 18 60 true).bond
def t : Terms := ⟨600,17,10,20,⟨12,2⟩,true,.substitute,.thing 7,1,false⟩
def thing : Episode := ⟨t,600,⟨9,17,⟨12,3⟩,⟨17,10,20,.thing 7,1⟩⟩,true,none⟩
def sameDay : Moment := ⟨12,4⟩
def cash := {thing with terms:={t with asset:=.money 1,count:=30},sending:={thing.sending with what:={thing.sending.what with object:=.money 1,units:=30}}}
def amount (x : Episode) := balanceAt a x sameDay

theorem compare :
    amount thing = 0 ∧ a.direct thing.sending = false ∧
    amount {thing with reached:=false} = 90 ∧
    amount {thing with reached:=false,terms:={t with intent:=.immediate}} = 0 ∧
    amount {thing with terms:={t with both:=false}} = 90 ∧
    amount {thing with terms:={t with k:=21}} = 90 ∧
    amount {thing with forAgreement:=601} = 90 ∧
    amount {thing with sending:={thing.sending with time:=⟨12,1⟩}} = 90 ∧
    amount {thing with sending:={thing.sending with time:=⟨12,5⟩}} = 90 ∧
    amount {thing with sending:={thing.sending with what:=⟨17,10,20,.thing 8,1⟩}} = 90 ∧
    amount {thing with sending:={thing.sending with what:=⟨17,10,21,.thing 7,1⟩}} = 90 ∧
    amount {thing with terms:={t with title:=true}} = 90 ∧
    amount cash = 0 ∧ amount {cash with terms:={cash.terms with intent:=.ordinary}} = 60 ∧
    amount {cash with sending:={cash.sending with what:=⟨17,10,20,.money 1,29⟩}} = 90 ∧
    ledger [a,b] thing sameDay = [b] ∧ ledger [a,b] {thing with reached:=false} sameDay = [a,b] := by
  repeat' first | apply And.intro | rfl

end Dogma.Substitute.Trials

namespace Dogma.Substitute.Archive

def price := (EndScope.Archive.price 1).bond
def paid : Item Delivery := ⟨1,17,⟨10,0⟩,⟨17,10,20,.money 1,30000⟩⟩
def loan := {price with units:=(balance price ⟨10,0⟩ [paid]).openAmount}
def history (d r flag : Nat) :=
  {Trials.thing with terms:={Trials.t with title:=flag == 1},sending:={Trials.thing.sending with time:=⟨d,3⟩},entry:=some ⟨600,.thing 7,20,⟨r,4⟩⟩}

def book (day d r flag : Nat) := balanceAt loan (history d r flag) ⟨day,9⟩


def waiting (day d r flag : Nat) :=
  if (history d r flag).terms.atTime.through ⟨day,9⟩ && decide (day ≤ 16) then 0
  else book day d r flag

theorem book_iff (day d r flag : Nat) (hd : 12 ≤ d) (hr : 12 ≤ r) :
    book day d r flag = 0 ↔ d ≤ day ∧ (flag = 1 → r ≤ day) := by
  unfold book
  rw [balance_iff loan (history d r flag) ⟨day,9⟩ rfl (by decide)]
  have hl : loan = ⟨17,17,1,.agreement,10,20,.doAct,.money 1,90000⟩ := rfl
  simp [hl,Mutual,Given,Vested,history,Trials.thing,Trials.t,Moment.through_iff]
  omega

theorem before (day d r flag : Nat) (hd : day < d) :
    book day d r flag = 90000 := by
  have e : (Moment.mk d 3).through ⟨day,9⟩ = false := by
    apply Bool.eq_false_iff.mpr; intro w; simp [Moment.through_iff] at w; omega
  simp [book,balanceAt,ends,given,Moment.inside,history,Trials.thing,Trials.t,e]
  rfl

theorem distinguish :
    loan.units = 90000 ∧
    book 15 14 16 1 = 90000 ∧ book 15 14 16 0 = 0 ∧
    book 15 16 14 0 = 90000 ∧ book 15 16 14 1 = 90000 ∧
    waiting 15 14 16 1 = 0 ∧ waiting 15 16 14 0 = 0 ∧
    book 16 14 16 1 = 0 ∧ waiting 11 14 16 1 = 90000 := by
  repeat' first | apply And.intro | rfl

def grid : List (Nat × Nat × Nat × Nat) :=
  [11,15,16].bind fun day => [14,16].bind fun d => [14,16].bind fun r =>
  [0,1].map fun flag => (day,d,r,flag)

def divergence := grid.filter (fun (day,d,r,k) => book day d r k != waiting day d r k)

theorem contrast :
    grid.length = 24 ∧ divergence =
      [(15,14,16,1),(15,16,14,0),(15,16,14,1),(15,16,16,0),(15,16,16,1)] := by
  constructor <;> rfl

end Dogma.Substitute.Archive
