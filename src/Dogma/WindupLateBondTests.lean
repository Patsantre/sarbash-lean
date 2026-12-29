import Dogma.WindupLateBondLaw
set_option autoImplicit false
namespace Dogma.Windup.Duty.LateBond.Trials





def opening : Entry := ⟨51,1,⟨3,0⟩,.starting,.yes,⟨3,0⟩,.unknown⟩
def debt : Bond := ⟨7,17,21,.agreement,1,4,.doAct,.money 1,10⟩
def title (b : Bond) : Item Bond := ⟨b.source,b.deal,⟨1,0⟩,b⟩
def issue : Moment := ⟨3,1⟩
def receipt : Moment := ⟨4,0⟩
def later : Moment := ⟨4,1⟩
def pay (n : Nat) : Item Delivery := ⟨57,17,receipt,⟨7,1,4,.money 1,n⟩⟩
def inventory (bs : List Bond) (p : Item Delivery) : Sheet :=
  ⟨opening,none,1,10,bs,[p],.yes⟩
def grant (b : Bond) : Grant :=
  let p : Personal.End.Bond := ⟨b.key,100,4,2,issue,⟨16,0⟩,⟨2,0⟩,10⟩
  ⟨⟨⟨b,p,issue,.yes⟩,[],.yes⟩,.yes⟩
def g := grant debt
def packet (n : Nat) : Packet :=
  ⟨inventory [debt] (pay n),title debt,debt,pay n,none⟩
def ten := packet 10
def nine := packet 9
def unpaid : Row := ⟨0,10,some debt⟩
def one : Row := ⟨9,1,some {debt with units := 1}⟩
def paid : Row := ⟨10,0,none⟩
def waiting : Report :=
  ⟨unpaid,none,some issue,.yes,some issue,some ⟨unpaid,10,.inProcess⟩⟩
def full (t : Moment) : Report :=
  ⟨paid,some t,some issue,.yes,some issue,some ⟨paid,0,.paid⟩⟩
def part : Report := ⟨one,some receipt,some issue,.yes,some issue,some ⟨one,1,.inProcess⟩⟩

theorem wind22 :
    check ten.sheet receipt receipt = true ∧
    Document.admissible g.archive debt receipt = true ∧
    Received debt receipt ten.sheet.acts 10 ∧
    backed ten.sheet receipt debt g.archive.file = false ∧
    Document.read ten.sheet receipt receipt debt g.archive = ⟨some paid,none⟩ ∧
    stake ten.sheet receipt debt g.archive.file = 0 ∧
    Document.read nine.sheet receipt receipt debt g.archive = ⟨some one,none⟩ ∧
    stake nine.sheet receipt debt g.archive.file = 1 ∧
    read ten receipt receipt g = some (full receipt) ∧ read nine receipt receipt g = some part := by
  refine ⟨rfl,rfl,(received_iff ..).mp rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem witnesses :
    Spec ten receipt receipt g (full receipt) ∧ Spec nine receipt receipt g part ∧
    (read ten receipt receipt g).bind Report.lapsedAt = some receipt ∧
    (read nine receipt receipt g).bind Report.lapsedAt = none :=
  ⟨(read_iff ..).mp rfl,(read_iff ..).mp rfl,rfl,rfl⟩


theorem stages :
    read ten opening.when receipt g = some ⟨unpaid,none,none,.yes,none,none⟩ ∧
    read ten issue receipt g = some waiting ∧
    read ten ⟨3,2⟩ receipt g = some waiting ∧
    read ten receipt receipt g = some (full receipt) ∧
    read ten later later g = some (full receipt) ∧
    read nine later later g = some part := by
  repeat' first | apply And.intro | rfl

def recertify (d : Document.Deed) : Grant :=
  {g with archive := {g.archive with deed := d}}
def altered := {debt with source := 22}
def foreignPaper := recertify {g.archive.deed with original := altered}
def learned := recertify {g.archive.deed with known := later}
theorem permissionAndProof :
    read ten receipt receipt {g with permission := .no} =
      some ⟨paid,some receipt,some issue,.no,none,none⟩ ∧
    read nine receipt receipt {g with permission := .unknown} =
      some ⟨one,some receipt,some issue,.unknown,none,none⟩ ∧
    read ten receipt receipt foreignPaper = some ⟨paid,some receipt,none,.yes,none,none⟩ ∧
    read ten receipt receipt learned = some ⟨paid,some receipt,none,.yes,none,none⟩ ∧
    read ten receipt later learned = some (full receipt) := by
  repeat' first | apply And.intro | rfl

def order : Delay := ⟨80,debt,pay 10,later,.yes⟩
def postpone (h : Delay) := {ten with delay := some h}
theorem delay :
    Received debt receipt (postpone order).sheet.acts 10 ∧
    read (postpone order) receipt receipt g = some waiting ∧
    read (postpone order) later later g = some (full later) ∧
    (read (postpone order) later later g).bind Report.lapsedAt = some later ∧
    read (postpone {order with basis := altered}) receipt receipt g = some (full receipt) ∧
    read (postpone {order with transfer := pay 9}) receipt receipt g = some (full receipt) ∧
    read (postpone {order with proof := .no}) receipt receipt g = some (full receipt) ∧
    read (postpone {order with document := 57}) receipt receipt g = some (full receipt) := by
  refine ⟨(received_iff ..).mp rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


def other := {altered with key := 8}
def pair (b : Bond) : Packet :=
  {ten with sheet := inventory [debt,other] (pay 10), title := title b}
def reversePay : Item Delivery := {pay 10 with what := {(pay 10).what with forKey := 8}}
def reversePair (b : Bond) : Packet :=
  ⟨inventory [debt,other] reversePay,title b,other,reversePay,none⟩

theorem twoDebts :
    read (pair debt) receipt receipt g = some (full receipt) ∧
    (read (pair other) receipt receipt (grant other)).map Report.account =
      some ⟨0,10,some other⟩ ∧
    read (reversePair debt) receipt receipt g = some waiting ∧
    read (reversePair other) receipt receipt (grant other) = some (full receipt) := by
  repeat' first | apply And.intro | rfl




def switched : Packet :=
  {ten with sheet := inventory [altered] (pay 10), title := title altered}
theorem substitution :
    altered.direct (pay 10) = true ∧
    inspect switched.sheet receipt receipt altered = some paid ∧
    read switched receipt receipt (grant altered) = none ∧
    read {ten with title := {title debt with time := opening.when}} receipt receipt g = none ∧
    read {ten with title := {title debt with uid := 22}} receipt receipt g = none ∧
    read {ten with sheet := {ten.sheet with assets := 9}} receipt receipt g = none ∧
    read {ten with sheet := {ten.sheet with acts := []}} receipt receipt g = none := by
  repeat' first | apply And.intro | rfl

def coincident : Item Delivery := {pay 10 with time := issue}
def early : Packet := {ten with sheet := inventory [debt] coincident, pay := coincident}
def expired := recertify {g.archive.deed with promise := {g.bond with closes := ⟨3,2⟩}}
theorem boundaries :
    read early receipt receipt g = some ⟨paid,some issue,some issue,.yes,none,none⟩ ∧
    read {early with delay := some {order with transfer := coincident,resume := receipt}} receipt receipt g =
      some (full receipt) ∧
    read ten receipt receipt expired = some ⟨paid,some receipt,some issue,.yes,some issue,none⟩ ∧
    (read ten receipt receipt expired).bind Report.lapsedAt = none := by
  repeat' first | apply And.intro | rfl



theorem attacks :
    (∀ j : Grant, ∀ r, Spec ten receipt receipt j r → r.account.paid = 10) ∧
    (∀ r, Spec nine receipt receipt g r → r.lapsedAt = none) ∧
    (∀ j : Grant, ∀ r, Spec (pair other) receipt receipt j r → r.account.paid = 0) := by
  constructor
  · intro j r h
    have eq := (read_iff ..).mpr h
    have paidAll := (amount_iff ten receipt receipt j).mpr
      ⟨(valid_iff ..).mp rfl, rfl, rfl, by simp [Held,ten,packet]⟩
    rw [eq] at paidAll
    exact Option.some.inj paidAll
  constructor
  · intro r h
    have eq := (read_iff ..).mpr h
    rw [show read nine receipt receipt g = some part from rfl] at eq
    cases eq
    rfl
  intro j r h
  rcases h.2.1.1 with ⟨a,_⟩ | ⟨_,zero⟩
  · have key : 7 = 8 := congrArg Bond.key a.1
    contradiction
  exact zero

end Dogma.Windup.Duty.LateBond.Trials
