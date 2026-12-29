import Dogma.InterestShare
set_option autoImplicit false
namespace Dogma.Cession.InterestShare.Law
open Mail Defence




structure Docket where
  original : Right
  box : Box
  earlier : List (Item Action)
  move : Move
  security : Bond
  person : Person
  receipt : Receipt
  allowed : Evidence
  later : List (Item (Side × Delivery)) := []

def cause (d : Docket) : Basis := .expense (.surety d.security d.person) d.receipt
def transfer (d : Docket) : Event := ⟨d.move,cause d,some d.move.date⟩

def line (d : Docket) : Item Action :=
  ⟨d.move.id,d.move.deal,d.move.date,.pass d.move (cause d) (d.allowed==.yes)⟩

def journal (d : Docket) := d.earlier ++ line d :: d.later.map asPay

def traces (d : Docket) :=
  Trace.ordered (journal d) && d.earlier.all paymentOnly &&
  (journal d).all (fun x => x.uid != d.receipt.delivery.uid) &&
  d.security==d.original.b && d.receipt.attributed==d.receipt.delivery.what.units

def Bound (d : Docket) :=
  Trace.Admissible (journal d) ∧ (∀ x ∈ d.earlier, paymentOnly x=true) ∧
    (∀ x ∈ journal d, x.uid ≠ d.receipt.delivery.uid) ∧
    d.security=d.original.b ∧ d.receipt.attributed=d.receipt.delivery.what.units

theorem traces_iff (d) : traces d=true ↔ Bound d := by
  simp [traces,Bound,Trace.ordered_iff,List.all_eq_true,and_assoc]

def title (d : Docket) : Option Share := do
  if !(traces d) then none else
  let a ← review d.original d.box d.move.date d.earlier
  if d.receipt.attributed ≤ a.current.b.units then
    change a.current (transfer d) d.move.date (d.allowed==.yes)
  else none

def Grounds (d : Docket) (r : Right) (s : Share) :=
  d.allowed=.yes ∧ Matches r d.move ∧ r.char=.ordinary ∧
  Support d.move (.surety d.security d.person) ∧ Paid r d.move d.receipt ∧
  Suitable r.b d.receipt (.surety d.security d.person) ∧
  d.receipt.attributed ≤ r.b.units ∧ Split r d.move d.receipt.attributed s

theorem lawful_iff (d r s) :
    (d.receipt.attributed ≤ r.b.units ∧
    change r (transfer d) d.move.date (d.allowed==.yes)=some s) ↔ Grounds d r s := by
  have t : d.move.date.through d.move.date=true := by simp [Moment.through]
  rw [change_iff]
  constructor
  · rintro ⟨le,_,_,m,_,ordinary,⟨su,p,k⟩,_,a,b⟩
    change Split r d.move (min r.b.units d.receipt.attributed) s at b
    rw [Nat.min_eq_right le] at b
    exact ⟨by simpa using a,m,ordinary,su,p,k,le,b⟩
  rintro ⟨a,m_o,ordinary,su,p,k,le,b⟩
  have pos : 0<d.receipt.attributed := p.2.2.2.2.2.2.2.1
  refine ⟨le,⟨_,rfl,t,t⟩,t,m_o,Nat.lt_of_lt_of_le pos le,ordinary,⟨su,p,k⟩,?_,?_,?_⟩
  · change 0 < min r.b.units d.receipt.attributed
    rw [Nat.min_eq_right le]
    exact pos
  · simp [a]
  · change Split r d.move (min r.b.units d.receipt.attributed) s
    rw [Nat.min_eq_right le]
    exact b

def Recorded (d : Docket) (s : Share) :=
  Bound d ∧ ∃ a, review d.original d.box d.move.date d.earlier=some a ∧
    Grounds d a.current s

theorem title_iff (d s) : title d=some s ↔ Recorded d s := by
  simp only [title,Bool.not_eq_true',Bool.eq_false_iff,ite_not,guard_some,
    traces_iff,Option.bind_eq_bind,Option.bind_eq_some,Recorded,←lawful_iff]
  apply and_congr_right; intro _
  apply exists_congr; intro a
  apply and_congr_right; intro _
  split <;> rename_i h <;> simp [h]

theorem exactParts {d s} (h : title d=some s) :
    s.acquired.b.units=d.receipt.delivery.what.units ∧ s.acquired.b.creditor=d.person ∧
    s.prior.b.creditor=d.move.old ∧ s.source=d.move.id ∧ s.atDate=d.move.date ∧
    ∃ a, review d.original d.box d.move.date d.earlier=some a ∧
      s.acquired.b.units+s.prior.b.units=a.current.b.units := by
  obtain ⟨⟨_,_,_,_,eq⟩,a,v,_,m,_,u,_,_,le,j,b,k⟩ := (title_iff ..).mp h
  obtain ⟨_,w,_⟩ := u
  rw [j,b]
  refine ⟨eq,w.symm,m.2.2.2.1,k.1,k.2,a,v,?_⟩
  simp only
  omega

end Dogma.Cession.InterestShare.Law
