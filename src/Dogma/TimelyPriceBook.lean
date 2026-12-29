import Dogma.TimelyPrice
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Bargains.PriceTime
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain






structure Data where
  unit : Object
  price : Nat
  signed : Stamp
  due : Stamp
  rows : List Receipt

def collected (d : Data) : Consideration Object :=
  ⟨some d.unit,some d.price,amount d.rows,threshold d.price 0 d.rows⟩

def fixed (u : Object) (n : Nat) : Bargain.Basis Object → Bool
  | .sale p (.fixed k) => (p==u && k==n)
  | _ => false

theorem fixed_iff (u n b) : fixed u n b=true ↔ b=.sale u (.fixed n) := by
  cases b with
  | sale x p => cases p <;> simp [fixed]
  | _ => simp [fixed]

def eligible (c : Agreement) (cut : Stamp) (p : Consideration Object) (d : Data) :=
  c.closing == .onFullPrice && c.statute.isNone && fixed d.unit d.price c.basis &&
  decide (0<d.price) && c.considerationDue == some d.due &&
  !d.due.before d.signed && valid c d.unit d.signed cut d.rows && decide (p=collected d)

def Confirmed (c : Agreement) (cut : Stamp) (p : Consideration Object) (d : Data) :=
  c.closing=.onFullPrice ∧ c.statute=none ∧ c.basis=.sale d.unit (.fixed d.price) ∧
  0<d.price ∧ c.considerationDue=some d.due ∧ d.due.before d.signed=false ∧
  Payments c d.unit d.signed cut d.rows ∧ p=collected d

theorem eligible_iff (c cut p d) : eligible c cut p d=true ↔ Confirmed c cut p d := by
  cases k : c.statute <;> simp [eligible,Confirmed,valid_iff,and_assoc,fixed_iff,k]

def extract (c : Agreement) (cut : Stamp) (p : Consideration Object) (a : Stamp) (es : List Receipt) :=
  match c.basis,c.considerationDue with
  | .sale u (.fixed n),some due =>
    let d : Data := ⟨u,n,a,due,es⟩
    if eligible c cut p d then some d else none
  | _,_ => none

theorem extract_iff (c cut p a es d) : extract c cut p a es=some d ↔
    Confirmed c cut p d ∧ d.signed=a ∧ d.rows=es := by
  constructor
  · unfold extract
    split
    · simp only
      split
      · rename_i h
        intro k; cases k
        exact ⟨(eligible_iff ..).mp h,rfl,rfl⟩
      · intro k; contradiction
    · intro k; contradiction
  · rintro ⟨j,rfl,rfl⟩
    obtain ⟨u,n,s,t,xs⟩ := d
    have k := (eligible_iff ..).mpr j
    unfold extract
    rw [j.2.2.1,j.2.2.2.2.1]
    exact if_pos k

def prepare (b : Sale) (cut seen : Stamp) :=
  match b.opening cut seen,listed b cut with
  | .ok (.binding a,some p),some es => extract b.contract cut p a es
  | _,_ => none

def Verified (b : Sale) (cut seen : Stamp) (d : Data) :=
  b.opening cut seen=.ok (.binding d.signed,some (collected d)) ∧
  listed b cut=some d.rows ∧ Confirmed b.contract cut (collected d) d

theorem prepare_iff (b cut seen d) :
    prepare b cut seen=some d ↔ Verified b cut seen d := by
  constructor
  · unfold prepare
    split
    · rename_i a p es h g
      intro j
      obtain ⟨u,rfl,rfl⟩ := (extract_iff ..).mp j
      have k := u.2.2.2.2.2.2.2
      exact ⟨by rwa [←k],g,k ▸ u⟩
    · intro j; contradiction
  · rintro ⟨h,g,q⟩
    rw [prepare,h,g]
    exact (extract_iff ..).mpr ⟨q,rfl,rfl⟩

def clock (v : Clause) (d : Data) (cut : Stamp) :=
  test v d.due cut (threshold d.price 0 d.rows)

def input (b : Sale) : Result → Sale
  | .missed => {b with contract:={b.contract with closing:=.underContract .awaitingCondition}}
  | _ => b

theorem hold (b : Sale) (k a t s p) (ok : b.contract.statute=none) :
    (input b .missed).contract.release b.facts k a t s p=
       .ok ⟨.contract,.awaitingCondition⟩ := by
  simp [input,Contract.release,ok]
  rfl

theorem time_iff (v b cut seen d z) (h : prepare b cut seen=some d) :
    clock v d cut=z ↔ Effect v d.due cut d.price d.rows z :=
  result_iff _ _ _ _ _ _ ((prepare_iff ..).mp h).2.2.2.2.2.1

theorem consent (b cut seen d v z) (h : prepare b cut seen=some d)
    (j : clock v d cut = .ready z) (k : Key) :
    (input b (.ready z)).contract.release b.facts k d.signed cut seen (collected d)=
      .ok ⟨.paidPrice,.notBefore z⟩ ∧
      Crossing d.price 0 d.rows z ∧ (v=.onPayment ∨ d.due.before z=false) := by
  have x := (time_iff _ _ _ _ _ _ h).mp j
  have whenPaid := (first_iff _ _ _ _ ((prepare_iff ..).mp h).2.2.2.2.2.1).mpr x.1
  obtain ⟨_,_,close,law,basis,_⟩ := (prepare_iff ..).mp h
  refine ⟨?_,x⟩
  simp [input,Contract.release,law,close,basis,collected,whenPaid]
  rfl

theorem changed (d cut) :
    clock .onPayment d cut ≠ clock .byDeadline d cut ↔
    (threshold d.price 0 d.rows=none ∧ cut.before d.due=false) ∨
      ∃ p, threshold d.price 0 d.rows=some p ∧ d.due.before p=true := by
  unfold clock
  cases threshold d.price 0 d.rows with
  | none => cases k : cut.before d.due <;> simp [test,k]
  | some p => cases k : d.due.before p <;> simp [test,k]

end Dogma.Cession.Bargains.PriceTime
