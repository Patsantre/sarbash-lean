import Dogma.PledgeTitle
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File



structure Account where
  transferred : Nat
  outstanding : Nat
  collectible : Nat
  abovePersonal : Nat
  overpaid : Nat
  deriving DecidableEq, Repr

def amounts (face room first second : Nat) : Account :=
  let atChange := face-first
  let limit := min atChange room
  ⟨atChange,atChange-second,limit-second,second-limit,second-atChange⟩

theorem accounting (face room a b) (enough : a≤face) :
    let f := amounts face room a b
    f.outstanding+a+b=face+f.overpaid ∧
    f.collectible+b=min f.transferred room+f.abovePersonal ∧
    f.collectible≤f.outstanding ∧ f.overpaid≤f.abovePersonal ∧
    (f.outstanding=0 ↔ face≤a+b) := by
  dsimp only [amounts]; omega

def book (i : Input) (z : Status) (t : Moment) (xs : Payments) :=
  let b := i.file.payment.primary.b
  amounts b.units z.collectible (volume b t xs.prior) (volume z.title t xs.later)

theorem account_iff (i z t xs f) :
    book i z t xs=f ↔ ∃ a b,
    Received i.file.payment.primary.b t xs.prior a ∧ Received z.title t xs.later b ∧
    f=amounts i.file.payment.primary.b.units z.collectible a b := by
  constructor
  · rintro rfl
    exact ⟨_,_,(received_iff ..).mp rfl,(received_iff ..).mp rfl,rfl⟩
  rintro ⟨a,b,ha,hb,rfl⟩
  simp only [book,(received_iff ..).mpr ha,(received_iff ..).mpr hb]

def principal (i : Input) :=
  let f := i.file.payment
  i.file.claim=⟨f.primary.b.units,0,0,0,0⟩ ∧ f.i.covers .principal=true
instance (i) : Decidable (principal i) := by unfold principal; infer_instance

theorem faceLimit (i) (h : principal i) :
    Inheritance.cap i.file≤i.file.payment.primary.b.units := by
  apply Nat.le_trans (Nat.min_le_left _ _)
  simp [Inheritance.covered,h.1,Volume.value,Volume.slice,Volume.net,h.2]
  <;> split <;> simp

def guarded (i : Input) (r : Route) (t : Moment) (z : Status) (xs : Payments) :=
  !collision i && (Denial.linked i).toOption.isSome && dated i && decide (principal i) &&
  valid i (change i r z.title.debtor) z.title t xs &&
  decide (0<(book i z t xs).transferred)

def Accepted (i : Input) (r : Route) (t : Moment) (z : Status) (xs : Payments) :=
  collision i=false ∧ Attached i ∧ Chronology i ∧ principal i ∧
  Accurate i (change i r z.title.debtor) z.title t xs ∧
  volume i.file.payment.primary.b t xs.prior<i.file.payment.primary.b.units

theorem eligible_iff (i r t z xs) :
    guarded i r t z xs=true ↔ Accepted i r t z xs := by
  have live : (Denial.linked i).toOption.isSome=true ↔ Attached i := by
    rw [←linked_iff]
    cases Denial.linked i with
    | error _ => simp [Except.toOption]
    | ok u => cases u; simp [Except.toOption]
  simp only [guarded,Accepted,Bool.and_eq_true,Bool.not_eq_true',live,dated_iff,
    decide_eq_true_eq,valid_iff,and_assoc,book,amounts]
  repeat' (apply and_congr_right; intro)
  omega

end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
