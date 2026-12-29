import Dogma.Contractor
import Dogma.OptionalMenu
import Dogma.OptionalReading
import Dogma.Redress





set_option autoImplicit false
namespace Dogma.Optional.Contractor.Delay
open Alternative Redress

def primary (f : Bool) (i : Act) (fee : Nat) :=
  f && menu ⟨7,0⟩ contract i==some true && fee==0

theorem free (f i n) : primary f i n=true ↔ f=true ∧ i=repair ∧ n=0 := by
  simp only [primary,Bool.and_eq_true,beq_iff_eq]
  rw [Menu.principalOnly _ choice (by rfl)]
  simp [choice,and_assoc]

def missed (d : Moment) : Incident := ⟨owes faulty repair,d,.missing⟩

def covered (d : Moment) (b : Tender) (t : Moment) (x : Loss) (liable : Bool) :=
  faulty.fromTime.through d && d.earlier b.offer.time && d.earlier x.atTime &&
  relevant (missed d) t x && liable && x.id==82 && x.currency==1

def DelayLoss (d : Moment) (b : Tender) (t : Moment) (x : Loss) (liable : Bool) :=
  faulty.fromTime.through d=true ∧ d.earlier b.offer.time=true ∧ d.earlier x.atTime=true ∧
  Interest (missed d) t x ∧ liable=true ∧ x.id=82 ∧ x.currency=1

theorem valid (d b t x p) : covered d b t x p=true ↔ DelayLoss d b t x p := by
  simp [covered,DelayLoss,relevant_iff,and_assoc]

abbrev Payments := List (Item Delivery)
def since (x : Loss) (xs : Payments) := xs.filter fun e => x.atTime.through e.time


def book (d : Moment) (b : Tender) (t : Moment) (x : Loss) (p : Bool) (xs : Payments) :=
  if complete contract choice t b==some true && covered d b t x p && Trace.ordered xs &&
     xs.all (fun e => e.uid != b.start.uid && e.uid != b.offer.uid &&
       !(b.acceptance.any (fun a => e.uid==a.uid))) then
    some (balance (loss x.units) t (since x xs))
  else none

def Fresh (b : Tender) (xs : Payments) :=
  ∀ e ∈ xs, e.uid≠b.start.uid ∧ e.uid≠b.offer.uid ∧
    ∀ a, b.acceptance=some a → e.uid≠a.uid

theorem book_iff (d b t x p xs z) :
    book d b t x p xs=some z ↔
      (obliged contract choice t b=some true ∧ Accepted faulty choice t b) ∧
      DelayLoss d b t x p ∧ Trace.Admissible xs ∧ Fresh b xs ∧
      ∃ n, Received (loss x.units) t (since x xs) n ∧ Balances x.units n z := by
  unfold book
  have keep : xs.all (fun e => e.uid != b.start.uid && e.uid != b.offer.uid &&
       !(b.acceptance.any (fun a => e.uid==a.uid)))=true ↔ Fresh b xs := by
    cases h : b.acceptance <;> simp [Fresh,h,List.all_eq_true,Option.any,and_assoc]
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,valid,Trace.ordered_iff,keep,complete_iff] at h
    have a : obliged contract choice t b=some true ∧ Accepted faulty choice t b := h.1.1.1
    rw [and_iff_right a,and_iff_right h.1.1.2,and_iff_right h.1.2,and_iff_right h.2,Option.some.injEq,balance_iff]
    rfl
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,valid,Trace.ordered_iff,keep,complete_iff,and_assoc] at h
    constructor
    · intro a; contradiction
    · rintro ⟨a,b,c,d,_⟩; exact False.elim (h ⟨a.1,a.2,b,c,d⟩)

theorem money (d : Moment) (b t x p) (xs : Payments)
    (h : DelayLoss d b t x p) :
    volume (newDuty (missed d) x) t xs=volume (loss x.units) t xs := by
  have deal := h.2.2.2.1.2.2.1
  have id := h.2.2.2.2.2.1
  have cur := h.2.2.2.2.2.2
  have same : ∀ e, (newDuty (missed d) x).direct e=(loss x.units).direct e := by
    intro e
    rw [show newDuty (missed d) x={(loss x.units) with basis:=.derived faulty.debt} from by
          unfold newDuty; rw [id,deal,cur]; rfl]
    rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [volume,same,ih]

theorem once (d b t x p xs z) (ok : book d b t x p xs=some z) :
    demand (missed d) t x p xs=some z.openAmount := by
  obtain ⟨_,h,order,_,n,paid,bal⟩ := (book_iff ..).mp ok
  have id := h.2.2.2.2.2.1
  have lossKey : x.id≠(missed d).debt.key := by rw [id]; change 82 ≠ 17; decide
  have q := (cause _ _ _ _ _).mpr ⟨h.2.2.2.1,h.2.2.2.2.1,lossKey,rfl⟩
  apply (Redress.demand_iff ..).mpr
  refine ⟨_,q,order,n,?_,?_⟩
  · rw [← received_iff,money _ _ _ _ _ _ h]
    exact (received_iff ..).mpr paid
  · change x.units-n=z.openAmount
    have a := (settle_iff ..).mpr bal
    exact congrArg Account.openAmount a

theorem joint (d b t x p xs)
    (done : complete contract choice t b=some true) (late : DelayLoss d b t x p)
    (keys : Fresh b xs) (n : Nat) :
    demand (missed d) t x p xs=some n ↔
      ∃ z, book d b t x p xs=some z ∧ z.openAmount=n := by
  constructor
  · intro h
    have order := ((Redress.demand_iff ..).mp h).choose_spec.2.1
    have exactBook : book d b t x p xs=some (balance (loss x.units) t (since x xs)) :=
      (book_iff ..).mpr ⟨(complete_iff ..).mp done,late,order,keys,(balance_iff ..).mp rfl⟩
    exact ⟨_,exactBook,Option.some.inj ((once _ _ _ _ _ _ _ exactBook).symm.trans h)⟩
  · rintro ⟨z,k,rfl⟩
    exact once _ _ _ _ _ _ _ k

theorem noSecond (d b t x p xs z r) (ok : book d b t x p xs=some z) :
    decision r contract choice t (history b) ≠ some .demand :=
  noReturn _ _ _ _ _ b rfl ((complete_iff ..).mpr ((book_iff ..).mp ok).1)

end Dogma.Optional.Contractor.Delay
