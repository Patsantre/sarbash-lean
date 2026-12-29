import Dogma.GuaranteePriceWindow
import Dogma.DenialAfterSuit




set_option autoImplicit false

namespace Dogma.Guarantee.AfterClaim
open BankNegative (Book others received spent share paidElsewhere quota sibling)
open Ceiling.Delay (active inquiry)
open Review (Span Dates)
open Review.Parcel (before interval)

def entries (b : Book) (t : Moment) := before t b.x.paid
def calls (b : Book) := b.x.request :: others b.peer



def examine (x : Ceiling.Delay.Case) (t : Moment) (v : Span) : Option Dates :=
  if active x (Review.point x.request.main.sent) && active x t &&
    Unified.monetary x.d.text.object && three x.d.text.parties && x.noPause==.yes &&
    Review.cleared (inquiry x) x.request .demand && Unified.fullFile (inquiry x) x.request &&
    (before t x.paid).all (fun e => e.uid != x.request.main.demand)
  then interval (Ceiling.Delay.record x) t .received v else none

def Proper (x : Ceiling.Delay.Case) (t : Moment) (v : Span) (w : Dates) : Prop :=
  active x (Review.point x.request.main.sent)=true ∧ active x t=true ∧
  Unified.monetary x.d.text.object=true ∧ three x.d.text.parties=true ∧
  x.noPause=.yes ∧ Review.cleared (inquiry x) x.request .demand=true ∧
  Unified.fullFile (inquiry x) x.request=true ∧
  (∀ e ∈ before t x.paid, e.uid≠x.request.main.demand) ∧
  interval (Ceiling.Delay.record x) t .received v=some w

theorem examine_iff (x t v w) : examine x t v=some w ↔ Proper x t v w := by
  have test (p : Prop) [Decidable p] (o : Option Dates) :
      (if p then o else none)=some w ↔ p ∧ o=some w := by
    split <;> simp_all
  simp only [examine,Proper,test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne,and_assoc]



def room (b : Book) (t : Moment) :=
  b.x.request.requested + share b.peer ≤ b.x.face ∨ paidElsewhere b t=share b.peer

instance (b : Book) (t : Moment) : Decidable (room b t) := by unfold room; infer_instance

def acceptable (b : Book) (t : Moment) (v : Span) :=
  (b.peer.all fun p => (examine (sibling b.x p) t v).isSome) &&
    decide (room b t) &&
    Register.Static.checked b.x.d.text b.x.d.filing b.x.face t (entries b t) (calls b)

def Supported (b : Book) (t : Moment) (v : Span) : Prop :=
  (∀ p, b.peer=some p → ∃ w, Proper (sibling b.x p) t v w) ∧ room b t ∧
    Register.Static.Supported b.x.d.text b.x.d.filing b.x.face t (entries b t) (calls b)

theorem acceptable_iff (b t v) : acceptable b t v=true ↔ Supported b t v := by
  simp only [acceptable,Supported,Bool.and_eq_true,decide_eq_true_eq,Register.Static.coverage,
    and_assoc,←examine_iff]
  cases b.peer <;> simp [Option.all,Option.isSome_iff_exists]

def debit (b : Book) (t : Moment) (v : Span) : Option (Dates × Nat) := do
  let w ← examine b.x t v
  if acceptable b t v then
    let z ← Ledger.balance b.x.d.text b.x.request.main.demand b.x.face
      b.x.request.requested t (entries b t)
    return (w,z.onDemand)
  else none


def Facts (b : Book) (t : Moment) (v : Span) (w : Dates) (n : Nat) : Prop :=
  Proper b.x t v w ∧ Supported b t v ∧ Trace.Admissible (entries b t) ∧
  Settlement.Calculates silent t.day b.x.d.text.quantity b.x.face ∧
  n=min (b.x.face-spent b.x t) (b.x.request.requested-received b.x t)

theorem spentAt (b t) :
    Ledger.total (Ledger.allowed b.x.d.text t) (entries b t)=spent b.x t := by
  unfold entries spent before
  induction b.x.paid with
  | nil => rfl
  | cons e es ih =>
    cases h : e.time.through t <;> simp [List.filter,h,Ledger.total,ih]
    simp [Ledger.allowed,h]

theorem debit_iff (b t v w n) : debit b t v=some (w,n) ↔ Facts b t v w n := by
  have paid : Ledger.total (Ledger.applyTo b.x.d.text b.x.request.main.demand t)
      (entries b t)=received b.x t := rfl
  simp only [debit,Facts,←examine_iff,←acceptable_iff,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨a,h,u⟩
    split at u
    · rename_i ok
      obtain ⟨z,p,e⟩ := Option.bind_eq_some.mp u
      obtain ⟨ad,value,_,r,l⟩ := (Ledger.report_iff ..).mp p
      change some (a,z.onDemand)=some (w,n) at e
      cases e
      exact ⟨h,ok,ad,value,by rw [l,r,spentAt,paid]⟩
    · contradiction
  · rintro ⟨h,ok,ad,value,e⟩
    refine ⟨w,h,?_⟩
    rw [if_pos ok, Option.bind_eq_some]
    refine ⟨⟨b.x.face,b.x.face-spent b.x t,n⟩,(Ledger.report_iff ..).mpr
      ⟨ad,value,rfl,by rw [spentAt],by rw [paid]; exact e⟩,rfl⟩





theorem partition {b t v w n} (h : Facts b t v w n) :
    spent b.x t=received b.x t+paidElsewhere b t ∧
    received b.x t≤b.x.request.requested ∧ paidElsewhere b t≤share b.peer ∧
    spent b.x t≤b.x.face := by
  let x := {b.x with paid:=entries b t, d:={b.x.d with text:={b.x.d.text with quantity:=.fixed b.x.face}}}
  let a : Book := ⟨x,b.peer⟩
  have post : BankNegative.Posted a t (min (x.face-spent x t) (x.request.requested-received x t)) :=
    ⟨⟨rfl,h.2.1.2.2.2⟩,h.2.2.1,rfl⟩
  have s : spent a.x t=spent b.x t := spentAt b t
  have r : received a.x t=received b.x t := BankNegative.postings a.x t
  have p : paidElsewhere a t=paidElsewhere b t := by
    change (b.peer.map fun e => received (sibling x e) t).getD 0=_
    unfold paidElsewhere
    cases b.peer with
    | none => rfl
    | some e => exact BankNegative.postings (sibling x e) t
  have k := BankNegative.splitRegister post
  rw [s,r,p] at k
  exact k

theorem allocation {b t v w n} (h : Facts b t v w n) :
    n+received b.x t=quota b ∧ n+spent b.x t≤b.x.face ∧
    n+received b.x t≤b.x.request.requested := by
  obtain ⟨s,r,p,_⟩ := partition h
  have e := h.2.2.2.2
  have m := h.2.1.2.1
  unfold room at m
  unfold quota
  omega

theorem certified {b t v w n} (h : Facts b t v w n) :
    Certificate.Verified (Ceiling.Delay.paper b.x) b.x.d.text.parties.guarantor b.x.marks .yes ∧
    (Ceiling.Delay.paper b.x).text.quantity=some b.x.d.text.quantity ∧
    ∀ f d, Settlement.amount f d b.x.d.text.quantity=b.x.face := by
  have c := ((Ceiling.Delay.same ..).mp h.1.2.1).2
  exact ⟨((Certificate.nominal ..).mp c).1,rfl,h.2.1.2.2.1.2⟩

end Dogma.Guarantee.AfterClaim
