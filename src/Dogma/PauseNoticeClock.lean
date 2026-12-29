import Dogma.GuaranteeDeskNotice
import Dogma.BankClaimClock
import Dogma.BankStandstillNotice




set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Notice
open Desk (Case paper doc main policy packets extra received bound)




inductive Source where
  | ordinary
  | calendar
  | contract (days : Nat)
  | supplement (index : Nat)
  deriving DecidableEq, Repr

def length (x : Case) := (paper x).text.reviewDays.getD 5
def nominal (x : Case) := Desk.lastDay x + length x
def supports (x : Case) : Source → Bool
  | .ordinary => decide (length x = 5 ∧ Desk.lastDay x = (Desk.receipt x).day ∧
      nominal x ∉ x.calendar.closedDays)
  | .calendar => decide (nominal x ∈ x.calendar.closedDays)
  | .contract n => (paper x).text.reviewDays == some n
  | .supplement i => (x.file.request.additions.get? i).any fun p =>
      decide (p ∈ extra x ∧ (Desk.receipt x).day < (received x p).day ∧
        (received x p).day = Desk.lastDay x)

def Basis (x : Case) : Source → Prop
  | .ordinary => length x = 5 ∧ Desk.lastDay x = (Desk.receipt x).day ∧ nominal x ∉ x.calendar.closedDays
  | .calendar => nominal x ∈ x.calendar.closedDays
  | .contract n => (paper x).text.reviewDays = some n
  | .supplement i => ∃ p, x.file.request.additions.get? i = some p ∧ p ∈ extra x ∧
      (Desk.receipt x).day < (received x p).day ∧ (received x p).day = Desk.lastDay x

theorem supports_iff (x s) : supports x s = true ↔ Basis x s := by
  cases s with
  | supplement i => cases e : x.file.request.additions.get? i <;> simp [supports,Basis,Option.any,e]
  | _ => simp [supports,Basis]



def valid (x : Case) (t : Moment) :=
  let d := x.file.copy.sent
  Intake.left d t && Certificate.inspect (paper x) (doc x).parties.guarantor
    x.file.copy.signed .yes (Intake.chronology d silent t) t == some (.nominal x.file.face)

def Issued (x : Case) (t : Moment) :=
  let d := x.file.copy.sent
  Intake.Left d t ∧ Certificate.Verified (paper x) (doc x).parties.guarantor x.file.copy.signed .yes ∧
    ∃ z, (paper x).text.review = .ok (.independent z) ∧
      ∃ w, (Intake.chronology d silent t).windowAt z (.atMoment ⟨t.day,t.pos⟩) = .ok (some w) ∧
        w.first ≤ t.day ∧ t.day ≤ w.last ∧ z.issued ≤ t.day ∧
        Settlement.Calculates silent t.day z.quantity x.file.face

theorem valid_iff (x t) : valid x t = true ↔ Issued x t := by
  simp only [valid,Bool.and_eq_true,Intake.left_iff,beq_iff_eq,Certificate.nominal]
  rfl

def Clear (x : Case) :=
  Desk.entry x = true ∧ Desk.resolved x = true ∧ Desk.matched x = true ∧
  Desk.covered x = some true ∧ Desk.relevant x = true ∧
  (∀ r ∈ Desk.rows x, Desk.Visible x r) ∧
  ∀ p ∈ packets x, ∃ m, Desk.Clock.date x p = some m ∧ Desk.Clock.Certain x m

theorem clear_iff (x) : Desk.clean x = true ↔ Clear x := by
  simp only [Desk.clear,Desk.Clock.moment,Clear]

def admissible (x : Case) (s : Source) :=
  Desk.clean x && valid x (Review.point (main x).sent) && valid x x.file.start &&
  (extra x).all (fun p => (received x p).earlier x.file.start) &&
  supports x s && (bound x).any (x.file.start.through ·)

def Within (x : Case) (s : Source) :=
  Clear x ∧ Issued x (Review.point (main x).sent) ∧ Issued x x.file.start ∧
  (∀ p ∈ extra x, (received x p).earlier x.file.start = true) ∧
  Basis x s ∧ 0 < length x ∧ length x ≤ 30 ∧ (x.span = .different ∨ 5 ≤ length x) ∧
  x.file.start.through ⟨x.calendar.lastDay (nominal x),x.close⟩ = true

theorem limit_iff (x b) : bound x = some b ↔
    0 < length x ∧ length x ≤ 30 ∧ (x.span = .different ∨ 5 ≤ length x) ∧
      b = ⟨x.calendar.lastDay (nominal x),x.close⟩ := by
  simp only [Desk.deadline,Review.window_iff,length,nominal]
  constructor
  · rintro ⟨w,⟨p,q,u,_,v⟩,rfl⟩
    exact ⟨p,q,u,by rw [v]⟩
  · rintro ⟨p,q,u,rfl⟩
    exact ⟨⟨Desk.lastDay x+1,_⟩,⟨p,q,u,rfl,rfl⟩,rfl⟩

theorem admissible_iff (x s) : admissible x s = true ↔ Within x s := by
  have any : (bound x).any (x.file.start.through ·) = true ↔
      ∃ b, bound x = some b ∧ x.file.start.through b = true := by
    cases bound x <;> simp [Option.any]
  simp only [admissible,Bool.and_eq_true,clear_iff,valid_iff,List.all_eq_true,supports_iff,
    any,limit_iff,Within,and_assoc]
  simp only [exists_and_left,exists_eq_left]

theorem calendar_iff (x : Case) (b) (h : bound x = some b) :
    Basis x .calendar ↔ nominal x < b.day := by
  obtain ⟨lo,op,_,all⟩ := Desk.fromText x b h
  change nominal x ≤ b.day at lo
  constructor
  · intro k
    change nominal x ∈ x.calendar.closedDays at k
    exact Nat.lt_of_le_of_ne lo (fun e => op (e ▸ k))
  · exact all _ (Nat.le_refl _)

theorem selectedPacket {x i} (h : Within x (.supplement i)) :
    ∃ p, x.file.request.additions.get? i = some p ∧ (policy x).supplements = .linked ∧
      p.accompaniesRequest = some true ∧ p.annexes ≠ [] ∧
      (received x p).earlier x.file.start = true ∧
      (Desk.receipt x).day < (received x p).day ∧ (received x p).day = Desk.lastDay x := by
  obtain ⟨_,_,_,early,⟨p,j,included,gt,top⟩,_⟩ := h
  have before := early p included
  cases e : (policy x).supplements <;> simp [extra,e,Desk.following,
    Review.Parcel.part,List.mem_filter,Review.Parcel.accepted_iff] at included
  exact ⟨p,j,rfl,included.2.2.1,included.2.2.2,before,gt,top⟩

theorem noConfirmation (x s p) (m : p ∈ packets x) (gap : Desk.timed x p = none) :
    admissible x s = false := by
  rw [← Bool.not_eq_true,admissible_iff]
  intro h
  have k := (Desk.clear x).mp ((clear_iff x).mpr h.1)
  have t := k.2.2.2.2.2.2 p m
  rw [gap] at t
  contradiction

end Dogma.Guarantee.Pause.Notice
