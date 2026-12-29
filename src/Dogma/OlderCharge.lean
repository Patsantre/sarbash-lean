import Dogma.DueInterestProof
set_option autoImplicit false
namespace Dogma.Cession.MovedAccrual.OlderCharge
open DueInterest





structure Statement where
  ended : Moment
  paid : List (Item Delivery)
  complete : Evidence
  unchanged : Evidence
  deriving Repr, DecidableEq

def obligation (x : Loan) (r : Result) : Bond :=
  {x.file.original.b with key:=x.liability.key,units:=r.period.sanction.units}

def paidIn (x : Loan) (r : Result) (s : Statement) :=
  volume (obligation x r) x.file.move.date s.paid

def review (x : Loan) (r : Result) (s : Statement) :=
  let m := x.file.move
  s.complete == .yes && s.unchanged == .yes && s.ended.earlier m.date &&
  x.remedy.kind == .lateInterest && r.transfer.sanction.units == 0 &&
  Trace.ordered s.paid && s.paid.all (fun a =>
    (obligation x r).direct a && a.uid != m.id &&
    s.ended.earlier a.time && a.time.earlier m.date &&
    (InterestShare.record x.file).all (fun b => a.uid != b.uid && a.time != b.time))

def Proper (x : Loan) (r : Result) (s : Statement) :=
  let m := x.file.move
  s.complete = .yes ∧ s.unchanged = .yes ∧ s.ended.earlier m.date = true ∧
  x.remedy.kind = .lateInterest ∧ r.transfer.sanction.units = 0 ∧
  Trace.Admissible s.paid ∧ ∀ a ∈ s.paid, Qualifies (obligation x r) a ∧ a.uid ≠ m.id ∧
    s.ended.earlier a.time = true ∧ a.time.earlier m.date = true ∧
    ∀ b ∈ InterestShare.record x.file, a.uid ≠ b.uid ∧ a.time ≠ b.time

theorem review_iff (x r s) : review x r s = true ↔ Proper x r s := by
  simp only [review,Proper,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
    List.all_eq_true,direct_iff,and_assoc]

def line (x : Loan) (s : Statement) (n : Nat) :=
  link x .lateInterest x.liability s.ended (some n)
def append (x : Loan) (r : Result) (s : Statement) (n : Nat) :=
  stock x r.transfer ++ (if 0 < n then [line x s n] else [])

def agreement (x : Loan) (r : Result) (s : Statement) (n : Nat) := do
  let u ← Mail.review x.file.original x.file.box x.file.move.date x.file.earlier
  Bundle.checked true u.current (event x) x.file.move.date true .together (append x r s n)

structure Report where
  details : Result
  balance : Account
  allRights : List Bundle.Satellite
  deriving Repr, DecidableEq

def evaluate (v : Reading) (x : Loan) (h : Hearing) (s : Statement) : Option Report := do
  let r ← DueInterest.evaluate v x h s.ended
  guard (review x r s)
  let a := settle r.period.sanction.units (paidIn x r s)
  let (b,ys) ← agreement x r s a.openAmount
  guard (b == r.acquired)
  return ⟨r,a,ys⟩

def Inventory (x r s n b ys) :=
  ∃ u, Mail.review x.file.original x.file.box x.file.move.date x.file.earlier = some u ∧
    Bundle.checked true u.current (event x) x.file.move.date true .together
      (append x r s n) = some (b,ys)

theorem inventory_iff (x r s n b ys) :
    agreement x r s n = some (b,ys) ↔ Inventory x r s n b ys := by
  simp only [agreement,Option.bind_eq_bind,Option.bind_eq_some,Inventory]

def Supported (v x h s) (z : Report) :=
  Outcome v x h s.ended z.details ∧ Proper x z.details s ∧
  Balances z.details.period.sanction.units (paidIn x z.details s) z.balance ∧
  Inventory x z.details s z.balance.openAmount z.details.acquired z.allRights

private theorem pass (p : Prop) [Decidable p] (u : Unit) :
    (guard p : Option Unit) = some u ↔ p := by
  cases u
  by_cases h : p <;> simp [h,guard]

theorem evaluate_iff (v x h s z) : evaluate v x h s = some z ↔ Supported v x h s z := by
  cases z with
  | mk r a ys =>
    simp only [evaluate,bind,Option.bind_eq_some,DueInterest.evaluate_iff,pure,Option.some.injEq,
      Report.mk.injEq,pass,review_iff,beq_iff_eq,Supported]
    constructor
    · rintro ⟨_,d,_,p,⟨b,w⟩,j,_,e,rfl,rfl,rfl⟩
      dsimp only at e
      subst b
      exact ⟨d,p,(settle_iff ..).mp rfl,(inventory_iff ..).mp j⟩
    rintro ⟨d,p,a',w⟩
    obtain rfl := (settle_iff ..).mpr a'
    exact ⟨_,d,(),p,_,(inventory_iff ..).mpr w,(),rfl,rfl,rfl,rfl⟩

end Dogma.Cession.MovedAccrual.OlderCharge
