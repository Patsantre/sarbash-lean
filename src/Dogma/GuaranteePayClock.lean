import Dogma.GuaranteeArrivals
import Dogma.GuaranteeLedger


set_option autoImplicit false
namespace Dogma.Guarantee.Review.Parcel
structure Decision where
  guarantee : Key
  demand : Key
  bank : Person
  made : Moment
  positive : Bool

def recognized (x : File) (t : Moment) (p : Decision) :=
  x.g.id==p.guarantee && x.f.main.demand==p.demand && x.g.parties.guarantor==p.bank &&
    (date x t x.f.main).earlier p.made && p.made.through t &&
    (part x t).all (fun a => (date x t a).earlier p.made)

theorem afterAll (x t p) : recognized x t p=true ↔
    x.g.id=p.guarantee ∧ x.f.main.demand=p.demand ∧ x.g.parties.guarantor=p.bank ∧
    (date x t x.f.main).earlier p.made=true ∧ p.made.through t=true ∧
    ∀ a ∈ x.f.additions, accepted x t a=true → (date x t a).earlier p.made=true := by
  simp [recognized,part,List.all_eq_true,List.mem_filter,and_assoc]

def before (t : Moment) (xs : Ledger.History) :=
  xs.filter (fun e => e.time.through t)
def linked (x : File) (t : Moment) := Ledger.applyTo x.g x.f.main.demand t
def credited (x : File) (t : Moment) (xs : Ledger.History) := Ledger.total (linked x t) (before t xs)
def timePaid (x : File) (t : Moment) (w : Dates) (xs : Ledger.History) :=
  Ledger.total (fun e => linked x t e && decide (e.time.day≤w.last)) (before t xs)
def consistent (x : File) (t : Moment) (p : Decision) (xs : Ledger.History) :=
  x.f.subject==x.g.object && decide (0<x.f.requested) &&
    Trace.ordered (before t xs) && decide (credited x t xs≤x.f.requested) &&
    (before t xs).all (fun e => !linked x t e ||
      (p.made.earlier e.time && decide (0<e.what.units) && e.uid != x.f.main.demand))

inductive Status where | noDecisionToPay | noDate | openPeriod | paidInTime | delay
  deriving Repr,DecidableEq
def phase (x : File) (t : Moment) (w : Dates) (p : Decision) (xs : Ledger.History) (v : Clock) :=
  if !p.positive then Status.noDecisionToPay
  else if v=.reviewOnly then .noDate
  else if x.f.requested≤timePaid x t w xs then .paidInTime
  else if w.last<t.day then .delay else .openPeriod
def assess (x : File) (t : Moment) (p : Decision) (xs : Ledger.History)
    (v : Bundle) (r : Span) (u : Clock) := do
  let w ← interval x t v r
  if recognized x t p && consistent x t p xs then
    some (w,decide (p.made.day≤w.last),if p.positive then some x.f.requested else none,
      credited x t xs,phase x t w p xs u)
  else none
theorem result (x t p xs v r u w b n paid s) :
    assess x t p xs v r u=some (w,b,n,paid,s) ↔
    interval x t v r=some w ∧ recognized x t p=true ∧ consistent x t p xs=true ∧
    decide (p.made.day≤w.last)=b ∧ (if p.positive then some x.f.requested else none)=n ∧
    credited x t xs=paid ∧ phase x t w p xs u=s := by
  cases h : interval x t v r with
  | none => simp [assess,h]
  | some y =>
    by_cases a : recognized x t p=true ∧ consistent x t p xs=true
    · simp [assess,h,a]; intro e; subst y; exact Iff.rfl
    · cases i : recognized x t p <;> cases j : consistent x t p xs <;> simp_all [assess]

theorem delay (x t w p xs v) : phase x t w p xs v=.delay ↔
    p.positive=true ∧ v=.common ∧ timePaid x t w xs<x.f.requested ∧ w.last<t.day := by
  cases v <;> cases a : p.positive <;>
    simp [phase,a] <;> repeat' first | split | omega | simp_all

theorem immediate (x t w p xs v) : phase x t w p xs v=.paidInTime ↔
    p.positive=true ∧ v=.common ∧ x.f.requested≤timePaid x t w xs := by
  cases v <;> cases a : p.positive <;>
    simp [phase,a] <;> split <;> simp_all <;> split <;> simp_all
end Dogma.Guarantee.Review.Parcel
