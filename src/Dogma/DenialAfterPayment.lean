import Dogma.BankNegativeAccount




set_option autoImplicit false
namespace Dogma.Guarantee.BankNegative.After
open Ceiling.Delay
open Review (Dates Span)
open Review.Parcel (recognized consistent interval credited before linked)

def order (y : Review.Parcel.File) (t d : Moment) (e : Item Ledger.Payment) :=
  d.earlier e.time ||
    (e.time.earlier d && (Review.Parcel.date y t y.f.main).earlier e.time &&
      (Review.Parcel.part y t).all fun a => (Review.Parcel.date y t a).earlier e.time)

def consistentAt (x : Ceiling.Delay.Case) (t : Moment) :=
  let y := Ceiling.Delay.record x
  if x.chosen.positive then consistent y t x.chosen x.paid else
    y.f.subject==y.g.object && decide (0<y.f.requested) &&
    Trace.ordered (before t x.paid) && decide (credited y t x.paid≤y.f.requested) &&
    (before t x.paid).all fun e => !linked y t e ||
      (order y t x.chosen.made e && decide (0<e.what.units) && e.uid != y.f.main.demand)

def check (x : Ceiling.Delay.Case) (t : Moment) (v : Span) :=
  if packet x t && recognized (Ceiling.Delay.record x) t x.chosen &&
      consistentAt x t
  then interval (Ceiling.Delay.record x) t .received v else none

def Checked (x : Ceiling.Delay.Case) (t : Moment) (v : Span) (w : Dates) : Prop :=
  active x (Review.point x.request.main.sent)=true ∧ active x t=true ∧
  Unified.monetary x.d.text.object=true ∧ three x.d.text.parties=true ∧
  x.d.text.quantity=.fixed x.face ∧ x.noPause=.yes ∧
  Review.cleared (inquiry x) x.request .demand=true ∧
  Unified.fullFile (inquiry x) x.request=true ∧
  recognized (Ceiling.Delay.record x) t x.chosen=true ∧ consistentAt x t=true ∧
  interval (Ceiling.Delay.record x) t .received v=some w

theorem check_iff (x t v w) : check x t v=some w ↔ Checked x t v w := by
  simp [check,packet,Checked,and_assoc]
  split <;> simp_all

theorem decisionTime {x t v w} (h : Checked x t v w) : x.chosen.made.through t=true := by
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := h
  exact ((Review.Parcel.afterAll ..).mp r).2.2.2.2.1


theorem allocation {b t v w n} (a : Checked b.x t v w) (c : Compatible b t v)
    (h : Posted b t n) :
    n+received b.x t=quota b ∧ n+spent b.x t≤b.x.face ∧
    n+received b.x t≤b.x.request.requested := by
  obtain ⟨s,u,l,r⟩ := splitRegister h
  have full : b.x.request.requested+share b.peer≤b.x.face ∨ paidElsewhere b t=share b.peer := by
    cases e : b.peer with
    | none => exact .inr (by simp [paidElsewhere,e,share])
    | some p =>
      rcases (c _ e).2 with i|i
      · exact .inl i
      · have m := Court.later (Ceiling.Delay.record (sibling b.x p)) _ _ b.x.paid (decisionTime a)
        change received (sibling b.x p) b.x.chosen.made≤received (sibling b.x p) t at m
        simp only [paidElsewhere,e,Option.map,Option.getD,share] at l ⊢
        exact .inr (by omega)
  have z := h.2.2
  unfold quota
  omega

def review (b : Book) (t : Moment) (v : Span) : Option State := do
  let w ← check b.x t v
  if compatible b t v then
    let z ← register b t
    return ⟨w,z.onDemand,!b.x.chosen.positive && decide (received b.x b.x.chosen.made<quota b),
      decide (w.last<t.day ∧ timelyPaid b t w<quota b)⟩
  else none

def Facts (b : Book) (t : Moment) (v : Span) (w : Dates) (n : Nat) : Prop :=
  Checked b.x t v w ∧ Compatible b t v ∧ Posted b t n

def Outcome (b : Book) (t : Moment) (v : Span) (s : State) : Prop :=
  Facts b t v s.period s.balance ∧
  (s.wrongful=true ↔ b.x.chosen.positive=false ∧ received b.x b.x.chosen.made<quota b) ∧
  (s.delayed=true ↔ s.period.last<t.day ∧ timelyPaid b t s.period<quota b)

theorem review_iff (b t v s) : review b t v=some s ↔ Outcome b t v s := by
  cases s with
  | mk w n r d =>
    have bool (y : Bool) (P : Prop) [Decidable P] :
        (y=true ↔ P) ↔ decide P=y := by cases y <;> simp
    have neg (y : Bool) : decide (y=false) = !y := by cases y <;> rfl
    simp only [Outcome,Facts,←check_iff,←compatible_iff,←posted_iff,bool]
    cases a : check b.x t v <;> cases c : compatible b t v <;> cases g : register b t <;>
      simp [review,a,c,g,and_assoc,neg] <;> intros <;> subst_vars <;> simp [eq_comm,neg]


theorem funded {b t v s} (h : review b t v=some s) :
    s.balance+Court.sum (payments b.x t)=quota b ∧
    s.balance+spent b.x t≤b.x.face ∧
    s.balance+received b.x t≤b.x.request.requested := by
  obtain ⟨⟨a,c,p⟩,_⟩ := (review_iff ..).mp h
  rw [Court.oneSum]
  exact allocation a c p


theorem stage {b t v s} (h : review b t v=some s) (pos : 0<s.balance) :
    s.protected=true ↔ b.x.chosen.positive=false ∨ s.period.last<t.day := by
  obtain ⟨⟨a,c,p⟩,r,d⟩ := (review_iff ..).mp h
  have m := (allocation a c p).1
  have l := throughTerm b t s.period
  have j : received b.x b.x.chosen.made≤received b.x t :=
    Court.later _ _ _ _ (decisionTime a)
  rw [State.protected,Bool.or_eq_true,r,d]
  simp [show received b.x b.x.chosen.made<quota b by omega,
        show timelyPaid b t s.period<quota b by omega]

end Dogma.Guarantee.BankNegative.After
