import Dogma.MixedElectionLaw




set_option autoImplicit false
namespace Dogma.MixedElection.History.Simultaneous
open Alternative
variable (h : History)

def idle (x : Event) :=
  match x.what.way with
  | .oral _ _ => !can h.v h.old h.m.date x && !can h.v h.now h.t x
  | _ => false

def Idle (x : Event) :=
  (∃ u b, x.what.way = .oral u b) ∧ ¬ Effective h.v h.old h.m.date x ∧
    ¬ Effective h.v h.now h.t x

theorem idle_iff (x) : idle h x = true ↔ Idle h x := by
  cases hx : x.what.way <;> simp [idle,Idle,hx,←can_iff]

theorem noPayment (x) (g : Idle h x) (a y t) : ¬ Performed a y t x := by
  obtain ⟨⟨u,b,w⟩,_⟩ := g
  rintro ⟨_,_,_,_,_,_,d,_⟩
  rw [w] at d
  contradiction

def gate :=
  if !h.plausible then Gate.invalid
  else if h.xs.any (fun x => h.relevant x && x.time == h.m.date && !idle h x) then .orderOpen
  else if h.xs.any h.crossing then .letterInTransit
  else if h.xs.any (fun x => h.former x && Cession.Mail.undecided h.box x.time h.m)
    then .noticeOrder
  else .ready

def Ready :=
  h.Facts ∧
  (∀ x ∈ h.xs, x.deal = h.old.deal → x.what.debt = h.old.debt → x.time = h.m.date → Idle h x) ∧
  (∀ x ∈ h.xs, h.crossing x ≠ true) ∧
  (∀ x ∈ h.xs, h.Former x → Cession.Mail.undecided h.box x.time h.m ≠ true)

theorem gate_iff : gate h = .ready ↔ Ready h := by
  have step (p : Prop) [Decidable p] (a b : Gate) (k : a ≠ .ready) :
      (if p then a else b) = .ready ↔ ¬p ∧ b = .ready := by split <;> simp_all
  rw [gate,step _ .invalid _ (by decide),step _ .orderOpen _ (by decide),
    step _ .letterInTransit _ (by decide),step _ .noticeOrder _ (by decide)]
  simp only [Ready,List.any_eq_true,Bool.and_eq_true,relevant,
    former_iff,beq_iff_eq,Bool.not_eq_true]
  simp [facts_iff,idle_iff]


def review := if gate h = .ready then some h.finding else none

theorem review_iff (z) : review h = some z ↔ Ready h ∧ h.finding = z := by
  rw [review,← gate_iff]
  split <;> simp_all

theorem previous {z} (r : h.review = some z) : review h = some z := by
  obtain ⟨⟨a,b,c⟩,v⟩ := (h.review_iff ..).mp r
  exact (review_iff ..).mpr ⟨⟨a,fun x m u w e => (b x m u w e).elim,c⟩,v⟩

theorem changed {z} (r : review h = some z) (prior : h.review = none) :
    ∃ x ∈ h.xs, x.deal = h.old.deal ∧ x.what.debt = h.old.debt ∧
      x.time = h.m.date ∧ Idle h x ∧ ∀ a y t, ¬ Performed a y t x := by
  obtain ⟨⟨a,b,c⟩,v⟩ := (review_iff ..).mp r
  apply Classical.byContradiction
  intro no
  have old : h.Ready := by
    refine ⟨a,fun x m p q e => ?_,c⟩
    have u := b x m p q e
    exact no ⟨x,m,p,q,e,u,noPayment h x u⟩
  have yes := (h.review_iff ..).mpr (And.intro old v)
  rw [prior] at yes
  contradiction

theorem ordered (g : Ready h) : Trace.Admissible h.xs := g.1.2.2.2.2.2.2.1
end Dogma.MixedElection.History.Simultaneous
