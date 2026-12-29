import Dogma.ImmediateInventory



set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor
open Life Life.Ledger Mixed Revision Integrated Common

structure View where
  event : Line
  debtor : Person
  creditor : Person
  expense : Nat
  direct : Nat
  deriving Repr, DecidableEq

def view (s : Packet) (q : Question) (b : Hearing) (a : Series.Entry) : View :=
  let h := a.history
  ⟨inspectLine s q b a,h.e.claim.debtor,h.file.creditor,h.e.claim.limit,h.cash.fromCreditor⟩

def arose (x : View) (n : Nat) : FilingReview.Reading → Prop
  | .filing1239 => x.event.document=true ∧ n=x.expense
  | .receipt1238 | .fullReceipt => 0<x.event.received ∧ x.event.received=x.expense ∧ n=x.expense
  | .firstReceipt => 0<x.event.received ∧ n=x.expense
  | .proportional => 0<x.event.received ∧ n=x.event.received

def claim (x : View) (v : FilingReview.Reading) (d c n rest : Nat) :=
  x.event.elected=some .repeatRegress ∧ x.event.permitted.regress=true ∧
  x.direct=0 ∧ x.event.received=x.event.paid ∧ x.event.paid≤x.expense ∧
  arose x n v ∧ d=x.debtor ∧ c=x.creditor ∧ x.event.regained+rest=n

theorem cashOnly (h : Common.History) (p : Rights) :
    (h.cash.fromCreditor+h.cash.fromDebtor=h.actual.paid ∧ p.regress=true ∧
      Realizable h.e.claim.limit p (some .debtor) h.cash) ↔
    (p.regress=true ∧ h.cash.fromCreditor=0 ∧ h.file.received=h.actual.paid ∧
      h.actual.paid≤h.e.claim.limit) := by
  rw [←collection_iff]
  change _ ↔ p.regress=true ∧ h.cash.fromCreditor=0 ∧ h.cash.fromDebtor=h.actual.paid ∧ _
  generalize h.cash=t
  cases t with
  | mk a b =>
    cases p with
    | mk x y =>
      cases x <;> cases y <;> simp [admissible]
      all_goals
        constructor
        · rintro ⟨e,⟨l,rfl⟩,_⟩
          simp only [Nat.zero_add] at e l
          exact ⟨rfl,e,e ▸ l⟩
        · rintro ⟨rfl,e,l⟩;simp [e,l]

theorem moment (s q b a n) (v : FilingReview.Reading) :
    arose (view s q b a) n v ↔ (v=.filing1239 → a.history.e.act=.yes) ∧
      Cause a.history.file v a.history.e.claim.limit n := by
  cases v <;> simp only [arose,view,inspectLine,History.filedFully,Cause,
    FilingReview.Report.fullFiling,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] <;>
    simp [and_assoc,and_comm,and_left_comm]

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {b : Hearing} {k : Series.Version} {a : Series.Entry}

theorem exactClaim (h : Admitted i s q u b k) (x : a ∈ k.course) (d c n r) :
    (view s q b a).event.decision=.due d c n r ↔ claim (view s q b a) q.plan.trigger d c n r := by
  change a.row.result=.due d c n r ↔ _
  rw [SeriesLink.due_iff h x,claim,moment]
  have m := cashOnly a.history (Hearing.rights s q b a)
  unfold Supported
  simp only [view,inspectLine,and_assoc] at *
  exact and_congr_right' (by
    repeat rw [←and_assoc] at *
    exact and_congr (and_congr (and_congr (and_congr (and_congr m Iff.rfl) Iff.rfl)
      Iff.rfl) Iff.rfl) Iff.rfl)

theorem beforePayment (h : Admitted i s q u b k) (x : a ∈ k.course)
    (nothing : a.history.actual.paid=0) {d c n r}
    (y : a.row.result=.due d c n r) :
    q.plan.trigger=.filing1239 ∧ a.history.filedFully=true ∧
    a.history.pick q.plan.election=some .repeatRegress ∧ n=a.history.e.claim.limit := by
  obtain ⟨p,_,_,z,_,f,_⟩ := (exactClaim h x d c n r).mp y
  change a.history.file.received=a.history.actual.paid at z
  rw [nothing] at z
  cases t : q.plan.trigger <;> rw [t] at f <;> simp [arose,view,inspectLine,z] at f
  exact ⟨rfl,f.1,p,f.2⟩

end Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor
