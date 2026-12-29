import FixReturnCore
set_option autoImplicit false
namespace Revision.DerivedReturn
open Life Life.Ledger Mixed

variable {i : Input} {a : Answer} {z : Report} {xs : List Payout} {r : Payout}

theorem checked_iff (test : List Payout → Payout → Option Fault) (past xs : List Payout) :
    checkRows test past xs = none ↔
      ∀ front r rest, xs = front ++ r :: rest → test (past ++ front) r = none := by
  induction xs generalizing past with
  | nil =>
    constructor
    · intro _ front r rest eq
      cases front <;> contradiction
    · intro _; rfl
  | cons x xs ih =>
    have eq : checkRows test past (x :: xs) = none ↔
        test past x = none ∧ checkRows test (past ++ [x]) xs = none := by
      cases h : test past x <;> simp [checkRows,h]
    rw [eq,ih]
    constructor
    · rintro ⟨hx,hy⟩ front r rest cut
      cases front with
      | nil => cases cut; simpa using hx
      | cons u us =>
        obtain ⟨rfl,tail⟩ := List.cons.inj cut
        simpa [List.append_assoc] using hy us r rest tail
    · intro h
      refine ⟨by simpa using h [] x xs rfl, ?_⟩
      intro front r rest cut
      simpa [List.append_assoc] using h (x::front) r rest (by rw [cut]; rfl)


structure Valid (i : Input) (xs : List Payout) (z : Report) : Prop where
  run : Revision.evaluate i = .ok z.primary
  terms : z.terms = i.story.raw.terms
  rules : z.rules = i.story.rules
  rows : z.posted = observed i.story.raw.asOf xs
  structural : checkRows (slot i) [] xs = none
  paid : checkRows (permit z.terms z.rules z.primary.events) [] z.posted = none

theorem with_primary (run : Revision.evaluate i = .ok a) (xs : List Payout) :
    evaluate i xs = attach i a run xs := by
  unfold evaluate
  split
  · rename_i h; rw [run] at h; contradiction
  · rename_i h; cases Except.ok.inj (h.symm.trans run); rfl

theorem graph : evaluate i xs = .ok z ↔ Valid i xs z := by
  constructor
  · intro h
    unfold evaluate at h
    split at h
    · contradiction
    next a ha =>
      unfold attach at h
      split at h
      · contradiction
      next hs =>
        dsimp only at h
        split at h
        · contradiction
        next hp =>
          cases Except.ok.inj h
          exact ⟨ha,rfl,rfl,rfl,hs,hp⟩
  · intro v
    rw [with_primary v.run]
    unfold attach
    rw [v.structural]
    dsimp only
    rw [← v.rows,← v.terms,← v.rules,v.paid]

theorem primary_error {err : Revision.Error} (h : Revision.evaluate i = .error err)
    (xs : List Payout) : evaluate i xs = .error (.primary err) := by
  unfold evaluate
  split
  · rename_i h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; contradiction

theorem empty (h : Revision.evaluate i = .ok a) :
    evaluate i [] = .ok ⟨a,i.story.raw.terms,i.story.rules,[]⟩ := by
  rw [with_primary h]; rfl

theorem original (ok : evaluate i xs = .ok z) :
    Revision.evaluate i = .ok z.primary ∧
    (Revision.evaluate i).map (fun a => a.principal.book.remaining) =
      .ok z.primary.principal.book.remaining ∧
    z.primary.principal.book.remaining + (z.primary.principal.book.creditedBy .original +
      z.primary.principal.book.creditedBy .incoming + z.primary.principal.spent +
      z.primary.principal.book.offset) = i.story.raw.terms.principal := by
  have h := (graph.mp ok).run
  refine ⟨h, by rw [h]; rfl, ?_⟩
  exact (Model.whole ((Model.graph _ _).mp (accepted h).1)).2.2.2.2.2.1

theorem Valid.visible_iff (v : Valid i xs z) : r ∈ z.posted ↔
    r ∈ xs ∧ r.day ≤ i.story.raw.asOf := by
  simp [v.rows,observed,List.mem_filter]

theorem Valid.same_visible (v : Valid i xs z) :
    z.primary.events = visible i.story.raw := (accepted v.run).2.2.2.1

structure Placed (i : Input) (front : List Payout) (r : Payout) : Prop where
  debt : r.debt = i.story.raw.terms.debt
  fresh : ∀ e ∈ i.story.raw.events, e.id ≠ r.id
  distinct : ∀ q ∈ front, q.id ≠ r.id
  comparable : ∀ e ∈ i.story.raw.events, before e r.event = true ∨ before r.event e = true
  after : ∀ q ∈ front, before q.event r.event = true
  payer : r.payer = i.story.raw.terms.creditor
  payee : Timeline.debtorRole i.story.raw.terms r.payee = true
  unmarked : ∀ m ∈ i.story.rules.reimbursements, m.payment ≠ r.id ∧ m.source ≠ r.id

theorem Valid.position (v : Valid i xs z) (front rest : List Payout)
    (cut : xs = front ++ r :: rest) : Placed i front r := by
  have h := (checked_iff _ _ _).mp v.structural _ _ _ cut
  simp only [List.nil_append,slot] at h
  repeat' first | contradiction | split at h
  rename_i hd hi ht hw hm
  simp [List.any_eq_true,List.all_eq_true] at hd hi ht hw hm
  exact ⟨hd, hi.1, hi.2, ht.1, ht.2, hw.1, hw.2, hm.1⟩

theorem Valid.slot_of_mem (v : Valid i xs z) (m : r ∈ z.posted) :
    ∃ front, Placed i front r := by
  obtain ⟨front,rest,cut⟩ := Compare.A.split_mem (v.visible_iff.mp m).1
  exact ⟨front,v.position _ _ cut⟩

theorem Valid.at_row (v : Valid i xs z) (front rest : List Payout)
    (cut : z.posted = front ++ r :: rest) :
    permit i.story.raw.terms i.story.rules z.primary.events front r = none := by
  rw [← v.terms,← v.rules]
  simpa only [List.nil_append] using (checked_iff _ _ _).mp v.paid _ _ _ cut

theorem filter_append {α : Type} (f : α → Bool) (as bs : List α) :
    (as ++ bs).filter f = as.filter f ++ bs.filter f := by
  induction as with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,List.filter_cons,ih]
    split <;> rfl



theorem no_future (t : Terms) (p : Model.Rules) (past : List Payout)
    (r : Payout) (es future : List Event)
    (late : ∀ e ∈ future, before e r.event ≠ true) :
    permit t p (es ++ future) past r = permit t p es past r := by
  simp only [permit,prior,filter_append,List.filter_eq_nil.mpr late,List.append_nil]



theorem same_day {ys : List Payout}
    (sx : checkRows (slot i) [] xs = none) (sy : checkRows (slot i) [] ys = none)
    (same : observed i.story.raw.asOf xs = observed i.story.raw.asOf ys) :
    evaluate i xs = evaluate i ys := by
  cases h : Revision.evaluate i with
  | error e => rw [primary_error h,primary_error h]
  | ok a =>
    rw [with_primary h,with_primary h]
    simp only [attach,sx,sy,same]

end Revision.DerivedReturn
