import Dogma.TrancheLedger
set_option autoImplicit false
namespace Dogma.Repeat.Slice
open Life Life.Ledger Revision Integrated Common

def Charge (b : Book) (d : Duty) (h : Common.History) :=
  h.e.obligation=d ∧ h.e.claim.source=h.e.second.id ∧
  before d.paid h.e.second=true ∧ h.e.second.debt=d.paid.debt ∧
  0<h.e.claim.limit ∧
  h.e.second.fact=.paid d.surety b.terms.creditor d.debtor h.e.claim.limit
instance (b d h) : Decidable (Charge b d h) := by unfold Charge;infer_instance

def gross (hs : List Common.History) := hs.foldr (fun h n => h.e.claim.limit+n) 0

structure Table where
  lastID : EventId
  rows : List Row
  maximum : Nat
  finalCash : Nat
  charges : List (EventId × Nat)
  deriving Repr, DecidableEq

def table (b : Book) (c : Surety.Contract) (d : Duty) (l : Line) (hs : List Common.History) :=
  Table.mk l.event.id (disclose b d) (min c.limit b.terms.principal) l.credited
    (hs.map (fun h => (h.e.claim.source,h.e.claim.limit)))

def Table.total (t : Table) := totals t.maximum t.finalCash t.rows
def Table.repeated (t : Table) := t.charges.foldr (fun p n => p.2+n) 0

def obtainTable (z : Integrated.Report) (f : Series.File) (d : Series.Answer) : Option Table := do
  let b := z.answer.principal.book
  let c ← z.answer.principal.security.contract
  let a ← duty z f.discharge
  let l ← b.lookup f.discharge
  if Fits b c a l ∧ (d.expenses.all fun h => decide (Charge b a h))=true then
    some (table b c a l d.expenses) else none

def Records (z : Integrated.Report) (f : Series.File) (d : Series.Answer) (t : Table) :=
  let b := z.answer.principal.book
  ∃ c a l, z.answer.principal.security.contract=some c ∧ Required z f.discharge a ∧
    b.lookup f.discharge=some l ∧ Fits b c a l ∧
    (∀ h ∈ d.expenses, Charge b a h) ∧ t=table b c a l d.expenses

theorem obtain_iff (z f d t) :
    obtainTable z f d=some t ↔ Records z f d t := by
  simp only [obtainTable,Records,Option.bind_eq_bind,Option.bind_eq_some,← duty_iff]
  constructor
  · rintro ⟨c,u,a,w,l,e,k⟩
    split at k
    · rename_i p
      cases k
      exact ⟨c,a,l,u,w,e,p.1,fun h b => of_decide_eq_true ((List.all_eq_true.mp p.2) h b),rfl⟩
    · cases k
  · rintro ⟨c,a,l,u,w,e,p,q,rfl⟩
    refine ⟨c,u,a,w,l,e,if_pos ⟨p,List.all_eq_true.mpr ?_⟩⟩
    intro h k
    exact decide_eq_true (q _ k)

theorem total (b c a l hs) :
    (table b c a l hs).repeated=gross hs := by
  induction hs with
  | nil => rfl
  | cons h t ih => exact congrArg (fun n => h.e.claim.limit+n) ih

theorem counted (z f d t) (r : Records z f d t) (ok : Series.view z f=.ok d) :
    Valid t.total ∧ t.repeated=gross d.expenses ∧
    t.charges.map Prod.fst=f.costs.map Pair.Cost.source ∧
    ∀ v ∈ d.readings, t.repeated=Series.limits v.course ∧
      Series.nowPaid v.course≤t.repeated := by
  obtain ⟨c,a,l,_,_,_,fit,_,rfl⟩ := r
  obtain ⟨h,e⟩ := (Series.view_iff ..).mp ok
  obtain ⟨_,_,_,_,x⟩ := (Series.inspect_iff ..).mp h
  refine ⟨fit.2.2.2.2.2.2.2.1,total ..,?_,?_⟩
  · simp only [table,List.map_map]
    exact (Series.everyKey _ _ _ _ x).1
  intro v y
  rw [e] at y
  have p := (Series.versions_iff ..).mp y
  have q : gross (v.course.map Series.Entry.history)=Series.limits v.course := by
    suffices ∀ xs : List Series.Entry, gross (xs.map Series.Entry.history)=Series.limits xs from this _
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (fun n => a.history.e.claim.limit+n) ih
  rw [p.1] at q
  rw [total,q]
  exact ⟨rfl,(Series.money _ _ p.2.1).1⟩
end Dogma.Repeat.Slice
