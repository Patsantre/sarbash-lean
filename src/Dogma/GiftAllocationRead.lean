import Dogma.GiftAllocation




set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Repeat.GiftProposal.Partition
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReturnBeforeExpense (back)
open ReturnBeforeExpense.SurplusMap

structure Line where
  source : EventId
  debtor : Person
  creditor : Person
  filed : Nat
  range : Span
  deriving Repr, DecidableEq

def quote (h : Ground) (x : ReturnToDebtor.View) : Option Line :=
  match x.event.decision with
  | .due a k f _ =>
    (interval x.expense f (held h x.event.source) x.event.regained).map
      (Line.mk x.event.source a k f)
  | _ => none

theorem quote_iff (h x p) :
    quote h x=some p ↔ p.source=x.event.source ∧
      (∃ rest, x.event.decision=.due p.debtor p.creditor p.filed rest) ∧
      interval x.expense p.filed (held h x.event.source) x.event.regained=some p.range := by
  cases p with
  | mk j a k f s =>
    cases u : x.event.decision <;>
      simp [quote,u,Option.map_eq_some,and_assoc]
    constructor
    · rintro ⟨y,b,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl,b⟩
    rintro ⟨rfl,rfl,rfl,rfl,b⟩
    exact ⟨_,b,rfl,rfl,rfl,rfl,rfl⟩

def branches (c : Case) (h : Ground) : List (List (Option Line)) :=
  ((runs c).filter fun p => fitsGround h (p.2.result c.d)).map fun p =>
    (p.2.result c.d).items.map (quote h)

theorem branches_iff (c h xs) :
    xs ∈ branches c h ↔ ∃ z v, Run c z v ∧ Within h (v.result c.d) ∧
      (v.result c.d).items.map (quote h)=xs := by
  simp only [branches,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨z,v⟩,⟨m,b⟩,e⟩
    exact ⟨z,v,(runs_iff ..).mp m,(fitsGround_iff ..).mp b,e⟩
  rintro ⟨z,v,g,b,e⟩
  exact ⟨(z,v),⟨(runs_iff ..).mpr g,(fitsGround_iff ..).mpr b⟩,e⟩

variable {c : Case} {z : Integrated.Report} {v : Variant}
variable {x : ReturnToDebtor.View} {h : Ground} {p : Line}



def Possible (c : Case) (v : Variant) (h : Ground) (x : ReturnToDebtor.View)
    (p : Line) (r : Nat) :=
  p.source=x.event.source ∧
  (∃ l, Right c.d v x p.debtor p.creditor p.filed l) ∧
    Feasible x.expense p.filed (held h p.source) (back c.input.file p.source) r

theorem item_iff (g : Run c z v) (m : x ∈ (v.result c.d).items) :
    quote h x=some p ↔ Possible c v h x p p.range.low ∧
      Possible c v h x p p.range.high ∧
      ∀ r, Possible c v h x p r → p.range.low≤r ∧ r≤p.range.high := by
  have money := (g.money m).2.1
  rw [quote_iff,select_iff]
  simp only [Possible,← g.due_iff m]
  constructor
  · rintro ⟨j,d,l,u,all⟩
    rw [money] at l u all
    rw [j] at *
    exact ⟨⟨rfl,d,l⟩,⟨rfl,d,u⟩,fun r k => all r k.2.2⟩
  rintro ⟨⟨j,d,l⟩,⟨_,_,u⟩,all⟩
  refine ⟨j,d,?_⟩
  rw [money,←j]
  exact ⟨l,u,fun r k => all r ⟨j,d,k⟩⟩

theorem oldHigh (g : Run c z v) (m : x ∈ (v.result c.d).items) (a : quote h x=some p) :
    (net h x).event.decision=.due p.debtor p.creditor (back c.input.file p.source+p.range.high) p.range.high := by
  obtain ⟨j,⟨_,e⟩,i⟩ := (quote_iff ..).mp a
  rw [j,←(g.money m).2.1]
  have bound := (ends _ _ _ _ _ i).2.2.1
  simp only [net,e,Outcome.due.injEq]
  exact ⟨True.intro,True.intro,bound.symm,by omega⟩

theorem ifReceipt (g : Run c z v) (m : x ∈ (v.result c.d).items) (a : quote h x=some p)
    (mode : c.d.question.plan.trigger=.receipt1238) :
    p.range.low=p.range.high ∧ held h p.source+back c.input.file p.source+p.range.high=x.expense ∧
    p.filed=x.expense ∧ ReimbursementCost.expense c.input.file.book p.source=x.expense := by
  obtain ⟨j,⟨_,e⟩,i⟩ := (quote_iff ..).mp a
  obtain ⟨_,paid,s⟩ := g.receipt m ((g.due_iff m ..).mp e) mode
  rw [s] at i
  obtain ⟨l,u,_⟩ := ends _ _ _ _ _ i
  rw [allFiled] at l u
  rw [j,←(g.money m).2.1,←(g.money m).1]
  exact ⟨by omega,u,s,paid⟩

end Dogma.Repeat.GiftProposal.Partition
