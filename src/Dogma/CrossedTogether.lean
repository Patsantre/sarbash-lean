import Dogma.CrossedDemand
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5600000
namespace Dogma.Repeat.Crossed
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open GiftProposal.Partition (Line interval quote)
open ReturnBeforeExpense.PaperTotal (unit enabled visible indexed onSource)
open ReturnBeforeExpense (Version table)

open GiftProposal.Partition (Feasible)
variable {d : Dossier} {w : Version} {ds : List Split} {z : Integrated.Report}



theorem sameSize {a f p n u} (e : info d w a=info d w f)
    (i : allowed d w a p n) (j : allowed d w f p u) : n=u := by
  rcases i with ⟨v,_,_,rfl⟩|⟨v,_,x,_,t,_,rfl⟩ <;>
    rcases j with ⟨b,_,_,rfl⟩|⟨b,_,y,_,s,_,rfl⟩
  · rw [e]
  · rw [v] at b;contradiction
  · rw [v] at b;contradiction
  · have q : x=y := by simpa using t.symm.trans s
    rw [q]

theorem oneBand (g : Record d z w) (c : Complete d (table d w) ds) {b u}
    (l : some b ∈ lines d ds w) (r : some u ∈ lines d ds w)
    (same : b.source=u.source) : b=u := by
  obtain ⟨a,h,p,i,s,x⟩ := (line_iff ..).mp l
  obtain ⟨f,k,q,j,t,y⟩ := (line_iff ..).mp r
  have eq := x.2.1.symm.trans (same.trans y.2.1)
  have e : info d w a=info d w f := by
    have ca := (g.acts.1 _ (Record.inTable a h)).2.1
    have cb := (g.acts.1 _ (Record.inTable f k)).2.1
    rw [eq,cb] at ca
    simpa using ca.symm
  have pq : p=q := oneSplit _ _ _ c _ _ i j (s.trans (eq.trans t.symm))
  subst q
  have n := sameSize e x.1 y.1
  obtain ⟨_,A,B,C,U⟩ := x
  obtain ⟨_,F,G,H,Y⟩ := y
  rw [← GiftProposal.Partition.select_iff,e,n] at U
  rw [← GiftProposal.Partition.select_iff] at Y
  have ranges := Option.some.inj (U.symm.trans Y)
  have debtors := B.trans ((congrArg ReturnToDebtor.View.debtor e).trans G.symm)
  have creditors := C.trans ((congrArg ReturnToDebtor.View.creditor e).trans H.symm)
  cases b;cases u;simp_all only [GiftProposal.Partition.Line.mk.injEq]

def select (m : Test) (j : Nat) : List (Option Band) → Nat
  | [] => 0
  | none::xs => select m j xs
  | some b::xs => if b.source=j then cap b m else select m j xs

theorem selected (xs : List (Option Band)) (m : Test) (b : Band) (i : some b ∈ xs)
    (u : ∀ a, some a ∈ xs → a.source=b.source → a=b) :
    select m b.source xs=cap b m := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | none =>
      exact ih ((List.mem_cons.mp i).resolve_left (by simp))
        (fun a h => u a (List.mem_cons_of_mem _ h))
    | some a =>
      rw [select]
      split
      · next h => rw [u a (List.mem_cons_self ..) h]
      · next h =>
        apply ih _ (fun p r => u p (List.mem_cons_of_mem _ r))
        exact (List.mem_cons.mp i).resolve_left fun q => h (congrArg GiftProposal.Partition.Line.source (Option.some.inj q.symm))

theorem onePlan (g : Record d z w) (c : Complete d (table d w) ds) (m : Test) :
    ∃ assignment : EventId → Nat,
      (∀ b, some b ∈ lines d ds w → assignment b.source=cap b m) ∧
      ∀ a ∈ w.plan.course, ∀ p ∈ ds, p.source=Series.origin a →
        ∀ b, Supports d w a p b →
          let x := info d w a
          Feasible x.expense b.filed p.lawful x.event.regained (assignment p.source) := by
  let fn j := select m j (lines d ds w)
  have eq (b) (k : some b ∈ lines d ds w) : fn b.source=cap b m :=
    selected _ m b k (fun _ t => oneBand g c t k)
  refine ⟨fn,eq,?_⟩
  intro a h p l r b t
  have x : p.source=b.source := r.trans t.2.1.symm
  rw [x,eq b ((line_iff ..).mpr ⟨a,h,p,l,r,t⟩)]
  obtain ⟨_,_,_,_,lo,hi,_⟩ := t
  cases m
  · exact hi
  · exact lo

theorem withOnePaymentRule (g : Record d z w) (c : Complete d (table d w) ds)
    {ps m} (ok : Admissible d ds w ps m) :
    ∃ assignment : EventId → Nat,
      (∀ b, some b ∈ lines d ds w → assignment b.source=cap b m) ∧
      ∀ p ∈ ps, Inbox.Only.total p.origin ps ≤ assignment p.origin := by
  obtain ⟨f,e,_⟩ := onePlan g c m
  refine ⟨f,e,?_⟩
  intro p j
  obtain ⟨_,_,b,t,o,_,_,bound⟩ := ok.2 p j
  exact Nat.le_trans bound (Nat.le_of_eq ((e b t).symm.trans (congrArg f o)))

end Dogma.Repeat.Crossed
