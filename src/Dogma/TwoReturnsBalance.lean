import Dogma.TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Dogma.Repeat.ReturnBeforeExpense.TwoReturns
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense title)
open Inbox.Bases

variable {d : Dossier} {ns : List Note} {z : Integrated.Report} {w : Version} {x : Item}

theorem base (h : Accepted d ns z w) :
    Ready .separate (main d) d.packet d.question ⟨.certified,z,w.duty⟩ := by
  obtain ⟨⟨a,b,c,j,k,l⟩,_⟩ := (Inbox.accepted_iff ..).mp h.2.1
  exact ⟨a,⟨b,c⟩,j,k,l⟩

theorem firstAccount (h : Accepted d ns z w) :
    Separate.cash (main d) d.question.discharge .refund +
      Separate.remainder (main d) z d.question.discharge =
      capacity z.answer.principal d.question.discharge :=
  Separate.identity (base h).2.1 _

theorem ownDetails (h : Accepted d ns z w) (m : Model.Recourse) (i : m∈priorMarks d) :
    let a := w.duty.duty
    let b := z.answer.principal
    m.source=d.question.discharge ∧ m.path=.refund ∧
      (main d).input.story.rules.reimbursements.filter (fun n => n.payment==m.payment)=[m] ∧
      ∃ k n e c, e ∈ returns (main d).input ∧ e.id=m.payment ∧
      a.paid.fact=.paid a.debtor b.book.terms.creditor a.debtor k ∧
      before a.paid e=true ∧ e.fact=.paid c.debtor c.holder a.debtor n ∧
      candidate b d.question.discharge .refund=.ok c ∧
      (main d).input.evidence.status a.paid .refund=.supported := by
  have r := (h.2.2.1 m i).1
  exact ⟨r.1,r.2.1,Separate.uniqueMark (f:=⟨.certified,z,w.duty⟩) r,
    Separate.authorized (base h) r⟩

theorem notTwice (h : Accepted d ns z w) (m : Model.Recourse) (i : m∈priorMarks d) :
    (∀ r∈d.prior.payouts, r.source≠m.source ∧ r.id≠m.payment) ∧
    (∀ r∈d.book.rows, r.wire.source≠m.source ∧ r.wire.id≠m.payment) ∧
    (∀ y∈(settled d w).items, y.event.source≠m.source) ∧ back d m.source=0 := by
  obtain ⟨_,q,_,c,g⟩ := h.2.2.1 m i
  refine ⟨c,g,?_,?_⟩
  · intro y k
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp k
    exact q a j
  · have zero (xs : List Cash) (v : ∀ r∈xs, r.source≠m.source ∧ r.id≠m.payment) :
        total m.source xs=0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have e := (v x (by simp)).1
        have a := ih (fun r k => v r (List.mem_cons_of_mem _ k))
        simp [total,ReimbursementCost.countBy,e] at a ⊢
        exact a
    exact zero _ c

theorem fullPlan (h : Accepted d ns z w) :
    ∃ π, PlanCheck.Compatible z.answer π ∧ PlanCheck.Across (main d).input z.answer π ∧
      w.plan.course≠[] ∧
      (settled d w).items.map (fun a => a.event.source)=Series.sources z w.duty.duty ∧
      ∀ a ∈ w.plan.course, ∀ b ∈ w.plan.course, Series.origin a≠Series.origin b →
        ∀ m ∈ a.history.actual.payments, ∀ n ∈ b.history.actual.payments,
          m.payment≠n.payment ∧ (d.question.unit=.together → m.path=n.path) := by
  obtain ⟨π,_,_,k,l,_,_,_,ne,v,y,_⟩ := Inbox.sameBook h.2.1
  refine ⟨π,k,l,ne,?_,fun _ i _ j p _ a _ b => Inbox.onceOnly h.2.1 i j p a b⟩
  simp only [settled,table,Inbox.display,List.map_map]
  exact v.trans y

theorem payment (h : Accepted d ns z w) (m : x ∈ (table d w).items) :
    ReimbursementCost.Aligned (basis d) (table d w) x ∧ x.event.regained=0 ∧
    x.event.received=expense d.book x.event.source := by
  have p := h.2.2.2.1.2.2.2.1 _ m
  have eq := (ReimbursementCost.equal_iff h.1.1 x.event.source).mpr (fun r j _ => h.1.2.1 r j)
  have ⟨_,_,_,_,_,_,e,_,b⟩ := p
  exact ⟨p,b,e.trans eq.symm⟩

open ReturnToDebtor (claim arose)

theorem due (h : Accepted d ns z w) (m : x ∈ (settled d w).items) (a c n r) :
    x.event.decision=.due a c n r ↔ claim x d.question.plan.trigger a c n r := by
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨ts,l,g⟩ := (Inbox.graph (main d) d.packet d.question w.duty (table d w)).mpr
    ⟨z,_,_,_,h.2.1,rfl⟩
  rw [adjust d y (payment h j).2.1,←Inbox.debtor_iff l g j]
  have lim := h.2.2.2.2.2 y j
  cases v : y.event.decision <;> simp [post,v] <;> try exact Iff.rfl
  rename_i a' c' n' u
  have le : back d y.event.source≤u := by
    rcases lim with b|⟨_,_,_,_,t,k⟩
    · rw [b]; exact Nat.zero_le _
    · rw [v] at t; cases t; exact k
  have e : u-back d y.event.source=r ↔ u=back d y.event.source+r := by omega
  simp only [e,iff_self,implies_true]

theorem bothAccounts (h : Accepted d ns z w) (m : x ∈ (settled d w).items)
    {a c n r} (yes : x.event.decision=.due a c n r) :
    Separate.cash (main d) d.question.discharge .refund +
      Separate.remainder (main d) z d.question.discharge =
      capacity z.answer.principal d.question.discharge ∧
    a=d.terms.original ∧ c=d.terms.creditor ∧ back d x.event.source+r=n ∧
    n≤x.expense ∧ expense d.book x.event.source+(account d x).suretyLeft=x.expense ∧
    (d.question.plan.trigger=.receipt1238 ∨ d.question.plan.trigger=.proportional ∨
     d.question.plan.trigger=.fullReceipt → n≤expense d.book x.event.source) := by
  have g := (due h m ..).mp yes
  obtain ⟨bal,le,_,deb,cr⟩ := Inbox.Only.cap _ _ _ _ _ _ g
  have bound := g.2.2.2.2.1
  have time := g.2.2.2.2.2.1
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨_,_,u,v,_,_,aa,bb,_⟩,_,eq⟩ := payment h j
  have amount : (post d y).event.paid=expense d.book (post d y).event.source :=
    (bb.trans aa.symm).trans eq
  refine ⟨firstAccount h,deb.trans u,cr.trans v,bal,le,?_,?_⟩
  · rw [←amount]; exact Nat.add_sub_of_le bound
  · have received : (post d y).event.received=expense d.book (post d y).event.source := eq
    rw [←received]; rintro (j|j|j) <;> rw [j,arose] at time <;> omega

end Dogma.Repeat.ReturnBeforeExpense.TwoReturns
