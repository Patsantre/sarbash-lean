import Dogma.ImmediateSeries
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {b : Hearing} {k : Series.Version} {a : Series.Entry}

theorem determination (h : Admitted i s q u b k) (x : a ∈ k.course) :
    Extends a.history.e.file a.row.facts ∧
    MayClaim q.plan.notice a.row.facts a.row.rights ∧
    Grant s q b.letter a.row.rights (Hearing.rights s q b a) ∧
    assess a.history q.plan (Hearing.rights s q b a)=a.row.result ∧
    a.row.result≠.incompatible := by
  obtain ⟨c,rule⟩ := consistent h
  obtain ⟨_,w,rights,_⟩ := Series.memberValid _ _ c a x
  exact ⟨w,rights,(narrow_iff ..).mp rfl,rule a x⟩

theorem due_iff (h : Admitted i s q u b k) (x : a ∈ k.course) (d c n r) :
    a.row.result=.due d c n r ↔
      Supported a.history q.plan (Hearing.rights s q b a) d c n r := by
  rw [← (determination h x).2.2.2.1,Common.assess_iff]

theorem payment (h : Admitted i s q u b k) (x : a ∈ k.course)
    {d c n r} (g : a.row.result=.due d c n r) :
    (Hearing.rights s q b a).regress=true ∧
    (Hearing.rights s q b a).refund=true ∧
    a.history.cash.fromCreditor=0 ∧ a.history.file.received=a.history.actual.paid ∧
    a.history.actual.paid≤a.history.e.claim.limit ∧ a.history.returned+r=n ∧
    (q.basis≠.atExpense → Missed s b.letter q.plan.notice.trigger) := by
  obtain ⟨_,mc,grant,_⟩ := determination h x
  have check := (due_iff h x _ _ _ _).mp g
  have rights := check.2.2.1
  obtain ⟨reg,f⟩ := grant.2.mp rights
  have ref := grant.1.mpr ⟨mc.1.mpr (mc.2.mp reg).1,by
    rcases f with z|z
    · exact Or.inl (by simp [z])
    exact Or.inr z⟩
  obtain ⟨_,paid,_,alt,_,_,_,_,remain⟩ := check
  have both : a.history.cash.fromCreditor=0 ∧ a.history.cash.fromDebtor=a.history.actual.paid ∧
      a.history.actual.paid≤a.history.e.claim.limit := by
    rcases alt with y | ⟨_,y,_⟩ | ⟨_,_,m,_,upper,y⟩
    · simp [y] at paid ⊢
      exact ⟨paid,paid ▸ Nat.zero_le _⟩
    · simp at y
    · simp [y] at paid ⊢
      exact ⟨paid,paid ▸ upper⟩
  exact ⟨rights,ref,both.1,both.2.1,both.2.2,remain,fun k => f.resolve_left k⟩

theorem byReceipt (h : Admitted i s q u b k) (x : a ∈ k.course)
    (v : q.plan.trigger=.receipt1238) {d c n r} (g : a.row.result=.due d c n r) :
    0<a.history.actual.paid ∧ a.history.actual.paid=a.history.e.claim.limit ∧
    a.history.returned+r=a.history.actual.paid := by
  have fact := ((due_iff h x _ _ _ _).mp g).2.2.2.2.2.1
  rw [v] at fact
  obtain ⟨amount,pos,total⟩ := fact
  obtain ⟨_,_,_,paid,_,rest,_⟩ := payment h x g
  exact ⟨paid ▸ pos,paid ▸ total,rest.trans (amount.trans (total.symm.trans paid))⟩

theorem byForm (h : Admitted i s q u b k) (x : a ∈ k.course)
    (v : q.plan.trigger=.filing1239) {d c n r} (g : a.row.result=.due d c n r) :
    a.history.e.act=.yes ∧ n=a.history.e.claim.limit ∧
      ∃ row ∈ a.history.file.documents, row.valid .checkBalance=true ∧ row.filing.amount=n := by
  obtain ⟨_,_,_,_,submitted,when_,_⟩ := (due_iff h x _ _ _ _).mp g
  rw [v] at when_
  obtain ⟨amount,row,p,y,z⟩ := when_
  exact ⟨submitted v,amount,row,p,y,z.trans amount.symm⟩

theorem onlyProposed (h : Admitted i s q u b k) (x : a ∈ k.course)
    (v : q.plan.election=.paymentsOnly) (none : a.history.actual.payments=[]) :
    ¬ ∃ d c n r, a.row.result=.due d c n r := by
  rintro ⟨d,c,n,r,g⟩
  have p := ((due_iff h x _ _ _ _).mp g).1
  simp [Common.History.pick,v,none,List.isEmpty] at p

end Dogma.Repeat.Immediate.SeriesLink
