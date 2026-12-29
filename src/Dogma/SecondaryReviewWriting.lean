import Dogma.SecondaryReviewObstacle
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


variable {i : Integrated.Request} {r : Integrated.Report}



def writings (r : Integrated.Report) (source : EventId) :=
  r.documents.filter fun e => e.row.filing.source==source

theorem papers (a : Primary i r) :
    r.documents.map Integrated.Entry.document=i.visibleDocs := by
  rw [a.papers,List.map_map]
  exact List.map_id _

theorem original (a : Primary i r) (e : Integrated.Entry) :
    e ∈ r.documents ↔ e.document ∈ i.visibleDocs ∧
      e=Integrated.entry r.ledger r.money i.visibleDocs e.document := by
  rw [a.papers,List.mem_map]
  constructor
  · rintro ⟨d,m,rfl⟩
    exact ⟨m,rfl⟩
  · rintro ⟨m,eq⟩
    exact ⟨e.document,m,eq.symm⟩

theorem kept (a : Primary i r) (j : EventId) (x : Integrated.Entry) :
    x ∈ writings r j ↔ x.document ∈ i.visibleDocs ∧ x.row.filing.source=j ∧
      x=Integrated.entry r.ledger r.money i.visibleDocs x.document := by
  simp only [writings,List.mem_filter,original a,beq_iff_eq]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem complete (a : Primary i r) (j : EventId) (d : Integrated.Document) :
    d ∈ (writings r j).map Integrated.Entry.document ↔
      d ∈ i.visibleDocs ∧ d.filing.source=j := by
  simp only [List.mem_map,kept a]
  constructor
  · rintro ⟨x,⟨e,p,_⟩,rfl⟩
    exact ⟨e,p⟩
  · rintro ⟨e,p⟩
    exact ⟨Integrated.entry r.ledger r.money i.visibleDocs d,⟨e,p,rfl⟩,rfl⟩

def ValidForm (r : Integrated.Report) (j : EventId) (x : Integrated.Entry) :=
  let d := x.row.filing
  ∃ l c, r.answer.principal.book.lookup j=some l ∧
    candidate r.answer.principal j .repeatRegress=.ok c ∧
    d.source=j ∧ j=c.source ∧ d.byWhom=c.holder ∧ d.against=c.debtor ∧
    (l.event.day<d.day ∨ l.event.day=d.day ∧ l.event.order<d.order) ∧
    d.amount>0 ∧ x.row.collision=none ∧ x.row.spent+d.amount≤c.limit

theorem formOf (a : Primary i r) {e j} (h : e ∈ writings r j) : ValidForm r j e := by
  obtain ⟨m,w⟩ := List.mem_filter.mp h
  have z : e.row.filing.source=j := (beq_iff_eq _ _).mp w
  obtain ⟨evt,c,o,g,clear,budget⟩ := FilingReview.strict_iff.mp (a.valid e m)
  have source : e.row.origin=FilingReview.basis r.answer.principal j := by
    rw [←z,((original a e).mp m).2]
    rfl
  obtain ⟨l,pay,rfl,check⟩ := FilingReview.basis_iff.mp (source.symm.trans o)
  simp only [Filing.valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨k,b⟩,who⟩,time⟩,pos⟩,_⟩ := g
  exact ⟨l,c,pay,check,z,z.symm.trans k,b,who,time,pos,clear,budget⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
