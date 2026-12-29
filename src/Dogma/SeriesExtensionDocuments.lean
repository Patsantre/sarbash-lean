import Dogma.SeriesExtensionHistory
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

open FilingReview

theorem sameBasis (q b z) (ok : Public.tryRepayment q b=.ok z) (x y)
    (old : Integrated.evaluate q.atDays.source strict=.ok x)
    (next : Integrated.evaluate (extend q.atDays.source b) strict=.ok y)
    (d : Document) (m : d ∈ q.atDays.source.documents) :
    let f := d.filing
    let i := q.atDays.source.input
    let j := (extend q.atDays.source b).input
    basis x.answer.principal f.source = basis y.answer.principal f.source ∧
    prior i f.source f.day f.order = prior j f.source f.day f.order := by
  obtain ⟨_,pool,h,_⟩ := positive _ _ _ ok
  let f := d.filing
  let i := q.atDays.source.input
  let j := (extend q.atDays.source b).input
  have r : FilingReview.run i [f]=.ok (FilingReview.audit i x.answer [f]) :=
    FilingReview.run_iff.mpr ⟨(Integrated.graph.mp old).1.primary,rfl⟩
  have s : FilingReview.run j [f]=.ok (FilingReview.audit j y.answer [f]) :=
    FilingReview.run_iff.mpr ⟨(Integrated.graph.mp next).1.primary,rfl⟩
  let u := FilingReview.row x.answer (FilingReview.payments i) (visibleFilings i.story.raw.asOf [f]) f
  obtain ⟨seen,later⟩ := h.2.2.2.1.2 d m
  have mem : u ∈ (FilingReview.audit i x.answer [f]).rows :=
    (mem_rows r).mpr ⟨List.mem_cons_self ..,seen,rfl,rfl,rfl⟩
  have post : ∀ e ∈ b.events, u.filing.day<e.day ∨
      u.filing.day=e.day ∧ u.filing.order<e.order := by
    intro e a
    obtain ⟨p,g,rfl⟩ := List.mem_map.mp a
    exact later p g
  have kept := persists r s mem rfl (rulesKept _ _ _ h pool) (tape _ _ _ ok)
    (oldMarks _ _ _ h) (newMarks _ _ _ h pool) (Nat.le_trans seen h.2.1) post
  obtain ⟨_,_,u1,u2,_⟩ := (mem_rows s).mp kept
  exact ⟨u1,u2⟩

def viewed (i : Integrated.Request) (r : Integrated.Report) (d : Document) : Integrated.Entry :=
  ⟨d.key,⟨d.filing,basis r.answer.principal d.filing.source,
    prior i.input d.filing.source d.filing.day d.filing.order,none⟩⟩

theorem asSeen (i r) (ok : Integrated.evaluate i strict=.ok r)
    (d) (mem : d ∈ i.visibleDocs) :
    entry r.ledger r.money i.visibleDocs d=viewed i r d := by
  obtain ⟨v,h⟩ := Integrated.graph.mp ok
  have docs : r.filingsOK=true := (Bool.and_eq_true ..).mp h |>.2
  have fits := (entry_iff v d).mpr (v.filings.mp docs d mem)
  obtain ⟨_,_,_,_,col,_⟩ := strict_iff.mp fits
  let a := entry r.ledger r.money i.visibleDocs d
  have previous : a.row.previous=prior i.input d.filing.source d.filing.day d.filing.order := by
    change preceding _ _ (fromSource _ r.money)=_
    rw [v.money]
    rfl
  have before : a.row.collision=none := col
  change Integrated.Entry.mk d.key
    ⟨d.filing,basis r.answer.principal d.filing.source,a.row.previous,a.row.collision⟩=_
  rw [previous,before]
  rfl

theorem sameDocuments (q b z) (ok : Public.tryRepayment q b=.ok z) (x y)
    (old : Integrated.evaluate q.atDays.source strict=.ok x)
    (next : Integrated.evaluate (extend q.atDays.source b) strict=.ok y) :
    y.documents=x.documents := by
  obtain ⟨_,_,h,_⟩ := positive _ _ _ ok
  let i := q.atDays.source
  let j := extend i b
  have record (d) (mem : d ∈ i.documents) :
      entry y.ledger y.money j.visibleDocs d=entry x.ledger x.money i.visibleDocs d := by
    have hi : d ∈ i.visibleDocs := (priorDocs _ _ _ h).1.symm ▸ mem
    have hj : d ∈ j.visibleDocs := (priorDocs _ _ _ h).2.symm ▸ mem
    rw [asSeen j y next d hj,asSeen i x old d hi]
    obtain ⟨a,m⟩ := sameBasis _ _ _ ok _ _ old next d mem
    unfold viewed
    dsimp [i,j]
    rw [a,m]
  have eq : j.visibleDocs=i.visibleDocs :=
    (priorDocs _ _ _ h).2.trans (priorDocs _ _ _ h).1.symm
  have same (ds : List Document) (members : ∀ d ∈ ds, d ∈ i.documents) :
      ds.map (entry y.ledger y.money j.visibleDocs)=ds.map (entry x.ledger x.money i.visibleDocs) := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map,List.map,record d (members _ (List.mem_cons_self ..)),
        ih (fun a m => members _ (List.mem_cons_of_mem d m))]
  rw [(Integrated.graph.mp next).1.docs,(Integrated.graph.mp old).1.docs]
  exact (same _ (fun d m => (List.mem_filter.mp m).1)).trans
    (congrArg (List.map (entry x.ledger x.money i.visibleDocs)) eq)

theorem unchanged (q b z) (ok : Public.tryRepayment q b=.ok z) :
    ∃ x y, Integrated.evaluate q.atDays.source strict=.ok x ∧
      Integrated.evaluate (extend q.atDays.source b) strict=.ok y ∧
      y.history=x.history++b.events ∧ y.ledger.posted=x.ledger.posted ∧
      y.documents=x.documents ∧
      ∀ r ∈ x.history, ∀ e ∈ b.events, before r e=true ∧ e.id≠r.id := by
  obtain ⟨x,y,old,next⟩ := runs _ _ _ ok
  obtain ⟨hist,prev,_,apart⟩ := strictHistory _ _ _ ok _ _ old next
  exact ⟨x,y,old,next,hist,prev,sameDocuments _ _ _ ok _ _ old next,apart⟩

end Dogma.Repeat.Slice.Resolution.Next
