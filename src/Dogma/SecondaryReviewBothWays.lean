import Dogma.SecondaryReviewScreen
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


def Published (v i s q d a ds ys proposal) :=
  ∃ ts fs, report v i s q=some (d,a,ds,.ok (.ok ts)) ∧
    (ys,.ok fs) ∈ ts ∧ proposal ∈ fs

theorem visible_iff (v i s q d a ds ys proposal) :
    Published v i s q d a ds ys proposal ↔
      ∃ r u, Admitted v i s q ⟨d,r,a⟩ ys u ∧
        r.documents=ds ∧ present ⟨d,r,a⟩ s q ys u=proposal := by
  constructor
  · rintro ⟨ts,fs,w,m,y⟩
    cases e : (study v i s q).2 with
    | none => simp [report,e] at w
    | some t =>
      rcases t with ⟨⟨d',r,a'⟩,k⟩
      cases k with
      | error => simp [report,e,Except.map] at w
      | ok l =>
        cases l with
        | error => simp [report,e,Except.map] at w
        | ok xs =>
          simp only [report,e,Option.map,Except.map,Option.some.injEq,Prod.mk.injEq,
            Except.ok.injEq] at w
          obtain ⟨rfl,rfl,rfl,rfl⟩ := w
          obtain ⟨⟨t,o⟩,j,g⟩ := List.mem_map.mp m
          obtain ⟨rfl,h⟩ := Prod.mk.inj g
          cases o with
          | error => contradiction
          | ok rs =>
            cases Except.ok.inj h
            obtain ⟨u,b,c⟩ := List.mem_map.mp y
            exact ⟨r,u,⟨xs,rs,e,j,b⟩,rfl,c⟩
  · rintro ⟨r,u,⟨xs,rs,e,m,j⟩,rfl,rfl⟩
    let f : Frame := ⟨d,r,a⟩
    refine ⟨xs.map (fun y => (y.1,y.2.map fun us => us.map (present f s q y.1))),
      rs.map (present f s q ys),by rw [report,e];rfl,?_,List.mem_map.mpr ⟨u,j,rfl⟩⟩
    exact List.mem_map.mpr ⟨(ys,.ok rs),m,rfl⟩

theorem publishedPapers {v i s q d a ds ys proposal} (h : Published v i s q d a ds ys proposal) :
    ds.map Integrated.Entry.document=i.visibleDocs ∧
    ∀ x ∈ proposal.2, ∀ t, t ∈ x.papers.map Integrated.Entry.document ↔
      t ∈ i.visibleDocs ∧ t.filing.source=x.detail.cost.id := by
  obtain ⟨r,u,m,rfl,rfl⟩ := (visible_iff ..).mp h
  exact ⟨papers (primary (ready m).1),fun x e => (everyPaper m x e).1⟩

theorem blocked {v i s q f errs} (bad : (study v i s q).2=some (f,.error errs)) :
    (∀ e, e ∈ errs ↔ PlanCheck.Unconfirmed f.book.answer e) ∧
    (¬ Coherent i f.book) ∧ ∀ g ys u, ¬ Admitted v i s q g ys u := by
  obtain ⟨h,p,rfl⟩ := (failure ..).mp bad
  refine ⟨eachIssue (primary h),p,?_⟩
  rintro g ys u ⟨ts,fs,w,_⟩
  rw [bad] at w
  cases w

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
