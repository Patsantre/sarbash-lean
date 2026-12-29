import Dogma.SecondaryReviewAdmission
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


section Guard
variable {v i s q f ys u}

theorem ready (m : Admitted v i s q f ys u) :
    Ready v i s q f ∧ Coherent i f.book := by
  obtain ⟨h,e⟩ := (admitted_iff ..).mp m
  exact ⟨((found_iff ..).mp h).1,e⟩

theorem criterion (v i s q f ys u) :
    Admitted v i s q f ys u ↔
      Ready v i s q f ∧ full s=true ∧ Admissible s ys ∧
      PathOK v s q f.book (digest s.asOf ys) u.course ∧ Complete f.stamp f.book u.course ∧
      u.common=ways s q (digest s.asOf ys) u.course ∧
      (∃ π, PlanCheck.Compatible f.book.answer π ∧ PlanCheck.Across i.input f.book.answer π) := by
  simp only [admitted_iff,found_iff,and_assoc,Coherent]

theorem certified (v i s q r a ys u) :
    Admitted v i s q ⟨.certified,r,a⟩ ys u ↔
      Found v i s q ⟨.certified,r,a⟩ ys u := by
  rw [admitted_iff]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have e := ((found_iff ..).mp h).1
  apply (plan (primary e)).mp
  have p : r.passes strict=true := e.2.1.2
  have b : r.planIssues.isEmpty=true := by
    simp [Integrated.Report.passes,strict,Integrated.Report.hasPlan] at p
    exact p.1.1
  cases t : r.planIssues <;> simp [t,List.isEmpty] at b ⊢

theorem old (i s q r a ys xs) :
    (∃ ps, Admitted .shared i s q ⟨.certified,r,a⟩ ys ⟨xs,ps⟩) ↔
      ∃ k, Accepted i s q r a ys (packetAt i s q ys) k ∧ xs=k.course.map liftRow := by
  simp only [certified,unchanged]

theorem noReuseHere (m : Admitted v i s q f ys u)
    (x y : Cell) (a : x ∈ u.course) (b : y ∈ u.course) (p j : Model.Recourse)
    (hp : p ∈ x.history.actual.payments) (hj : j ∈ y.history.actual.payments) :
    (p.payment=j.payment → p=j ∧ x.history.e.claim.source=y.history.e.claim.source) ∧
    (q.unit=.together → p.path=j.path) := by
  obtain ⟨e,_,_,h,_⟩ := (criterion ..).mp m
  exact noReuse e.2.1 h x y a b p j hp hj

end Guard

structure Row where
  detail : Bases.Detail
  papers : List Integrated.Entry
  deriving DecidableEq, Repr

def pack (f : Frame) (s : Packet) (q : Question) (ys : List Rated) (x : Cell) : Row :=
  let y := detail s q (digest s.asOf ys) x
  ⟨y,writings f.book y.cost.id⟩

def present (f s q ys) (u : Finding) := (u.common,u.course.map (pack f s q ys))

def report (v i s q) :=
  ((study v i s q).2.map fun x =>
    (x.1.stamp,x.1.instruction,x.1.book.documents,x.2.map fun y =>
      y.map fun ts => ts.map fun e => (e.1,e.2.map fun fs => fs.map (present x.1 s q e.1))))

theorem everyPaper {v i s q f ys u} (m : Admitted v i s q f ys u) (x) (p : x ∈ (present f s q ys u).2) :
    (∀ d, d ∈ x.papers.map Integrated.Entry.document ↔
      d ∈ i.visibleDocs ∧ d.filing.source=x.detail.cost.id) ∧
    (∀ e ∈ x.papers, ValidForm f.book x.detail.cost.id e) := by
  have a := primary (ready m).1
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp p
  exact ⟨complete a _,fun _ h => formOf a h⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
