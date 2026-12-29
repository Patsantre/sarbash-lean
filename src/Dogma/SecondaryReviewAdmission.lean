import Dogma.SecondaryReviewWriting
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)






abbrev Verdict := Except (List PlanCheck.Issue) (Except Fault Hearings)

def consider (f : Frame) (t : Except Fault Hearings) : Verdict :=
  if f.book.planIssues.isEmpty then .ok t else .error f.book.planIssues

def study (v : Reading) (i : Integrated.Request) (s : Packet) (q : Question) :=
  let c := check v i s q
  (c.original,c.reviewed.map (fun y => (y.1,consider y.1 y.2)))

def Admitted (v i s q f ys u) :=
  ∃ ts fs, (study v i s q).2=some (f,.ok (.ok ts)) ∧ (ys,.ok fs) ∈ ts ∧ u ∈ fs

private theorem map_option {A B : Type} {a : Option A} {x : B} {f : A → B} :
    a.map f=some x ↔ ∃ u, a=some u ∧ f u=x := by
  cases a <;> simp

theorem precheck (v i s q f r) :
    (study v i s q).2=some (f,r) ↔
    Ready v i s q f ∧ r=consider f (allMenus v f s q) := by
  simp only [study,check,Option.map_map,map_option,
    Function.comp_apply,Prod.mk.injEq,frame_iff]
  constructor
  · rintro ⟨a,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,h,rfl,rfl⟩

theorem prior (v i s q) : (study v i s q).1=Integrated.evaluate i strict := rfl

theorem failure (v i s q f problems) :
    (study v i s q).2=some (f,.error problems) ↔
      Ready v i s q f ∧ ¬ Coherent i f.book ∧ problems=f.book.planIssues := by
  rw [precheck]
  have fail (e : Ready v i s q f) :
      ¬Coherent i f.book ↔ f.book.planIssues≠[] := not_congr (plan (primary e)).symm
  constructor
  · rintro ⟨g,w⟩
    refine ⟨g,?_⟩
    rw [fail g]
    cases e : f.book.planIssues <;> simp [consider,e,List.isEmpty] at w ⊢
    exact w
  · rintro ⟨g,d,rfl⟩
    refine ⟨g,?_⟩
    have no := (fail g).mp d
    cases e : f.book.planIssues with
    | nil => exact False.elim (no e)
    | cons _ _ => simp [consider,e,List.isEmpty]

theorem pass (v i s q f t) :
    (study v i s q).2=some (f,.ok t) ↔
      (check v i s q).reviewed=some (f,t) ∧ Coherent i f.book := by
  have orig : (check v i s q).reviewed=some (f,t) ↔
      Ready v i s q f ∧ allMenus v f s q=t := by
    simp only [check,map_option,Prod.mk.injEq,frame_iff]
    constructor
    · rintro ⟨a,h,rfl,g⟩;exact ⟨h,g⟩
    · rintro ⟨h,rfl⟩;exact ⟨_,h,rfl,rfl⟩
  rw [precheck,orig]
  constructor
  · rintro ⟨g,w⟩
    have j := plan (primary g)
    rw [←j]
    cases e : f.book.planIssues <;> simp [consider,e,List.isEmpty] at w ⊢
    exact ⟨g,w.symm⟩
  · rintro ⟨⟨g,rfl⟩,a⟩
    exact ⟨g,by simp [consider,(plan (primary g)).mpr a,List.isEmpty]⟩

theorem admitted_iff (v i s q f ys u) :
    Admitted v i s q f ys u ↔ Found v i s q f ys u ∧ Coherent i f.book := by
  constructor
  · rintro ⟨ts,fs,e,a,b⟩
    exact ⟨⟨ts,fs,((pass ..).mp e).1,a,b⟩,((pass ..).mp e).2⟩
  · rintro ⟨⟨ts,fs,e,a,b⟩,h⟩
    exact ⟨ts,fs,(pass ..).mpr ⟨e,h⟩,a,b⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
