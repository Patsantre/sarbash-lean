import Dogma.AssignmentGround



set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound
open Cession

def atBirth (x : Docket) (b : Moment) : Docket :=
  {x with f:={x.f with recordedBirth:=some b}}

theorem earlier (a b t : Moment) (r : a.through b=true) (s : b.earlier t=true) :
    a.earlier t=true := by
  simp only [Moment.through_iff,Moment.before_iff] at *
  omega

theorem le (a b t : Moment) (r : a.through b=true) (s : b.through t=true) :
    a.through t=true := by
  simp only [Moment.through_iff] at *
  omega

theorem opportunity (x a b u) (r : Moment.through a b=true)
    (h : Opportunity (atBirth x b) u) : Opportunity (atBirth x a) u := by
  obtain ⟨t,⟨e,g,m,d,f⟩,k,c⟩ := h
  exact ⟨t,⟨e,g,m,le a b t r d,f⟩,k,c⟩

theorem notice (x a b u) (r : Moment.through a b=true)
    (h : AtNotice (atBirth x b) u) : AtNotice (atBirth x a) u := by
  obtain ⟨g,d,o,m,k,p,s,t⟩ := h
  refine ⟨g,d,o,m,k,p,?_,?_⟩
  · cases e : x.view <;> simp only [SourceDate,atBirth,e] at s ⊢
    · exact ⟨s.1,s.2.1,opportunity x a b u r s.2.2⟩
    all_goals exact s
  · intro q
    rcases t q with j|⟨j,l⟩
    · exact .inl j
    · exact .inr ⟨j,earlier a b u r l⟩

theorem survey (x a b u y) (r : Moment.through a b=true)
    (h : Ready (atBirth x b) y u) : ∃ z, Ready (atBirth x a) z u := by
  have fit := (sameFile _ _ _ h).2
  have good : fitsDate (atBirth x a).f=true := le a b _ r fit
  rcases h with ⟨f,d⟩
  have e : Cut.boundary x.f.mail x.f.price.event.move x.instant=.received u := d
  simp [Window.survey,atBirth,e,guard] at f
  refine ⟨{(atBirth x a).f with freeBefore:=Window.free (Window.lo (atBirth x a).f) u x.bars.xs},?_,d⟩
  simp [Window.survey,good,guard,show Cut.boundary (atBirth x a).f.mail
    (atBirth x a).f.price.event.move (atBirth x a).instant=.received u from d]
  simp only [atBirth]
  simp_all

theorem hearing (f : Hearing.File) (a b t : Moment)
    (r : f.d.notice.what.received=some t) (v : a.through b=true)
    (k : b.through t=true) :
    Hearing.verdict {} {f with bornPassive:=a} t =
      Hearing.verdict {} {f with bornPassive:=b} t := by
  have agree : Hearing.threshold {} {f with bornPassive:=a} t =
      Hearing.threshold {} {f with bornPassive:=b} t := by
    funext flag
    have p (g : Hearing.File) : Hearing.point {} g t=t := rfl
    have same : Hearing.adjusted {} {f with bornPassive:=a}=
        Hearing.adjusted {} {f with bornPassive:=b} := rfl
    simp only [Hearing.threshold,r,Option.any,p,same,le a b t v k,k]
  unfold Hearing.verdict
  rw [agree]

theorem transfer (x a b n s z) (r : Moment.through a b=true)
    (bt : b.through (Docket.instant x)=true)
    (h : Permitted (atBirth x b) n s z) : Permitted (atBirth x a) n s z := by
  obtain ⟨f,u,p,c,k,e,g,j,l,m,o,w,t,d,v,q⟩ := h
  obtain ⟨y,yh⟩ := survey x a b u f r p
  refine ⟨y,u,yh,notice x a b u r c,k,e,g,j,l,m,o,w,t,d,?_,q⟩
  exact (hearing (original x.f s n) a b x.instant d r bt).trans v

theorem allDates (x b n s z) (bt : Moment.through b (Docket.instant x)=true) :
    act (atBirth x b) n=.ok (.ok (.posted s z)) ↔
      ∀ a : Moment, a.through b=true → Permitted (atBirth x a) n s z := by
  rw [authorized]
  exact ⟨fun h a r => transfer x a b n s z r bt h,fun h => h b (by simp [Moment.through])⟩

end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound
