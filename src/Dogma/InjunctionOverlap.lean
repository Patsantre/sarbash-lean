import Dogma.InjunctionLedger




set_option autoImplicit false
namespace Dogma.Injury.Restraint.Decision.Incident.Crossing
inductive EvidenceOf where
  | onset | throughout
  deriving DecidableEq, Repr

def start (t : EvidenceOf) (x : Case) (s : Signal) :=
  match t with
  | .onset => s.first
  | .throughout => if s.first.earlier x.first then x.first else s.first

theorem began (x s u) :
    (start .throughout x s).through u=true ↔
    x.first.through u=true ∧ s.first.through u=true := by
  simp only [start]
  split <;> simp only [Moment.before_iff,Moment.through_iff] at * <;> omega

theorem overlapsAt (x s) :
    present x s (start .throughout x s)=true ↔ ∃ u, present x s u=true := by
  constructor
  · intro h
    exact ⟨_,h⟩
  · rintro ⟨u,h⟩
    simp only [present,Bool.and_eq_true] at h ⊢
    have le := (began x s u).mpr h.1.1
    have a : ∀ t : Moment, t.through t = true := by
      intro t
      simp [Moment.through_iff]
    have trans (t : Moment) (j : u.earlier t = true) :
        (start .throughout x s).earlier t = true := by
      simp only [Moment.before_iff,Moment.through_iff] at le j ⊢
      omega
    exact ⟨⟨(began ..).mp (a _),trans _ h.1.2⟩,trans _ h.2⟩

theorem zero (x s) (e : s.untilAt.through x.first=true) :
    present x s (start .throughout x s)=false := by
  rw [Bool.eq_false_iff]
  intro p
  obtain ⟨u,h⟩ := (overlapsAt ..).mp p
  simp only [present,Bool.and_eq_true,Moment.before_iff,Moment.through_iff] at *
  omega

def seenAct (t : EvidenceOf) (x : Case) (a : Sheet) : Redress.Incident :=
  ⟨a.signal.belongs,start t x a.signal,.forbidden⟩

def verified (t : EvidenceOf) (x : Case) (a : Sheet) :=
  let s := a.signal
  valid x s && concerns x s && present x s (start t x s) && s.occurred &&
    s.proved==.yes && s.known.through x.heard && a.loss.atTime.through a.known &&
    a.known.through x.heard && a.liability==.yes

def Facts (t : EvidenceOf) (x : Case) (a : Sheet) :=
  let s := a.signal
  valid x s=true ∧ x.title.conduct=.abstain ∧ s.belongs=x.title ∧
    x.title.answer=s.about ∧
    (match t with
     | .onset => present x s s.first=true
     | .throughout => ∃ u, present x s u=true) ∧
    s.occurred=true ∧ s.proved=.yes ∧ s.known.through x.heard=true ∧
    a.loss.atTime.through a.known=true ∧ a.known.through x.heard=true ∧ a.liability=.yes

theorem verified_iff (t x a) : verified t x a=true ↔ Facts t x a := by
  cases t
  · exact proof_iff x a
  · simp [verified,Facts,concerns,exact_request,overlapsAt,and_assoc]

theorem during (x a) :
    (seenAct .throughout x a).event.through a.loss.atTime=true ↔
    x.first.through a.loss.atTime=true ∧ a.signal.first.through a.loss.atTime=true :=
  began ..

def recover (t : EvidenceOf) (b : Book) (x : Case) (a : Sheet) : Option Account := do
  if indexed b a && verified t x a && Trace.ordered (b.paid.filter fun p => p.time.through x.filed) then
    let d ← Redress.consequence (seenAct t x a) x.filed a.loss true
    some (balance d x.filed (losses b x a))
  else none

def review (t : EvidenceOf) (b : Book) (r : Need) (x : Case) (p : Evidence) (a : Sheet) :=
  (action b r x p,recover t b x a)

theorem onset (b r x p a) : review .onset b r x p a=combined b r x p a := rfl

theorem original (b r x p a) (e : x.first.through a.signal.first=true) :
    review .throughout b r x p a=combined b r x p a := by
  have h : a.signal.first.earlier x.first=false := by
    rw [Bool.eq_false_iff]
    intro contrary
    simp only [Moment.before_iff,Moment.through_iff] at *
    omega
  simp only [review,combined,recover,collect,seenAct,act,verified,proof,start,h,
    Bool.false_eq_true,if_false]

end Dogma.Injury.Restraint.Decision.Incident.Crossing
