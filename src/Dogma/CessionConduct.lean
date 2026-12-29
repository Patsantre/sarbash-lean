import Dogma.CessionClassification



set_option autoImplicit false
namespace Dogma.Cession.Warranty.Behaviour

structure Risk where
  move : Move
  objection : Key
  action : Key
  deriving DecidableEq, Repr

structure EvidenceOfAction where
  id : Key
  deal : Deal
  key : Key
  actor : Person
  debtor : Person
  action : Key
  time : Moment
  established : Moment
  deriving DecidableEq, Repr

def applies (m : Move) (r : Risk) (x : EvidenceOfAction) (cut seen : Moment) :=
  r.move==m && x.id != m.id && x.deal==m.deal && x.key==m.key &&
    x.action==r.action && x.actor==m.old && x.debtor==m.debtor &&
    m.date.through cut && cut.through seen && x.time.through cut &&
    x.time.through x.established && x.established.through seen

def possible (m : Move) (r : Risk) (xs : List EvidenceOfAction) (cut seen : Moment) :=
  xs.filter fun x => applies m r x cut seen

theorem evidence (m r xs cut seen x) :
    x∈possible m r xs cut seen ↔ x∈xs ∧ r.move=m ∧ x.id≠m.id ∧ x.deal=m.deal ∧
      x.key=m.key ∧ x.action=r.action ∧ x.actor=m.old ∧ x.debtor=m.debtor ∧
      m.date.through cut=true ∧ cut.through seen=true ∧ x.time.through cut=true ∧
      x.time.through x.established=true ∧ x.established.through seen=true := by
  simp [possible,List.mem_filter,applies,and_assoc]

theorem further (m r xs cut seen x) (h : x∈possible m r xs cut seen) (c s : Moment)
    (a : cut.through c=true) (b : seen.through s=true) (d : c.through s=true) :
    x∈possible m r xs c s := by
  obtain ⟨i,e,f,g,j,k,l,n,w,_,p,q,u⟩ := (evidence ..).mp h
  refine (evidence ..).mpr ⟨i,e,f,g,j,k,l,n,?_,d,?_,q,?_⟩ <;>
    simp only [Moment.through_iff] at * <;> omega

def finding (m : Move) (r : Risk) (x : EvidenceOfAction) : Finding :=
  ⟨x.deal,x.key,x.actor,x.time.day,x.established.day,.objection r.objection,true,true,m⟩

theorem appearsAs {m r xs cut seen x} (h : x∈possible m r xs cut seen) :
    Concern.objection r.objection ∈
      defects m ((possible m r xs cut seen).map (finding m r)) cut.day seen.day [] false := by
  obtain ⟨_,_,_,a,b,_,d,_,_,_,i,j,k⟩ := (evidence ..).mp h
  apply (appears ..).mpr
  refine ⟨_,List.mem_map.mpr ⟨x,h,rfl⟩,?_,rfl,rfl⟩
  simp only [Moment.through_iff] at i j k
  simp [finding,reaches,a,b,d,inTime,matched]
  omega

theorem noForecast (m r xs) (cut seen : Moment) (x : EvidenceOfAction) (h : cut.earlier x.time=true) :
    x∉possible m r xs cut seen := by
  intro v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e,_⟩ := (evidence ..).mp v
  rw [Moment.through_iff] at e
  rw [Moment.before_iff] at h
  omega

end Dogma.Cession.Warranty.Behaviour
