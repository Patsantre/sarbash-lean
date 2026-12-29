import Dogma.InjunctionOrder
set_option autoImplicit false
namespace Dogma.Injury.Restraint.Decision
open Again (Episode Suit Recovery)

def titleOf (x : Suit) : Case :=
  ⟨duty x.terms,x.terms.start,x.terms.stop,x.terms.compatible,x.asked,x.filed,x.heard⟩

def ofLot (x : Suit) (e : Episode) : Signal :=
  ⟨e.id,e.dutyAt,(duty x.terms).answer,e.lot.start,e.lot.stop,e.lot.known,e.lot.established,
    actual x.terms e.lot,dangerOf x.terms e.lot⟩

def filed (v : Rule) (x : Suit) (e : Episode) :=
  Many.distinct (x.events.map Episode.id) && decide (e ∈ x.events) &&
  candidate v x.terms e.lot

theorem connection (v x e) : filed v x e=true ∧ wants (titleOf x) (ofLot x e)=.yes ↔
    e ∈ Again.reasons v .present x := by
  simp only [Again.why,Again.now,led,request,ground,valid,ofLot,titleOf,present,filed,
             Bool.and_eq_true,Many.distinct_iff,decide_eq_true_eq,clock,here]
  simp only [duty,or_false,false_and,show Again.Reading.present≠Again.Reading.history by decide,eq_self_iff_true,true_and]
  constructor
  · rintro ⟨⟨⟨d,i⟩,c⟩,a,⟨⟨⟨⟨f,b⟩,m⟩,w⟩,t⟩,k,⟨⟨⟨g,y⟩,u⟩,l⟩,p,z⟩
    exact ⟨d,f,g,u,p,a.symm,i,k,⟨⟨⟨⟨f,b⟩,m⟩,w⟩,t⟩,c,⟨⟨⟨g,y⟩,u⟩,l⟩,p,z⟩
  · rintro ⟨d,_,_,_,_,a,i,k,t,c,m,p,z⟩
    exact ⟨⟨⟨d,i⟩,c⟩,a.symm,t,k,m,p,z⟩

def joint (v : Rule) (r : Need) (p : Evidence) (x : Suit) (e : Episode) (m : Recovery) :=
  (if filed v x e then decision r (titleOf x) (ofLot x e) p else none,
   Again.collect v x m)

theorem issue (v r p x e m a) : (joint v r p x e m).1=some a ↔
    e ∈ Again.reasons v .present x ∧ p=.yes ∧
    (r=.atFiling ∨ here x.terms e.lot x.heard=true) ∧ model (titleOf x)=a := by
  rw [← connection,request]
  cases h : filed v x e
  · simp [joint,h]
  · simp [joint,h,grant,present,titleOf,ofLot,here,and_assoc]

theorem together (v r p x e m a b) :
    joint v r p x e m=(some a,some b) ↔
    e ∈ Again.reasons v .present x ∧ p=.yes ∧
    (r=.atFiling ∨ here x.terms e.lot x.heard=true) ∧ model (titleOf x)=a ∧
    Again.thenBreach v x m.episode=.yes ∧ Again.collect v x m=some b := by
  constructor
  · intro h
    have i := (issue v r p x e m a).mp (congrArg Prod.fst h)
    have j := (Again.both v .present x m e b).mp ⟨i.1,congrArg Prod.snd h⟩
    exact ⟨i.1,i.2.1,i.2.2.1,i.2.2.2,j.2⟩
  · rintro ⟨i,j,k,l,_,q⟩
    exact Prod.ext ((issue ..).mpr ⟨i,j,k,l⟩) q

theorem separate (v r r' p p' x e f m n) :
    (joint v r p x e m).1=(joint v r p x e n).1 ∧
    (joint v r p x e m).2=(joint v r' p' x f m).2 := ⟨rfl,rfl⟩
end Dogma.Injury.Restraint.Decision
