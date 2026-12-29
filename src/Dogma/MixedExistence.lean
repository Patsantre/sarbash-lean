import Dogma.MixedWarningTests
set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Prices

theorem preexisting (v r x n t ys e q z) (h : (e,q,z)∈claim v r x n t ys)
    (pos : 0<n) :
    x.born.through x.warning.sent=true ∧
    ∃ d,x.warning.delivered=some d ∧ x.warning.sent.through d=true ∧
      d.earlier x.file.breach.event=true ∧ d.earlier x.opportunity.dated=true ∧
      x.opportunity.dated.through (last d x.days)=true ∧
      (last d x.days).earlier x.receipt.agreed=true := by
  obtain ⟨_,⟨_,_,_,_,k,_⟩,_⟩ := (relief ..).mp h
  obtain ⟨i,p,_⟩ := (power ..).mp (k.resolve_left (by omega))
  obtain ⟨d,u,g,m,a,b,_⟩ := (missed ..).mp ⟨i,p⟩
  obtain ⟨_,_,_,w,y,s,l⟩ := (received ..).mp g
  exact ⟨y,d,u,s,w ▸ l,m,a,b⟩

theorem sameTime (x c) (h : Also x c) :
    c.venue.born=x.born ∧ x.born.through x.warning.sent=true ∧
      ∃ a,c.venue.category=.goods a := by
  obtain ⟨_,_,_,_,_,_,_,_,g,k,m⟩ := h
  exact ⟨g,g ▸ k,m⟩

namespace Tests
open Fault.Trials (day)
def formed (t : Moment) := {x with born:=t}
def atPrice (t : Moment) :=
  {formed t with opportunity:={early with dated:=day 3,price:=131}}
def agreed (t : Moment) := {contract with venue:={contract.venue with born:=t}}
theorem ordering :
    assess (formed (day 0)) 25=less ∧ assess (formed (day 1)) 25=less ∧
    assess (formed ⟨1,1⟩) 25=[] ∧ assess (formed ⟨1,1⟩) 0=same ∧
    assess (formed ⟨4,1⟩) 0=[] ∧
    assess (atPrice (day 1)) 19=[⟨19,31,0⟩] ∧
    assess (atPrice ⟨3,1⟩) 19=[] ∧ assess (atPrice ⟨3,1⟩) 0=same := by
  repeat' first | apply And.intro | rfl

theorem cross :
    Also (atPrice (day 1)) (agreed (day 1)) ∧
    ¬Also x (agreed ⟨2,1⟩) ∧ ¬Also (atPrice ⟨3,1⟩) (agreed ⟨3,1⟩) ∧
    ¬Also x {contract with venue:={contract.venue with category:=.immovable 63 79}} := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,rfl⟩,?_,?_,?_⟩
  · intro k
    have z := (sameTime _ _ k).1
    contradiction
  · intro k
    have z : false=true := (sameTime _ _ k).2.1
    contradiction
  intro k
  obtain ⟨u,p⟩ := (sameTime _ _ k).2.2
  contradiction
end Tests
end Dogma.Redress.Shared.Division.Prices
