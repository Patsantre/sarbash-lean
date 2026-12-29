import Dogma.AssignmentDocketTests
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession
namespace Verified



def Homogeneous (f : File) (s : Share) :=
  f.counter.b.object=s.acquired.b.object ∧
    ((∃ c, f.counter.b.object=.money c) ∨
       (∃ k, f.counter.b.object=.thing k) ∧
        f.counter.fungible=true ∧ f.genericThing=true)

theorem homogeneous_iff (f s) :
    sameKind f.counter (material f s)=true ↔ Homogeneous f s := by
  rw [kind_iff,Homogeneous]
  change (_ = s.acquired.b.object ∧ _) ↔ _
  apply and_congr_right
  intro e
  simp [generic_iff,e,and_assoc,and_left_comm,and_comm]

theorem kind {v c f n t cut s z}
    (ok : book v c f n t cut=.ok (some (s,z))) :
    Homogeneous f s ∧ s.acquired.b.object=f.price.initial.b.object := by
  obtain ⟨g,_,⟨_,_,_,h⟩,_⟩ := (book_iff ..).mp ok
  obtain ⟨_,_,_,_,_,_,x,y,_⟩ := (Hearing.possible {} _ t).mp
    (show (Hearing.verdict {} (original f s n) t).allows true=true by rw [h];rfl)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := g
  refine ⟨(homogeneous_iff ..).mp ((kind_iff ..).mpr ⟨x,y⟩),?_⟩
  rw [e];rfl

theorem mature {v f s n t} (k : Conditions v f s n t) :
    ready f.counter t=true := by
  obtain ⟨_,arr,_,g⟩ := k
  have ok := (Hearing.possible {} _ t).mp
    (show (Hearing.verdict {} (original f s n) t).allows true=true by rw [g];rfl)
  obtain ⟨_,_,_,_,_,_,_,_,u,a,_,_,_,_,d,_⟩ := ok
  change n.what.received=some u at a
  have eq := Option.some.inj (a.symm.trans arr)
  subst u
  rw [ready,Bool.or_eq_true,due_iff]
  exact d

theorem sameTransfer (v c) (f : File) (t cut) (g : File) (r : f.price=g.price) :
    assess v c f t cut=assess v c g t cut := by
  simp only [assess,applies,r]

end Verified
end Dogma.Offset.Triangle.ByAssignment.Current
