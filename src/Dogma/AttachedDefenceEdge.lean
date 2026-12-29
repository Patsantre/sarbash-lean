import Dogma.AttachedDefenceTests




set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.AttachedDefence
open Obligations.Surety (DebtorPosition)

def dispatch (f : File) (n : Nat) (d : Moment) (r : Option Moment) : Letter :=
  let x := notice f n
  {x with time:=d,what:={x.what with received:=r}}

theorem timely (f : File) (a : Papers) (s : DebtorPosition) (n : Nat) (d : Moment)
    (r : Option Moment) (t : Moment) :
    (∃ y, run f a s (some (dispatch f n d r)) t=some y ∧ y.outcome=.exercised) ↔
      (f.call.time.earlier d=true ∧ ∃ q, r=some q ∧ d.through q=true ∧ q.through t=true) ∧
      Possible f a s n := by
  rw [exercise_iff]
  have h : f.call.uid+1 ≠ f.call.uid := Nat.succ_ne_self _
  simp [Effective,Served,dispatch,notice,h]

theorem laterCut {f a s l} {t v : Moment} (e : t.through v=true)
    (h : ∃ y, run f a s (some l) t=some y ∧ y.outcome=.exercised) :
    ∃ y, run f a s (some l) v=some y ∧ y.outcome=.exercised := by
  rw [exercise_iff] at h ⊢
  obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,q,k,p,g⟩,z⟩ := h
  refine ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,q,k,p,?_⟩,z⟩
  simp only [Moment.through_iff] at g e ⊢
  omega

namespace Tests
def atFive (n : Nat) : Moment := ⟨5,n⟩
def mail := dispatch sure 1 (atFive 1) (some (atFive 3))
def checkAt (l : Letter) (n : Nat) :=
  run sure promise .silent (some l) (atFive n)
def different := {mail with what:={mail.what with answers:=lower.call}}

theorem point :
    right sure promise .silent=some 1 ∧
    checkAt mail 2=idle sure 1 ∧ checkAt mail 3=effect sure 1 69 ∧
    checkAt (dispatch sure 1 (atFive 1) none) 3=idle sure 1 ∧
    checkAt (dispatch sure 1 (atFive 0) (some (atFive 3))) 3=idle sure 1 ∧
    checkAt (dispatch sure 1 (atFive 2) (some (atFive 1))) 3=idle sure 1 ∧
    checkAt different 3=idle sure 1 ∧
    checkAt {mail with what:={mail.what with inNameOf:=0}} 3=idle sure 1 ∧
    checkAt {mail with deal:=101} 3=idle sure 1 := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.AttachedDefence
