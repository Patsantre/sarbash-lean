import Dogma.WindupTrials
import Dogma.UnityMove
set_option autoImplicit false
namespace Dogma.Windup.UnityFile
open Cession



def beforeClose (q : Book) (r : Right) (e : Event) (c s : Moment) :=
  valid q && q.obligation==r.b && q.entry.entity==r.b.creditor &&
  status q.entry c s== .ended && e.move.date.earlier q.entry.when &&
  contractual e.cause && q.settled.all (fun x => x.time.earlier e.move.date)

def exactSize (q : Book) (e : Event) : Bool :=
  match e.cause with
  | .agreement x => decide (x.quantity ≤ (rest q).units)
  | _ => false

def review (q : Book) (r : Right) (e : Event) (c s : Moment) (ok l n : Bool)
    (remaining : Evidence) : Option (Share × Unity.Fate) :=
  if beforeClose q r e c s && exactSize q e && remaining == .yes then
    Unity.shift (right q r) e s ok l n
  else none

theorem third (q r) (e : Event) (c s ok l n z)
    (ordinary : e.move.next ≠ e.move.debtor) (qty : exactSize q e = true) :
    review q r e c s ok l n .yes = some (z,.separate) ↔ assign q r e c s ok = some z := by
  simp only [review,qty,Bool.and_true,beq_self_eq_true,beforeClose,assign,Unity.shift,if_neg ordinary]
  split <;> simp [Option.map_eq_some']

theorem own (q r) (e : Event) (c s ok l n rem z f)
    (self : e.move.next = e.move.debtor)
    (h : review q r e c s ok l n rem = some (z,f)) :
    Record q ∧ Closed q.entry c s ∧ rem = .yes ∧
    (atClose q).credited + z.acquired.b.units + z.prior.b.units = q.obligation.units ∧
    z.acquired.b.creditor = q.obligation.debtor ∧
    z.prior.b.creditor = q.entry.entity ∧
    (f = if l || n then Unity.Fate.retained else Unity.Fate.gone) := by
  unfold review at h
  split at h
  · rename_i validFile
    simp only [beforeClose,Bool.and_eq_true,beq_iff_eq,records,completed] at validFile
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,p⟩,d⟩,_⟩,_⟩,_⟩,_⟩,g⟩ := validFile
    rw [Unity.shift,if_pos self,Unity.transmission] at h
    obtain ⟨w,x,y⟩ := h
    have k := remains _ _ _ _ x (ceiling _ _)
    have m : (atClose q).credited+(atClose q).openAmount=q.obligation.units :=
      (settle_iff _ _ _ |>.mp rfl).1
    refine ⟨a,d,g,?_,?_,?_,y⟩
    · rw [Nat.add_assoc,k.1];exact m
    · rw [k.2.2.2.1,self,w.2.2.2.1];rfl
    · rw [k.2.2.2.2.2.1,p]
      change q.obligation.creditor = _
      rw [b]
  · contradiction

open Tests
open Mortal.Tests (day)
def take (p d k : Nat) : Event :=
  ⟨⟨67,17,7,2,3,p,day d⟩,.agreement ⟨3,p,true,true,k⟩,some (day 15)⟩
def audit (p d k : Nat) (l := false) (absent := Evidence.yes) :=
  (review creditor (Cession.Trials.claim 10) (take p d k) cut cut true l false absent).map
    (fun z => ((atClose creditor).credited,z.1.acquired.b.units,z.2,z.1.prior.b.units))

theorem four :
    audit 2 10 4 = some (3,4,.gone,3) ∧ audit 6 10 4 = some (3,4,.separate,3) ∧
    audit 2 10 4 true = some (3,4,.retained,3) ∧ audit 2 10 4 false .unknown = none ∧
    audit 2 13 4 = none ∧ audit 2 3 4 = none ∧ audit 2 10 8 = none ∧
    audit 2 10 7 = some (3,7,.gone,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.UnityFile
