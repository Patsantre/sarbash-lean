import Dogma.TheftReasonBridge





set_option autoImplicit false
namespace Dogma.Impediment.Delay.Theft.Reason.Settlement
open Redress.Delay

def window (x : Case) (xs : List (Item Delivery)) :=
  xs.filter fun p => p.time.through x.atCut

def later (x : Case) (xs : List (Item Delivery)) :=
  (window x xs).filter fun p => x.price.damage.atTime.earlier p.time

def cash (x : Case) (xs : List (Item Delivery)) :=
  volume (bill x) x.atCut (later x xs)

structure Row where
  reason : Decision
  receipt : Nat
  account : Account
  deriving DecidableEq, Repr

def post (n : Nat) (z : Decision) : Row :=
  ⟨z,n,Dogma.settle z.total n⟩

def review (r : Reading) (u : Onset) (v : Defence) (m : ProofMode) (x : Case) (p : Papers)
    (xs : List (Item Delivery)) : Option (List Row) :=
  if Trace.ordered (window x xs) then
    some ((answers r u v m x p).map (post (cash x xs)))
  else none

def Listed (r u v m x p xs) (a : Row) :=
  ∃ rs, review r u v m x p xs=some rs ∧ a ∈ rs

theorem listed_iff (r u v m x p xs a) : Listed r u v m x p xs a ↔
    Trace.Admissible (window x xs) ∧
    (∃ w, Compatible m x p w ∧ Permitted r u v x w a.reason) ∧
    Received (bill x) x.atCut (later x xs) a.receipt ∧
    Balances a.reason.total a.receipt a.account := by
  rw [←Trace.ordered_iff,←answers_iff,←received_iff,←settle_iff]
  cases h : Trace.ordered (window x xs)
  · simp [Listed,review,h]
  cases a with
  | mk z n b =>
    simp only [Listed,review,h,if_true,Option.some.injEq]
    constructor
    · rintro ⟨_,rfl,k⟩
      obtain ⟨w,i,eq⟩ := List.mem_map.mp k
      cases eq
      exact ⟨True.intro,i,rfl,rfl⟩
    · rintro ⟨_,i,rfl,rfl⟩
      exact ⟨_,rfl,List.mem_map.mpr ⟨_,i,rfl⟩⟩

theorem common (r u v m s w l k x p q xs a b)
    (h : Listed r u v m x p xs a) (g : Listed s w l k x q xs b) :
    a.receipt=b.receipt := by
  have i := (received_iff ..).mpr ((listed_iff ..).mp h).2.2.1
  have j := (received_iff ..).mpr ((listed_iff ..).mp g).2.2.1
  exact i.symm.trans j

theorem single (r u v m x p xs a) (h : Listed r u v m x p xs a) :
    let on := a.reason.byDelay || a.reason.byTheft
    a.account.credited + a.account.openAmount=(if on then x.price.damage.units else 0) ∧
    a.account.credited + a.account.extra=a.receipt ∧
    (on=false → a.account.extra=a.receipt ∧ a.account.credited=0) ∧
    (on=true → a.account.openAmount=x.price.damage.units-a.receipt) := by
  obtain ⟨_,⟨_,_,j⟩,_,bal⟩ := (listed_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,t⟩ := j
  rw [←settle_iff,t] at bal
  rw [←bal]
  cases (a.reason.byDelay || a.reason.byTheft) <;> simp [Dogma.settle] <;> omega

theorem intact (r u v m x p xs rs) (h : review r u v m x p xs=some rs) :
    rs.map Row.reason=answers r u v m x p := by
  unfold review at h
  split at h
  · cases h
    simp [List.map_map,Function.comp_def,post]
  · cases h

end Dogma.Impediment.Delay.Theft.Reason.Settlement
