import Dogma.WindupStatus
import Dogma.WindupOrderTests



set_option autoImplicit false
namespace Dogma.Windup.Security.Reach
open Personal.End (Reading Demand count)
open Dossier

theorem positive (f : Nat → Bool) (n : Nat) :
    0<count f n ↔ ∃ j, j<n ∧ f j=true := by
  induction n with
  | zero => simp [count,Nat.not_lt_zero]
  | succ n h =>
    rw [count]
    constructor
    · intro x
      by_cases k : f n=true
      · exact ⟨n,Nat.lt_succ_self _,k⟩
      rw [if_neg k,Nat.add_zero] at x
      obtain ⟨j,y,w⟩ := h.mp x
      exact ⟨j,by omega,w⟩
    · rintro ⟨j,y,w⟩
      by_cases l : j=n
      · subst j; simp [w]
      have yes := h.mpr ⟨j,by omega,w⟩
      omega

theorem actualClaim (v z ds c s) :
    0<covered v z ds c s ↔ ∃ j, protectedUnit v z ds c s j=true := by
  rw [covered,positive]
  exact ⟨fun ⟨j,_,p⟩ => ⟨j,p⟩,fun ⟨j,p⟩ => ⟨j,(actual _ _ _ _ _ _ p).2.2.1,p⟩⟩

theorem paidOut (v z ds c s)
    (all : (atClose z.book).credited=z.book.obligation.units) : covered v z ds c s=0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨j,p⟩ := (actualClaim ..).mp (Nat.pos_of_ne_zero h)
  obtain ⟨_,u,x,k,_⟩ := actual _ _ _ _ _ _ p
  unfold absorbed at u
  omega

def pair (v : Reading) (z : Coverage) (ds : List Personal.End.Demand) (c s : Moment) (e : Evidence) :=
  (report v z ds c s e).preserved.map fun n =>
    (n,if 0<n then min z.bond.cap (atClose z.book).openAmount else 0)

theorem results (v z ds c s e i j) :
    pair v z ds c s e=some (i,j) ↔
      (∃ k, (report v z ds c s e).closed=some k) ∧ link z=true ∧
      covered v z ds c s=i ∧
      j=(if 0<i then min z.bond.cap (atClose z.book).openAmount else 0) := by
  simp only [pair,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨a,h,rfl,rfl⟩
    obtain ⟨g,b,y⟩ := (exception_iff ..).mp h
    exact ⟨g,b,y,rfl⟩
  rintro ⟨g,b,y,rfl⟩
  exact ⟨_,(exception_iff ..).mpr ⟨g,b,y⟩,rfl,rfl⟩

theorem distributed (v z ds) (p : Order.Estate) (proper : Order.ready p=true)
    (included : z.book∈p.claims) (linked : link z=true) :
    pair v z ds p.entry.when p.entry.known .yes=some (0,0) ∧
    ∀ x∈z.book.settled,x.time.earlier p.property.transfer.time=true := by
  obtain ⟨_,_,_,all,_,endAt,priority⟩ := Order.each _ _ proper included
  exact ⟨(results ..).mpr ⟨⟨0,endAt⟩,linked,paidOut _ _ _ _ _ all,rfl⟩,fun x h => (priority x h).1⟩
end Dogma.Windup.Security.Reach
