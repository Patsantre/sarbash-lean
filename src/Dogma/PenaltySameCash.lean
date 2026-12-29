import Dogma.PenaltyDated
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit
theorem filtered (xs t) :
    received (tape xs t)=(received xs).filter (fun e => e.time.through t) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    unfold received tape at ih ⊢
    cases r : e.what.reached <;> cases a : e.time.through t <;>
      simp [List.filter_cons,a,r,transfer,ih]

theorem visible (b : Bond) (xs : List (Item Delivery)) (u v t : Moment)
    (le : u.through t)
    (p : ∀ e∈xs, e.time.through t=true → Qualifies b e → v.earlier e.time=true) :
    volume b u (((xs.filter fun e => e.time.through t)).filter fun e => v.earlier e.time)=
      volume b u xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have sub := ih fun z m => p z (.tail _ m)
    have k : e.time.through u=true ∧ b.direct e=true →
        e.time.through t=true ∧ v.earlier e.time=true := by
      intro a
      have seen : e.time.through t=true := by
        have q := a.1
        simp only [Moment.through_iff] at q le ⊢;omega
      exact ⟨seen,p e (.head _) seen ((direct_iff ..).mp a.2)⟩
    by_cases a : e.time.through u=true ∧ b.direct e=true
    · simp [List.filter_cons,(k a).1,(k a).2,volume,sub]
    simp only [List.filter_cons]
    split
    · rw [List.filter_cons]
      split <;> simp [volume,a,sub]
    simp [volume,a,sub]

theorem sameAccount (h w x xs t) (ok : Assessed h w x xs t)
    (ordered : Trace.Admissible (tape xs t)) (u)
    (start : h.observe.through u) (le : Moment.through u t) :
    settlement h w (periodSize h x) x.fine.key u (received (tape xs t))=
      some (balance x.fine u (received xs)) := by
  obtain ⟨same,_,_,_,_,_,law,other,amt,afterAllPaid⟩ := ok
  refine (Forfeit.paid ..).mpr
    ⟨_,amt,by rwa [same],by simp,start,acceptedOrder _ ordered,?_⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0<10000),←law,filtered]
  unfold balance
  rw [visible _ _ _ _ _ le afterAllPaid]

theorem spans (m h w x xs t out e)
    (lst : fromHistory m h w x xs t=some out) (i : e∈out) :
    h.observe.earlier e.time=true ∧
    (e.time.day=h.observe.day ∨ e.time.day=h.observe.day+1) ∧
    settlement h w (periodSize h x) x.fine.key e.time (received (tape xs t))=
      some ⟨x.fine.units,0,paid x xs e.time-x.fine.units⟩ ∧
    (∀ u, h.observe.through u=true → u.earlier e.time=true →
       ∃ a, settlement h w (periodSize h x) x.fine.key u (received (tape xs t))=some a ∧
         0<a.openAmount) ∧
    accordAt x.suit t (some (comparison x xs e))=some e.time := by
  obtain ⟨ok,q,d⟩ := (from_iff ..).mp lst
  obtain ⟨ord,_,a,time,cross⟩ := (found ..).mp ⟨out,q,i⟩
  have mem : transfer e∈received xs :=
    List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨a,cross.1.1⟩,rfl⟩
  have k : h.observe.earlier e.time=true := ok.2.2.2.2.2.2.2.2.2 _ mem time cross.1.2
  refine ⟨k,d _ i,?_,?_,(released _ _ _ _ _ _ q i).2⟩
  · rw [sameAccount _ _ _ _ _ ok ord e.time (by simp [Moment.through,k]) time,
        liquidated _ _ _ _ cross _ (by simp [Moment.through])]
  intro u st p
  have cap : u.through t=true := by
    simp only [Moment.through_iff,Moment.before_iff] at p time ⊢;omega
  exact ⟨_,sameAccount _ _ _ _ _ ok ord u st cap,openThen _ _ _ _ cross u p⟩
end Dogma.Redress.Release.Penalty.Series
