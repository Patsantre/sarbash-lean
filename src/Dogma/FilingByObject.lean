import Dogma.GeneralEndChoice
set_option autoImplicit false
namespace Dogma.Personal.End.General.Filing
open Impediment (Cover)




def presented (b : Bond) (v : Reading) (t : Moment) (ds : List Demand) :=
  ds.any (fun d => addressed b d && timely v t d && decide (d.lo < min d.hi b.cap))

theorem presented_iff (b v t ds) :
    presented b v t ds = true ↔ ∃ j, Saved v b t ds (fun _ => true) .liquidation j := by
  simp only [presented,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Nat.lt_min]
  constructor
  · rintro ⟨d,e,⟨a,h⟩,p,q⟩
    refine ⟨d.lo,(unit_iff ..).mp ?_⟩
    simp [keeps,q,List.any_eq_true]
    exact ⟨d,e,by simp [matchesUnit,a,h,p]⟩
  · rintro ⟨j,h⟩
    have hits : ds.any (matchesUnit v b t j)=true := by
      simpa [keeps,h.1] using (unit_iff ..).mpr h
    obtain ⟨d,m,r⟩ := List.any_eq_true.mp hits
    simp only [matchesUnit,Bool.and_eq_true,decide_eq_true_eq] at r
    exact ⟨d,m,r.1.1,Nat.lt_of_le_of_lt r.1.2 r.2,Nat.lt_of_le_of_lt r.1.2 h.1⟩


def docket (z : Cover) (a : Liquidation) (v : Reading) (ds : List Demand) :=
  if matchesCase z a then
    (Windup.writeOff a.record .debtor a.atDate a.known a.noSuccessor).map
      (fun k => (k,presented z.surety v a.record.entry.when ds))
  else none

theorem docket_iff (z a v ds k u) :
    docket z a v ds=some (k,u) ↔
    matchesCase z a ∧ Windup.Record a.record ∧
    a.record.entry.entity=a.record.obligation.debtor ∧
    Windup.Closed a.record.entry a.atDate a.known ∧ a.noSuccessor=.yes ∧
    (∃ n, Received z.original a.record.entry.when a.record.settled n ∧
      z.original.units-n=k) ∧ presented z.surety v a.record.entry.when ds=u := by
  by_cases h : matchesCase z a
  · rw [docket,if_pos h]
    change ((fun i => (i,presented z.surety v a.record.entry.when ds)) <$> _) = some (k,u) ↔ _
    rw [Option.map_eq_some]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨i,p,rfl,w⟩
      obtain ⟨b,c,d,e,f⟩ := (Windup.ceased ..).mp p
      exact ⟨h,b,c,d,e,by rw [h.1];exact f,w⟩
    · rintro ⟨_,b,c,d,e,f,w⟩
      rw [h.1] at f
      exact ⟨_,(Windup.ceased ..).mpr ⟨b,c,d,e,f⟩,rfl,w⟩
  · simp [docket,h]

theorem preliminary (z a v ds n m) (h : evaluate z v ds (.closure a)=some (n,m))
    (p : 0<n) : ∃ k, docket z a v ds=some (k,true) := by
  obtain ⟨g,j,l,_,c⟩ := (exception_iff ..).mp ⟨_,_,h,p⟩
  obtain ⟨x,b,d,e,f,_⟩ := g
  refine ⟨z.original.units - volume z.original a.record.entry.when a.record.settled,(docket_iff ..).mpr ⟨x,b,d,e,f,?_,(presented_iff ..).mpr ⟨j,l,rfl,c⟩⟩⟩
  refine ⟨_,(received_iff ..).mp rfl,rfl⟩

theorem requiresMoney (z a v ds n m) (h : evaluate z v ds (.closure a)=some (n,m)) :
    z.original.object=.money a.currency := by
  have ok : Admitted z a := ((evaluate_iff ..).mp h).1
  have l := ok.2.2.2.2.2
  rw [ok.1.1]
  simp only [Windup.Security.link,support,Bool.and_eq_true,beq_iff_eq,and_assoc] at l
  exact l.2.2.2.2.2.2.1

end Dogma.Personal.End.General.Filing
