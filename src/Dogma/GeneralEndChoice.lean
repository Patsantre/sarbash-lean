import Dogma.GeneralEnd
set_option autoImplicit false
namespace Dogma.Personal.End.General
open Impediment (Cover)




structure Liquidation where
  record : Windup.Book
  currency : Key
  atDate : Moment
  known : Moment
  noSuccessor : Evidence

def support (z : Cover) (a : Liquidation) : Windup.Security.Coverage :=
  ⟨a.record,z.original.key,z.surety,a.currency⟩

def matchesCase (z : Cover) (a : Liquidation) :=
  z.original=a.record.obligation ∧ Other.linked z.original z.surety a.record.entry.when ∧
    a.record.entry.kind=.liquidation

instance (z a) : Decidable (matchesCase z a) := by unfold matchesCase;infer_instance

inductive Record where
  | discharge (b : Dogma.Bond) (t : Moment) (x : OrdinaryEvidence)
  | closure (a : Liquidation)

def evaluate (z : Cover) (v : Reading) (ds : List Demand) : Record → Option (Nat × Nat)
  | .discharge b t x => ordinary applied z b t x
  | .closure a =>
    if matchesCase z a then
      Windup.Security.Reach.pair v (support z a) ds a.atDate a.known a.noSuccessor
    else none

def Admitted (z : Cover) (a : Liquidation) :=
  matchesCase z a ∧ Windup.Record a.record ∧
  a.record.entry.entity=a.record.obligation.debtor ∧
  Windup.Closed a.record.entry a.atDate a.known ∧ a.noSuccessor=.yes ∧
  Windup.Security.link (support z a)=true

theorem admitted_iff (z a) (v : Reading) (ds : List Demand) :
    Admitted z a ↔ matchesCase z a ∧
      (∃ k, (Windup.Security.Dossier.report v (support z a) ds
        a.atDate a.known a.noSuccessor).closed=some k) ∧
      Windup.Security.link (support z a)=true := by
  let r := Windup.Security.Dossier.report v (support z a) ds a.atDate a.known a.noSuccessor
  have h : (∃ k, r.closed=some k) ↔
      Windup.Record a.record ∧ a.record.entry.entity=a.record.obligation.debtor ∧
      Windup.Closed a.record.entry a.atDate a.known ∧ a.noSuccessor=.yes := by
    change (∃ k, Windup.writeOff a.record .debtor a.atDate a.known a.noSuccessor=some k) ↔ _
    constructor
    · rintro ⟨k,p⟩
      obtain ⟨b,c,d,e,_⟩ := (Windup.ceased ..).mp p
      exact ⟨b,c,d,e⟩
    · rintro ⟨b,c,d,e⟩
      exact ⟨_,(Windup.ceased ..).mpr ⟨b,c,d,e,_,(received_iff ..).mp rfl,rfl⟩⟩
  rw [h];simp only [Admitted,and_assoc]

def Permitted (z : Cover) (v : Reading) (ds : List Demand) (n m : Nat) : Record → Prop
  | .discharge b t x =>
    z.original=b ∧ Other.linked b z.surety t ∧ Established b t x ∧ n=0 ∧ m=0
  | .closure a =>
    Admitted z a ∧ Windup.Security.covered v (support z a) ds a.atDate a.known=n ∧
    m=(if 0<n then min z.surety.cap (Windup.atClose a.record).openAmount else 0)

theorem evaluate_iff (z v ds x n m) : evaluate z v ds x=some (n,m) ↔ Permitted z v ds n m x := by
  cases x with
  | discharge b t x => exact ordinary_iff applied z b t x n m
  | closure a =>
    simp only [evaluate,Permitted,admitted_iff z a v ds]
    by_cases k : matchesCase z a
    · rw [if_pos k,Windup.Security.Reach.results]
      simp only [k,true_and,and_assoc,support]
    · simp [k]

theorem ordinaryOnly (z b t x v ds w es) :
    evaluate z v ds (.discharge b t x)=evaluate z w es (.discharge b t x) ∧
    (evaluate z v ds (.discharge b t x)=some (0,0) ↔
      z.original=b ∧ Other.linked b z.surety t ∧ Established b t x) := by
  exact ⟨rfl,by simp [evaluate_iff,Permitted]⟩



theorem exception_iff (z a v ds) :
    (∃ n m, evaluate z v ds (.closure a)=some (n,m) ∧ 0<n) ↔
      Admitted z a ∧ ∃ j,
        Saved v z.surety a.record.entry.when ds
          (Windup.Security.eligible (support z a)) .liquidation j := by
  constructor
  · rintro ⟨n,m,h,p⟩
    obtain ⟨g,rfl,_⟩ := (evaluate_iff ..).mp h
    obtain ⟨j,k⟩ := (Windup.Security.Reach.actualClaim ..).mp p
    exact ⟨g,j,((Windup.Security.coverage ..).mp k).2.2⟩
  · rintro ⟨g,j,c⟩
    obtain ⟨_,⟨k,b⟩,l⟩ := (admitted_iff _ _ v ds).mp g
    change Windup.writeOff (support z a).book .debtor a.atDate a.known a.noSuccessor=some k at b
    rw [g.2.2.2.2.1] at b
    refine ⟨_,_,(evaluate_iff ..).mpr ⟨g,rfl,rfl⟩,?_⟩
    exact (Windup.Security.Reach.actualClaim ..).mpr
      ⟨j,(Windup.Security.coverage ..).mpr ⟨l,⟨_,b⟩,c⟩⟩

end Dogma.Personal.End.General
