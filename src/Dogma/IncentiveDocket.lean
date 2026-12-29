import Dogma.IncentiveTests
set_option autoImplicit false
set_option maxHeartbeats 4850000
namespace Dogma.Injury.Selection.Incentive
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)
open Redress



inductive Answer where
  | noDuty
  | values (row : Row)
  deriving DecidableEq

def ready (t : Event) (u s : Moment) (es : List (Item Action)) (x : Option Source)
    (e : Cap.Entry) (a : Pair) (ps : List (Item Delivery)) :=
  compatible t s es x && joins t e a && Trace.ordered es && Trace.ordered ps &&
    EventKeys.disjoint es ps && t.stamp.through u && u.through s

def Admitted (t : Event) (u s : Moment) (es : List (Item Action)) (x : Option Source)
    (e : Cap.Entry) (a : Pair) (ps : List (Item Delivery)) :=
  Compatible t s es x ∧ joins t e a=true ∧ Trace.Admissible es ∧ Trace.Admissible ps ∧
    EventKeys.disjoint es ps=true ∧ t.stamp.through u=true ∧ u.through s=true

theorem ready_iff (t u s es x e a ps) :
    ready t u s es x e a ps=true ↔ Admitted t u s es x e a ps := by
  simp [ready,Admitted,compatible_iff,Trace.ordered_iff,and_assoc]

theorem fromMoney {v w t u s es x e l a ps gain cap r}
    (h : r ∈ examine v w t u s es x e l a ps gain cap) :
    Admitted t u s es x e a ps := by
  obtain ⟨i,j,p,d,y,_⟩ := (history_iff ..).mp h
  unfold allowed at y
  split at y
  · next k =>
    simp only [Bool.and_eq_true,Trace.ordered_iff] at k
    exact ⟨i,j,k.1.1,p,d,k.1.2,k.2⟩
  · simp at y

def consider (force : Evidence) (v : Lock) (w : Order) (t : Event) (u s : Moment)
    (es : List (Item Action)) (x : Option Source) (e : Cap.Entry) (l : Option Cap.Law)
    (a : Pair) (ps : List (Item Delivery)) (gain cap : Nat) :=
  if ready t u s es x e a ps then
    force.options.bind fun b =>
      if b then (examine v w t u s es x e l a ps gain cap).map Answer.values
      else [.noDuty]
  else []

theorem force_iff (force v w t u s es x e l a ps gain cap r) :
    Answer.values r ∈ consider force v w t u s es x e l a ps gain cap ↔
    force.allows true=true ∧ r ∈ examine v w t u s es x e l a ps gain cap := by
  by_cases g : ready t u s es x e a ps=true
  · simp only [consider,g,if_true,Joint.collect,Evidence.option_iff]
    constructor
    · rintro ⟨b,h,k⟩
      cases b
      · simp at k
      · exact ⟨h,by simpa using k⟩
    · rintro ⟨h,k⟩;exact ⟨true,h,by simpa using k⟩
  · simp only [consider,if_neg g,List.not_mem_nil,false_iff]
    exact fun h => g ((ready_iff ..).mpr (fromMoney h.2))

theorem missing_iff (force v w t u s es x e l a ps gain cap) :
    Answer.noDuty ∈ consider force v w t u s es x e l a ps gain cap ↔
    Admitted t u s es x e a ps ∧ force.allows false=true := by
  rw [←ready_iff]
  by_cases g : ready t u s es x e a ps=true
  · simp only [consider,g,if_true,Joint.collect,Evidence.option_iff,true_and]
    constructor
    · rintro ⟨b,h,k⟩;cases b
      · exact h
      · simp at k
    · intro h;exact ⟨false,h,List.mem_cons_self ..⟩
  · simp [consider,g]

theorem eitherWay {force v w t u s es x e l a ps gain cap y}
    (h : y ∈ consider force v w t u s es x e l a ps gain cap) :
    Admitted t u s es x e a ps := by
  cases y with
  | noDuty => exact ((missing_iff ..).mp h).1
  | values r => exact fromMoney ((force_iff ..).mp h).2

theorem regular (force v w t u s es x e l a ps gain cap r)
    (h : Answer.values r ∈ consider force v w t u s es x e l a ps gain cap) :
    force.allows true=true ∧
    t.obligation.debtor≠t.obligation.creditor ∧ (∃ q, BasisFor s es q) ∧
    (∀ z, x=some z → ∃ b, z.applies.allows b=true) ∧
    ∀ i ∈ es, i.time.through i.what.known=true ∧ ∃ b, (evidence s i).allows b=true := by
  obtain ⟨f,m⟩ := (force_iff ..).mp h
  have k := ((examined ..).mp m).1
  exact ⟨f,k.2.2,k.2.1,k.1,everyAct _ _ _ _ k⟩

namespace Check
open Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair payIn)
def history (q : Person) (xs : List (Item Action)) (force : Evidence := .yes) :=
  let u : Event := {t with obligation:={t.obligation with creditor:=q}}
  let p := proveLoss 40
  let e := {p with incident:={p.incident with debt:=u.obligation}}
  let a := {pair with charge:={pair.charge with creditor:=q},loss:={pair.loss with creditor:=q}}
  let old := arithmetic .request .after u (day 6) (day 6) xs Incentive.both e none a [] 48 60
  let current := consider force .request .after u (day 6) (day 6) xs Incentive.both e none a [] 48 60
  (old.map fun r => (r.collectible,r.retained),
   current.map fun r => match r with | .noDuty => none | .values z => some (z.collectible,z.retained))
def previous := [(40,8),(55,0)]
def readings := [some (40,8),some (55,0)]



theorem rejected :
    history 2 []=([],[]) ∧
    history 3 [conflict39]=(previous,[]) ∧
    history 3 [early39]=(previous,[]) ∧
    history 3 [firstDemand]=(previous,readings) ∧
    history 3 [{firstDemand with what:={firstDemand.what with proof:=.unknown}}]=(previous,readings) ∧
    history 3 []=(previous,readings) ∧
    history 3 [] .unknown=(previous,none::readings) ∧
    history 3 [] .no=(previous,[none]) ∧ history 3 [] .conflict=(previous,[]) := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Injury.Selection.Incentive
