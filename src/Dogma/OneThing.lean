import Dogma.ActiveArchive




set_option autoImplicit false
namespace Dogma.Plural.Active.OneThing
open JointDuty
def fileAt (due : Moment) : FileAt := ⟨campers,due,[],none⟩

def keys (ls : List Letter) (xs : List Wire) :=
  ls.map Item.uid ++ xs.map Item.uid

def simultaneous (a : FileAt) (t : Moment) (l : Letter) :=
  l.time == t && live a l.what.debtor ⟨t.day,t.pos+1⟩ l

theorem simultaneous_iff (a t l) : simultaneous a t l=true ↔
    l.time=t ∧ l.what.key=a.debt.file.key ∧ l.deal=a.debt.file.deal ∧
    (∃ q, exactCeiling a.debt l.what.debtor l.what.creditor = some q ∧ 0<q.total) ∧
    a.due.through t=true ∧ late a l.what.debtor l.what.creditor t=false := by
  simp only [simultaneous,Bool.and_eq_true,beq_iff_eq,live_iff]
  by_cases j : l.time=t <;> simp [j,Moment.earlier]

def properRoute (due : Moment) (ls : List Letter) (x : Wire) :=
  let a := fileAt due
  let d := x.what.giver
  let k := x.what.recipient
  external vehicle d k && (vehicle.route d k).direct x && x.what.units == 1 &&
    due.through x.time &&
    ls.all (fun l => !simultaneous a x.time l &&
      (!live a l.what.debtor x.time l || l.what.debtor == d)) &&
    effect .fixed k (target .all a d x.time ls) == some true

def Delivered (due : Moment) (ls : List Letter) (x : Wire) :=
  let a := fileAt due
  let d := x.what.giver
  let k := x.what.recipient
  d ∈ vehicle.group.payers.ids ∧ k ∈ vehicle.group.holders.ids ∧
  Qualifies (vehicle.route d k) x ∧ x.what.units = 1 ∧ due.through x.time = true ∧
  (∀ l ∈ ls, simultaneous a x.time l = false ∧
    (live a l.what.debtor x.time l = false ∨ l.what.debtor = d)) ∧
  (target .all a d x.time ls = .choice ∨ target .all a d x.time ls = .only k)

theorem properRoute_iff (due ls x) : properRoute due ls x=true ↔ Delivered due ls x := by
  simp [properRoute,Delivered,external,Parties.member_iff,direct_iff,
    List.all_eq_true,effect_iff,and_assoc]

def dueOn (due seen : Moment) (ls : List Letter) (xs : List Wire) (d k : Person) : Option Nat :=
  if external vehicle d k && EventKeys.distinct (keys ls xs) then
    match xs with
    | [] => some 1
    | [x] =>
      if !x.time.through seen then some 1
      else if properRoute due ls x then some 0 else none
    | _ => none
  else none

theorem released_iff (due seen ls xs d k) :
    dueOn due seen ls xs d k=some 0 ↔
      d ∈ vehicle.group.payers.ids ∧ k ∈ vehicle.group.holders.ids ∧
      EventKeys.Unique (keys ls xs) ∧
      ∃ x, xs=[x] ∧ x.time.through seen=true ∧ Delivered due ls x := by
  simp only [dueOn,external,←Parties.member_iff,←EventKeys.distinct_iff,←properRoute_iff]
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    rw [and_iff_right h.1.1,and_iff_right h.1.2,and_iff_right h.2]
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => cases timeEq : x.time.through seen <;> cases routeEq : properRoute due ls x <;>
        simp [timeEq,routeEq]
      | cons => simp
  · next h =>
    simp only [Bool.and_eq_true] at h
    constructor
    · intro b; cases b
    · exact fun b => (h ⟨⟨b.1,b.2.1⟩,b.2.2.1⟩).elim

theorem everyone (due seen ls xs d k d' k')
    (h : dueOn due seen ls xs d k=some 0)
    (p : d' ∈ vehicle.group.payers.ids) (q : k' ∈ vehicle.group.holders.ids) :
    dueOn due seen ls xs d' k'=some 0 := by
  obtain ⟨_,_,u,x⟩ := (released_iff ..).mp h
  exact (released_iff ..).mpr ⟨p,q,u,x⟩

open Trials
def hand (d k : Person) := wire 3 k 1 10 5 d (.thing 9)
def remaining (ls : List Letter) (xs : List Wire) (pos := 5) :=
  dueOn ⟨5,0⟩ ⟨10,pos⟩ ls xs 11 21

theorem sameMoment :
    remaining [ask21 5] [hand 10 20] = none ∧
    remaining [{ask21 5 with deal:=18}] [hand 10 20] = some 0 ∧
    remaining [{ask21 5 with what:={(ask21 5).what with key:=88}}] [hand 10 20] = some 0 ∧
    remaining [{ask21 5 with what:={(ask21 5).what with creditor:=22}}] [hand 10 20] = some 0 := by
  decide

theorem oneVan :
    remaining [] [] = some 1 ∧
    remaining [] [hand 10 20] 4 = some 1 ∧
    remaining [] [hand 10 20] = some 0 ∧ remaining [] [hand 10 21] = some 0 ∧
    remaining [] [hand 11 20] = some 0 ∧ remaining [] [hand 11 21] = some 0 ∧
    remaining [ask21 4] [hand 10 20] = none ∧ remaining [ask21 4] [hand 10 21] = some 0 ∧
    remaining [ask21 5] [hand 10 20] = none ∧ remaining [ask21 6] [hand 10 20] 7 = some 0 ∧
    remaining [ask21 4] [hand 11 20] = none ∧
    remaining [ask20 3,ask21 4] [hand 10 20] = none ∧
    remaining [] [hand 12 20] = none ∧ remaining [] [hand 10 22] = none ∧
    remaining [] [hand 10 20, {hand 11 21 with uid:=4}] = none ∧
    remaining [] [wire 3 21 1 10 5] = none ∧
    remaining [] [wire 3 21 2 10 5 10 (.thing 9)] = none := by decide
end Dogma.Plural.Active.OneThing
