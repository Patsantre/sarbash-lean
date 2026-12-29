import Dogma.CessionSingleTests


set_option autoImplicit false
namespace Dogma.Cession.Prospect


def indexed (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (cut seen : Moment) (ok c : Bool) : Option Outcome :=
  if Many.distinct (xs.map ref) then snapshot a d xs x v cut seen ok c else none

theorem indexed_iff (a d xs x v cut seen ok c z) :
    indexed a d xs x v cut seen ok c=some z ↔
    Many.Distinct (xs.map ref) ∧ snapshot a d xs x v cut seen ok c=some z := by
  rw [← Many.distinct_iff]
  cases h : Many.distinct (xs.map ref) <;> simp [indexed,h]

theorem uniqueRef {xs : List Sale} {x y : Sale}
    (keys : Many.Distinct (xs.map ref)) (i : x∈xs) (j : y∈xs) (same : ref x=ref y) :
    x=y := by
  induction xs with
  | nil => cases i
  | cons a t ih =>
    cases keys with | cons u v =>
      rcases List.mem_cons.mp i with m|p <;> rcases List.mem_cons.mp j with n|q
      · exact m.trans n.symm
      · subst x
        exact False.elim (u (List.mem_map.mpr ⟨y,q,same.symm⟩))
      · subst y
        exact False.elim (u (List.mem_map.mpr ⟨x,p,same⟩))
      · exact ih v p q

theorem onList {a d xs x v cut seen ok c z} (h : indexed a d xs x v cut seen ok c=some z) :
    Many.Distinct (xs.map ref) ∧ x∈xs := by
  obtain ⟨m,q⟩ := (indexed_iff ..).mp h
  obtain ⟨_,_,_,_,_,⟨_,_,i,_⟩,_⟩ := (snapshot_iff ..).mp q
  exact ⟨m,((stock_iff ..).mp i).1⟩

theorem sameRight {a d xs x t u b c z f g y j k v w h p q}
    (left : indexed a d xs x p t u b c=some z)
    (right : indexed f g xs y q j k v w=some h) (same : ref x=ref y) : x=y :=
  uniqueRef (onList left).1 (onList left).2 (onList right).2 same

theorem indexedOne {a d xs x t u b c z f y j k v w h}
    (left : indexed a d xs x .one t u b c=some z)
    (right : indexed f d xs y .one j k v w=some h) : x=y :=
  stable ((indexed_iff ..).mp left).2 ((indexed_iff ..).mp right).2

namespace Trials
set_option maxHeartbeats 3000000
def strict (k n : Nat) (localOnly := false) (each := false) (born := 4) :=
  let a := {now with agreed:=⟨5,1⟩}
  let xs := [priorBill 7 100 20,{priorBill k 11 20 with born:=⟨born,1⟩}]
  let d := if each then bySale else {bySale with quantity:=some n}
  let mode := if each then Choice.each else .one
  let ask := if localOnly then snapshot else indexed
  xs.filterMap fun x =>
    (ask a d xs x mode ⟨5,2⟩ ⟨7,3⟩ true true).map fun z =>
      (z.part.acquired.b.key,z.part.acquired.b.units)

theorem doubleEntry :
    strict 7 100 true = [(7,100)] ∧ strict 7 11 true = [(7,11)] ∧
    strict 7 100 = [] ∧ strict 7 11 = [] ∧ strict 7 100 false true = [] ∧
    strict 8 100 = [(7,100)] ∧ strict 8 11 = [(8,11)] ∧
    strict 8 100 false true = [(7,100),(8,11)] ∧
    strict 7 100 true false 6 = [(7,100)] ∧ strict 7 100 false false 6 = [] ∧
    strict 8 100 false false 6 = [(7,100)] := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Prospect
