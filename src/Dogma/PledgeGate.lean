import Dogma.PledgeWindow
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Personal.Transfer.Collateral.Damage

inductive Obstacle where
  | repeatedId | inactive (atStage : Stage) | noCalculation
  | refusedDebt | refusedLimit
  deriving Repr, DecidableEq

abbrev Table := List (ResultLine × ResultLine)

def collision (i : Input) :=
  i.offer.any fun o => o.request.offered.uid==i.file.payment.paid.delivery.uid

def refused (i : Input) (v : Timing) (s : Size) : Option Obstacle :=
  match i.offer with
  | none => none
  | some o =>
    if whole i v o then some .refusedDebt
    else if s=.alsoLiability ∧ limited i v o=true then some .refusedLimit
    else none

def blocked (i : Input) (v : Timing) (s : Size) (o : Offer) :=
  whole i v o=true ∨ s=.alsoLiability ∧ limited i v o=true

theorem refused_iff (i v s) :
    refused i v s=none ↔ ∀ o, i.offer=some o → ¬blocked i v s o := by
  cases h : i.offer with
  | none => simp [refused,h]
  | some o =>
    cases k : whole i v o <;> cases f : limited i v o <;> cases s <;>
      simp [refused,h,k,f,blocked]

theorem identity_iff (i) :
    collision i=true ↔ ∃ o, i.offer=some o ∧ o.request.offered.uid=i.file.payment.paid.delivery.uid := by
  cases h : i.offer <;> simp [collision,h,Option.any]

def underlying (i : Input) := {i with offer:=none}
def evaluate (w : From) (l : Lost.Reading) (v : Timing) (c : Period) (s : Size)
    (i : Input) : Except Obstacle Table :=
  if collision i then .error .repeatedId else
  match window c i with
  | some k => .error (.inactive k)
  | none =>
    let cases := readings w l (underlying i)
    if cases.isEmpty then .error .noCalculation else
    match refused i v s with
    | some reason => .error reason
    | none => .ok cases

theorem evaluated (w l v c s i rows) :
    evaluate w l v c s i=.ok rows ↔
    (∀ o, i.offer=some o → o.request.offered.uid≠i.file.payment.paid.delivery.uid) ∧
    Active c i ∧ readings w l (underlying i)≠[] ∧
    (∀ o, i.offer=some o → ¬blocked i v s o) ∧ readings w l (underlying i)=rows := by
  have diff : (∀ o, i.offer=some o → o.request.offered.uid≠i.file.payment.paid.delivery.uid) ↔
      collision i=false := by simp [Bool.eq_false_iff,identity_iff]
  rw [diff,←window_iff,←refused_iff]
  cases a : collision i
  · cases b : window c i with
    | some k => simp [evaluate,List.isEmpty,a,b]
    | none =>
      cases d : readings w l (underlying i) with
      | nil => simp [evaluate,List.isEmpty,a,b,d]
      | cons x xs => cases k : refused i v s <;> simp [evaluate,List.isEmpty,a,b,d,k]
  · simp [evaluate,List.isEmpty,a]

theorem improperId (w l v c s i) :
    evaluate w l v c s i=.error .repeatedId ↔ collision i=true := by
  cases a : collision i
  · cases b : window c i with
    | some k => simp [evaluate,List.isEmpty,a,b]
    | none =>
      cases d : readings w l (underlying i) with
      | nil => simp [evaluate,List.isEmpty,a,b,d]
      | cons x xs =>
        cases j : i.offer with
        | none => simp [evaluate,List.isEmpty,a,b,d,refused,j]
        | some o =>
          cases h : whole i v o <;> cases k : limited i v o <;> cases s <;>
            simp [evaluate,List.isEmpty,a,b,d,refused,j,h,k]
  · simp [evaluate,List.isEmpty,a]

theorem originalGate (i) :
    prevents i.file i.facts.starts i.offer=false ↔
      collision i=false ∧ refused i .atRefusal .whole=none := by
  cases h : i.offer with
  | none => simp [prevents,bar,collision,refused,h,Option.any]
  | some o =>
    rw [refused_iff]
    simp [prevents,bar,collision,blocked,whole,h,Option.any,duringTerm]

theorem originalRows (w l i)
    (a : prevents i.file i.facts.starts i.offer=false) :
    readings w l i=readings w l (underlying i) := by
  have versions (v : Test) : compare w l i v=compare w l (underlying i) v := by
    have legal : fits w i ↔ fits w (underlying i) := by
      simp only [fits,underlying,admission,a]
      rfl
    unfold compare pairs
    cases h : titleOf i.file with
    | none => simp [underlying,h]
    | some z =>
      by_cases exists_ : fits w i
      · have u := legal.mp exists_
        simp only [if_pos exists_,show titleOf (underlying i).file=some z from h,if_pos u]
        rfl
      · have u := mt legal.mpr exists_
        simp only [if_neg exists_,show titleOf (underlying i).file=some z from h,if_neg u]
        rfl
  simp only [readings,versions]

theorem sameCalculation (w l i rows) :
    evaluate w l .atRefusal .events .whole i=.ok rows ↔ readings w l i=rows ∧ rows≠[] := by
  rw [evaluated]
  constructor
  · rintro ⟨key,_,ne,h,rfl⟩
    have c : collision i=false := by simpa [Bool.eq_false_iff,identity_iff] using key
    exact ⟨originalRows _ _ _ ((originalGate ..).mpr ⟨c,(refused_iff ..).mpr h⟩),ne⟩
  rintro ⟨rfl,ne⟩
  have pair : ∃ a b, (a,b) ∈ readings w l i := by
    cases h : readings w l i with
    | nil => contradiction
    | cons x xs => exact ⟨x.1,x.2,List.mem_cons_self ..⟩
  obtain ⟨a,b,h⟩ := pair
  have current := (window_iff ..).mp (alwaysLive _ _ _ _ _ h)
  obtain ⟨⟨_,⟨adm,_⟩,_⟩,_⟩ := (compare_iff ..).mp (((readings_iff ..).mp h).1)
  have guard_ := ((ordinary ..).mp adm).1
  obtain ⟨k,t⟩ := (originalGate ..).mp guard_
  have same := originalRows w l i guard_
  rw [←same]
  exact ⟨by simpa [Bool.eq_false_iff,identity_iff] using k,current,ne,(refused_iff ..).mp t,rfl⟩
end Dogma.Personal.Transfer.Collateral.Damage
