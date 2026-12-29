import Dogma.GuaranteeNotification
set_option autoImplicit false
namespace Dogma.Guarantee.Review
open Obligations.PerformanceTerm
inductive Span where | different | increase deriving Repr, DecidableEq
structure Dates where
  first : Nat
  last : Nat
  deriving Repr, DecidableEq
def window (r : Span) (cal : Calendar) (clause : Option Nat) (got : Nat) :=
  let n := clause.getD 5
  if 0<n ∧ n≤30 ∧ (r=Span.different ∨ 5≤n) then
    some (Dates.mk (got+1) (cal.lastDay (got+n))) else none
theorem window_iff (r c a d t) :
    window r c a d=some t ↔
    0<a.getD 5 ∧ a.getD 5≤30 ∧ (r=.different ∨ 5≤a.getD 5) ∧
    t.first=d+1 ∧ t.last=c.lastDay (d+a.getD 5) := by
  cases t
  simp [window]
  constructor <;> rintro ⟨a,b,h⟩ <;> simp_all [and_assoc] <;> try omega

theorem deadline (r c a d t) (e : window r c a d=some t) :
    d+a.getD 5≤t.last ∧ t.last ∉ c.closedDays ∧
    ∀ j, d+a.getD 5 ≤ j → j<t.last → j ∈ c.closedDays := by
  rw [((window_iff _ _ _ _ _).mp e).2.2.2.2]
  exact c.firstOpenAtOrAfter _

inductive Bundle where | received | required deriving DecidableEq, Repr
def origin (v : Bundle) (main : Nat) (attached : List Nat) (missing : Bool) :=
  if v=Bundle.required ∧ missing=true then none else some (attached.foldr max main)
theorem origin_iff (v d xs b n) : origin v d xs b=some n ↔
    (v=.received ∨ b=false) ∧ xs.foldr max d=n := by
  cases v <;> cases b <;> simp [origin]
theorem after_all (d : Nat) (xs : List Nat) :
    d ≤ xs.foldr max d ∧ (∀ x ∈ xs, x ≤ xs.foldr max d) ∧
    (xs.foldr max d=d ∨ xs.foldr max d ∈ xs) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h,g,t⟩ := ih
    rw [List.foldr]
    by_cases u : xs.foldr max d≤a
    · rw [Nat.max_eq_left u]
      exact ⟨Nat.le_trans h u,fun x m => by
        rcases List.mem_cons.mp m with e|m
        · exact Nat.le_of_eq e
        · exact Nat.le_trans (g x m) u,Or.inr (.head _)⟩
    · have z : a≤xs.foldr max d := by omega
      rw [Nat.max_eq_right z]
      exact ⟨h,fun x m => by
        rcases List.mem_cons.mp m with e|m
        · exact e.symm ▸ z
        · exact g x m,t.imp_right (List.Mem.tail _)⟩

inductive Clock where | common | reviewOnly deriving DecidableEq,Repr
inductive Answer where | outOfOrder | late | onTime | dueNoDate | unrecognized deriving DecidableEq,Repr
def status (v : Clock) (w : Dates) (decision : Nat) (recognized : Bool) (paid : Nat) :=
  if !recognized then Answer.unrecognized
  else if w.first=0 ∨ w.last<w.first ∨ decision+1<w.first ∨ paid<decision then .outOfOrder
  else if v=.reviewOnly then .dueNoDate
  else if paid≤w.last then .onTime else .late
theorem payment_iff (v w r b p) : status v w r b p=.late ↔
    b=true ∧ 0<w.first ∧ w.first≤w.last ∧ w.first≤r+1 ∧ r≤p ∧ v=.common ∧ w.last<p := by
  cases v <;> cases b <;> simp [status] <;>
    repeat' first | split | simp_all | omega

theorem recognition_iff (v w r b p) : status v w r b p=.onTime ↔
    b=true ∧ 0<w.first ∧ w.first≤w.last ∧ w.first≤r+1 ∧ r≤p ∧ v=.common ∧ p≤w.last := by
  cases v <;> cases b <;> simp [status] <;>
    repeat' first | split | simp_all | omega

theorem clocks :
    status .common ⟨11,15⟩ 8 true 9=.outOfOrder ∧
    status .common ⟨11,15⟩ 10 true 10=.onTime ∧
    window .different {} none 0=some ⟨1,5⟩ ∧
    window .different {} (some 1) 0=some ⟨1,1⟩ ∧
    window .increase {} (some 1) 0=none ∧
    window .different {} (some 31) 0=none ∧
    window .different {} (some 30) 0=some ⟨1,30⟩ ∧
    window .different {closedDays:=[5,6]} none 0=some ⟨1,7⟩ ∧
    origin .received 1 [] true=some 1 ∧ origin .required 1 [] true=none ∧
    origin .received 1 [4,2] false=some 4 ∧
    status .common ⟨1,5⟩ 5 true 6=.late ∧
    status .reviewOnly ⟨1,5⟩ 5 true 6=.dueNoDate ∧
    status .common ⟨1,5⟩ 5 true 5=.onTime := by
  repeat' first | apply And.intro | rfl

def priorPeriod (clause span closed : Nat) :=
  let c : Calendar := {closedDays:=if closed=1 then [19] else []}
  match window .different c (if clause=1 then some span else none) 14 with
  | none => [0,0,0,0]
  | some w => [1,w.first,w.last,(decide (w.last<20)).toNat]

def withExtra (mode arrived empty : Nat) (useUnknown : Bool) :=
  let linked := mode==1 || (mode==2 && useUnknown)
  let xs := if linked && empty==0 then [arrived] else []
  let x := (origin .received 13 xs false).getD 0
  ((window .different {} none x).map Dates.last).getD 0
def priorPackage (mode arrived empty : Nat) :=
  let a := withExtra mode arrived empty false
  let b := withExtra mode arrived empty true
  [(a==b).toNat,a,b,if a=b then a else 0]
end Dogma.Guarantee.Review
