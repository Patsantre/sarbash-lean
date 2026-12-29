import Dogma.MeansDocket
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset

namespace Quota
open Register

inductive Policy where
  | perNotice
  | periodRefuse
  | periodClip
  deriving Repr, DecidableEq



def applies (q : Policy) (d : Facts) (w : World) :=
  q != .perNotice && w.terms && targets d

def still (d : Facts) (s : Ledger) :=
  d.ban.scope.above - s.offset d.principal.b.key

def left (q : Policy) (d : Facts) (s : Ledger) (w : World) (n : Nat) :=
  if applies q d w then min n (still d s) else n

theorem left_iff (q d s w n z) :
    z ≤ left q d s w n ↔ z≤n ∧ (applies q d w=true → z ≤ still d s) := by
  cases h : applies q d w <;> simp [left,h,Nat.le_min]

def raw (q : Policy) (d : Facts) (w : World) :=
  if applies q d w then {w with terms:=false} else w

def trim (q : Policy) (d : Facts) (s : Ledger) (w : World) : Change → Change
  | .net id a b n =>
    if applies q d w then
      if n ≤ still d s then .net id a b n
      else if q=.periodClip ∧ 0<still d s then .net id a b (still d s)
      else .stop id
    else .net id a b n
  | c => c

theorem trimmed (q d s w id a b n) (e : applies q d w=true) (m : Nat) :
    trim q d s w (.net id a b n)=.net id a b m ↔
    (n ≤ still d s ∧ m=n) ∨
    (still d s<n ∧ q=.periodClip ∧ 0<still d s ∧ m=still d s) := by
  simp only [trim,e,if_true]
  by_cases h : n≤still d s
  · simp [h,Nat.not_lt.mpr h,eq_comm (a:=m)]
  · have k := Nat.lt_of_not_ge h
    by_cases j : q=.periodClip ∧ 0<still d s
    · rw [if_neg h,if_pos j];simp [h,k,j.1,j.2,eq_comm (a:=m)]
    · rw [if_neg h,if_neg j];simp [h,k]
      intro a b
      exact False.elim (j ⟨a,b⟩)

theorem leaveCash (q d s w k n) :
    trim q d s w (.paid k n)=.paid k n ∧
      still d (Register.apply s (trim q d s w (.paid k n)))=still d s := ⟨rfl,rfl⟩

def book (q : Policy) (p : Rule) (a : Docket) (w : World) :=
  registry p a.facts (raw q a.facts w) a.papers

def post (q : Policy) (p : Rule) (a : Docket) (w : World) (s : Ledger) (e : Event) :
    Option Change := do
  let r := book q p a w
  let c ← step r (policy p) s e
  let y := trim q a.facts s w c
  if safe r s y then some y else none

theorem post_iff (q p a w s e y) :
    post q p a w s e=some y ↔ ∃ c,
      inspect (book q p a w) (policy p) s e=some c ∧ safe (book q p a w) s c=true ∧
      trim q a.facts s w c=y ∧ safe (book q p a w) s y=true := by
  simp only [post,bind,Option.bind_eq_some,step_iff]
  apply exists_congr; intro c
  cases h : safe (book q p a w) s (trim q a.facts s w c) <;> simp only [Bool.false_eq_true,
    if_false,if_true,Option.some.injEq] <;>
    constructor <;> intro k
  · cases k.2
  · obtain ⟨_,_,rfl,x⟩ := k;simp [h] at x
  · obtain ⟨⟨u,v⟩,rfl⟩ := k;exact ⟨u,v,rfl,h⟩
  · exact ⟨⟨k.1,k.2.1⟩,k.2.2.1⟩

def play (q : Policy) (p : Rule) (a : Docket) (w : World) : Ledger → List Event → Option Ledger
  | s,[] => some s
  | s,x::xs => (post q p a w s x).bind fun y => play q p a w (Register.apply s y) xs

inductive Follows (q : Policy) (p : Rule) (a : Docket) (w : World) : Ledger → List Event → Ledger → Prop where
  | nil (s) : Follows q p a w s [] s
  | cons {s e es c z} (h : post q p a w s e=some c)
      (tail : Follows q p a w (Register.apply s c) es z) : Follows q p a w s (e::es) z

theorem play_iff (q p a w s xs z) : play q p a w s xs=some z ↔ Follows q p a w s xs z := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h;exact .nil _
    · intro h;cases h;rfl
  | cons e es ih =>
    rw [play,Option.bind_eq_some]
    constructor
    · rintro ⟨c,h,k⟩;exact .cons h ((ih _).mp k)
    · intro h;cases h with | cons g j => exact ⟨_,g,(ih _).mpr j⟩
end Quota
end Dogma.Secondary.Means.Instant
