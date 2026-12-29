import Dogma.MeansQuota
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset

namespace Quota
open Register

def account (q : Policy) (p : Rule) (a : Docket) (t : Moment) (w : World) :=
  let xs := through a.entries t
  if Trace.ordered xs then play q p a w {} xs else none

theorem account_iff (q p a t w z) : account q p a t w=some z ↔
    Trace.Admissible (through a.entries t) ∧ Follows q p a w {} (through a.entries t) z := by
  rw [←Trace.ordered_iff,← play_iff]
  cases h : Trace.ordered (through a.entries t) <;> simp [account,h]

theorem perNotice (p a w s e) :
    post .perNotice p a w s e = step (registry p a.facts w a.papers) (policy p) s e := by
  have u : book .perNotice p a w=registry p a.facts w a.papers := rfl
  have eq (c) : trim .perNotice a.facts s w c=c := by cases c <;> rfl
  unfold post
  dsimp only
  rw [u]
  cases m : step (registry p a.facts w a.papers) (policy p) s e with
  | none => rfl
  | some c =>
    have k := ((step_iff ..).mp m).2
    simp [eq,k,bind,Option.bind]

theorem prior (p a w s xs) :
    play .perNotice p a w s xs=Register.run (registry p a.facts w a.papers) (policy p) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => rw [play,Register.run,perNotice];simp only [ih]

theorem asBefore (p a t w) :
    account .perNotice p a t w=journal p a t w := by
  simp only [account,journal,Register.report,prior]

def Limited (q : Policy) (d : Facts) (w : World) (s : Ledger) :=
  applies q d w=true → s.offset d.principal.b.key ≤ d.ban.scope.above

theorem trimmedBound (q d w s c) (k : Limited q d w s) :
    Limited q d w (Register.apply s (trim q d s w c)) := by
  intro h
  have j := k h
  cases c with
  | net id a b n =>
    simp only [trim,h,if_true]
    split
    · simp only [Register.apply];split <;> simp only [still] at * <;> omega
    · split
      · simp only [Register.apply];split <;> simp only [still] at * <;> omega
      · exact j
  | _ => exact j

theorem respected (q p a w s es z) (h : Follows q p a w s es z)
    (u : Lawful (book q p a w) s) (v : Limited q a.facts w s) :
    Lawful (book q p a w) z ∧ Limited q a.facts w z := by
  induction h with
  | nil => exact ⟨u,v⟩
  | cons ok _ ih =>
    obtain ⟨c,_,_,eq,b⟩ := (post_iff ..).mp ok
    exact ih (safePost u b) (eq ▸ trimmedBound _ _ _ _ _ v)

theorem safeAccount (q p a t w z) (h : account q p a t w=some z)
    (sep : a.facts.opposite.b.key≠a.facts.principal.b.key) :
    used z a.facts.principal.b.key ≤ a.facts.principal.b.units ∧
    used z a.facts.opposite.b.key ≤ a.facts.opposite.b.units ∧ Limited q a.facts w z := by
  obtain ⟨f,x⟩ := respected _ _ _ _ _ _ _ ((account_iff ..).mp h).2
    (fun _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  exact ⟨f _ _ (by simp [book,registry]),f _ _ (by simp [book,registry,sep]),x⟩

def availableNow (q : Policy) (r : Repeat) (p : Rule) (d : Facts) (t : Moment)
    (s : Ledger) (w : World) := left q d s w (maxNet r p d t s w)

theorem attainable (q p d t s w n) (pos : 0<n) :
    n ≤ availableNow q .once p d t s w ↔
    (∃ size b, Hearing.applyLimit p.hearing (trial p d t size w) t (initial d s)=some b ∧
      b.net=n) ∧ (applies q d w=true → n+s.offset d.principal.b.key ≤ d.ban.scope.above) := by
  rw [availableNow,left_iff,←realizable p d t s w n pos]
  change _ ↔ n ≤ maxNet .once p d t s w ∧ _
  simp only [still]
  constructor
  · exact fun h => ⟨h.1,fun e => by have := h.2 e;omega⟩
  · exact fun h => ⟨h.1,fun e => by have := h.2 e;omega⟩

theorem remainingSeries (q p d t s w k n) (ok : Limited q d w s) :
    n ≤ availableNow q (.separate k) p d t s w ↔
    Walk p d t w (initial d s) k n ∧
      (applies q d w=true → n+s.offset d.principal.b.key ≤ d.ban.scope.above) := by
  rw [availableNow,left_iff,maxSeparate]
  simp only [still]
  constructor
  · exact fun h => ⟨h.1,fun e => by have := h.2 e;have y := ok e;omega⟩
  · exact fun h => ⟨h.1,fun e => by have := h.2 e;omega⟩
end Quota
end Dogma.Secondary.Means.Instant
