import Dogma.SeriesPublic
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Repeat
open Life Life.Ledger Revision Integrated

inductive Reason where
  | noDischarge
  | missing
  | unresolved (cover : Surety.Cover)
  | excluded (cover : Surety.Cover)
  | exhausted
  | live (n : Money)
  deriving Repr, DecidableEq

def characterize (v : Option Surety.Position) : Reason :=
  match v with
  | none => .missing
  | some x =>
    match x.cover.value with
    | none => .unresolved x.cover
    | some false => .excluded x.cover
    | some true =>
      match x.covered with
      | none => .missing
      | some n => if n=0 then .exhausted else .live n

def reason (z : Integrated.Report) (i : EventId) :=
  match discharge z i with
  | none => Reason.noDischarge
  | some d => characterize (supportBefore z d)

theorem positive (x n) :
    characterize x=.live n ↔
    ∃ p : Surety.Position, x=some p ∧ p.cover.value=some true ∧ p.covered=some n ∧ 0<n := by
  cases x with
  | none => simp [characterize]
  | some p =>
    cases h : p.cover.value with
    | none => simp [characterize,h]
    | some b =>
      cases b <;> cases w : p.covered <;> simp [characterize,h,w]
      rename_i v
      by_cases e : v=n
      · subst n
        by_cases pos : v=0 <;> simp [pos,Nat.pos_iff_ne_zero]
      by_cases pos : v=0 <;> simp only [if_pos,if_neg,pos,Reason.live.injEq] <;>
        simp_all

theorem reason_iff (z i d) :
    duty z i=some d ↔
    dutyUnder .issued z i=some d ∧ ∃ n, reason z i=.live n := by
  rw [duty_iff,Required,←discharge_iff,←active_iff]
  simp only [dutyUnder]
  apply and_congr_right
  intro h
  rw [reason,h]
  cases a : supportBefore z d with
  | none => simp [activeBefore,a,characterize,Option.any]
  | some p =>
    simp only [positive,activeBefore,a,Option.any,Bool.and_eq_true,beq_iff_eq]
    cases u : p.covered <;> simp [u]

theorem separate (z i d) (h : discharge z i=some d) :
    dutyUnder .issued z i≠duty z i ↔ ¬ProtectedDischarge z d := by
  change discharge z i≠_ ↔ _
  rw [h,Ne,eq_comm,duty_iff,Required,←discharge_iff,h]
  simp

end Dogma.Repeat

namespace Dogma.Public
open Life Life.Ledger Revision Integrated Repeat Repeat.Common
def obligation (i : Integrated.Request) (v : Policy) (n : EventId) :=
  (evaluate (.prior i v) : Except Integrated.Error Integrated.Report).map
    fun z => (dutyUnder .issued z n,duty z n,reason z n)

theorem obligation_iff (i v n d w) :
    obligation i v n=.ok (some d,some d,w) ↔
    ∃ z, Integrated.Recorded i z ∧ z.passes v=true ∧
      PaidSelf z n d ∧ ProtectedDischarge z d ∧ reason z n=w := by
  simp only [obligation,prior,←and_assoc,←Integrated.graph]
  cases Integrated.evaluate i v with
  | error e => simp [Except.map]
  | ok z => simp [Except.map,dutyUnder,discharge_iff,duty_iff,Required,and_assoc]

theorem fullSeriesDuty (i v f d) (ok : series i v f=.ok (.ok d)) :
    ∃ z x n, evaluate (.prior i v)=.ok z ∧ Required z f.discharge x ∧ 0<n ∧
      obligation i v f.discharge=.ok (some x,some x,.live n) ∧
      f.costs.map Pair.Cost.source=Series.sources z x := by
  obtain ⟨z,r,s,h,_⟩ := (series_iff ..).mp ok
  obtain ⟨x,has,_,keys,_⟩ := (Series.inspect_iff ..).mp h
  obtain ⟨_,n,k⟩ := (reason_iff ..).mp has
  have q := (duty_iff ..).mp has
  have live : 0<n := by
    rw [reason,(discharge_iff ..).mpr q.1] at k
    obtain ⟨_,_,_,_,pos⟩ := (positive ..).mp k
    exact pos
  exact ⟨z,x,n,Integrated.graph.mpr ⟨r,s⟩,q,live,
    (obligation_iff ..).mpr ⟨z,r,s,q.1,q.2,k⟩,keys⟩

end Dogma.Public
