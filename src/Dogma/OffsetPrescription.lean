import Dogma.OffsetOpinionViews
import Obligations.TransferredRights
set_option autoImplicit false
namespace Dogma.Offset.Hearing.Opinion.Limit
open Obligations.ClaimTransfer (ExerciseTerms Enforceability)



def mode (u : Prescription) : Policy := {view:={expiry:=u}}

theorem barredActive (u d x t r) (recv : d.d.notice.what.received=some r)
    (old : barred d.d.active r=true) : debit (mode u) d x t=0 := by
  rw [← not_positive,effect]
  simp [Ground,Test,mode,file,recv,point,adjusted,operative,Clear,←barred_iff,old]

theorem both (d x t r) (recv : d.d.notice.what.received=some r) :
    Ground (mode .both) d x t ↔
    Ground (mode .author) d x t ∧ barred d.d.passive r=false := by
  cases h : barred d.d.passive r <;>
    simp [Ground,Test,mode,file,recv,point,adjusted,operative,Clear,←barred_iff,h]

theorem personal (d x t r) (recv : d.d.notice.what.received=some r)
    (old : barred d.d.passive r=true) (ok : 0<debit (mode .author) d x t) :
    d.d.active.b.creditor=d.d.passive.b.debtor ∧ barred d.d.active r=false := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,k,arr,_,_,_,_,clear⟩,_,_⟩ := (effect ..).mp ok
  cases Option.some.inj (arr.symm.trans recv)
  simpa [Clear,mode,file,adjusted,point,operative,←barred_iff,old] using
    And.intro clear.2.2.2.2.2 clear.2.2.2.2.1

theorem narrow (d x t r) (recv : d.d.notice.what.received=some r) :
    debit (mode .both) d x t =
      if barred d.d.passive r then 0 else debit (mode .author) d x t := by
  cases g : barred d.d.passive r with
  | true =>
    simp only [if_true]
    rw [←not_positive,effect,both _ _ _ _ recv]
    simp [g]
  | false =>
    have u : verdict (mode .both) (file d x) t=.yes ↔ verdict (mode .author) (file d x) t=.yes := by
      rw [grounds,grounds,both _ _ _ _ recv];simp [g]
    by_cases k : verdict (mode .both) (file d x) t=.yes
    · simp [debit,k,u.mp k]
    · simp [debit,k,mt u.mpr k]

theorem exactly (d x t r) (recv : d.d.notice.what.received=some r) :
    read (mode .author) d x t ≠ read (mode .both) d x t ↔
      barred d.d.passive r=true ∧ 0<debit (mode .author) d x t := by
  unfold read
  rw [narrow _ _ _ _ recv]
  cases barred d.d.passive r
  · simp
  · simp only [if_true,true_and]
    constructor
    · intro ne
      exact Nat.pos_of_ne_zero (fun e => ne (congrArg (statement d x t) e))
    · intro k same
      exact (Nat.ne_of_gt k) (congrArg Result.net same)





def Dispute (e : ExerciseTerms) (day : Nat) :=
  ∃ p, e.pleadedOn=some p ∧ p≤day

def Ready (e : ExerciseTerms) (day : Nat) :=
  e.condition=none ∧ ∃ w,e.maturity.schedule e.calendar day=.determined w ∧ w.last≤day

theorem court (e : ExerciseTerms) (day : Nat) (ready : Ready e day) :
    (e.onDay day=.timeBarred ↔ (∃ b,e.firstDayTimeBarred=some b ∧ b≤day) ∧ Dispute e day) ∧
    (e.onDay day=.enforceable ↔ ¬ ((∃ b,e.firstDayTimeBarred=some b ∧ b≤day) ∧ Dispute e day)) := by
  obtain ⟨m,w,a,b⟩ := ready
  cases k : e.firstDayTimeBarred <;> cases h : e.pleadedOn <;>
    simp [Obligations.ClaimTransfer.ExerciseTerms.onDay,Id.run,m,a,Nat.not_lt_of_ge b,
      Option.any,Dispute,k,h] <;> split <;> simp_all <;> omega

theorem comparison (e : ExerciseTerms) (d x t) (last day i j : Nat) (ready : Ready e day)
    (shared : e.firstDayTimeBarred=some (last+1))
    (offset : d.d.active.expiry=some ⟨last,i⟩)
    (recv : d.d.notice.what.received=some ⟨day,j⟩) (late : last<day) :
    (∀ u,debit (mode u) d x t=0) ∧ (e.onDay day=.timeBarred ↔ Dispute e day) ∧
    (e.onDay day=.enforceable ↔ ¬Dispute e day) := by
  refine ⟨fun u => barredActive _ _ _ _ _ recv ?_,?_⟩
  · simp [barred,offset,Option.any,Moment.earlier,late]
  · have h : ∃ b,e.firstDayTimeBarred=some b ∧ b≤day := ⟨_,shared,late⟩
    simpa only [h,true_and] using court e day ready
end Dogma.Offset.Hearing.Opinion.Limit
