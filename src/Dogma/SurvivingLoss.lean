import Dogma.LateAfter




set_option autoImplicit false

namespace Dogma.Accepted.SurvivingLoss
open Redress Redress.Delay

abbrev Wire := Item Accepted.Sum
abbrev Finding := State × Fault.Result × Option Bond

structure Request where
  file : File
  fault : Fault.File
  record : Edge.Record
  deriving Repr, DecidableEq

def Request.withRows (q : Request) (xs : List Wire) : Request :=
  {q with file := {q.file with awards := xs}}

def Request.core (q : Request) : File := {q.file with awards := []}


def assess (q : Request) (t : Moment) : Option Finding :=
  if entered q.file t then After.review q.core t q.fault q.record else none

def Scope (q : Request) (t : Moment) : Prop :=
  Frame q.file t ∧ After.DeliveryAt q.core t ∧
  q.fault.breach.debt = q.file.order.claim ∧
  q.fault.breach.event = q.file.order.due ∧ q.fault.breach.kind = .missing

def Verdict (q : Request) (t : Moment) (v : Fault.Result) : Prop :=
  (After.Later q.fault ∧ Fault.resolve .business .text q.fault t = v) ∨
  (¬After.Later q.fault ∧ v = .inconsistent)



def Title (q : Request) (t : Moment) (v : Fault.Result) (b : Bond) : Prop :=
  After.Later q.fault ∧
  Edge.Established (After.calendar q.file) (After.period q.file) q.fault t q.record ∧
  Fault.resolve .business .text q.fault t = v ∧ Fault.liable v = .yes ∧
  Redress.Interest q.fault.breach t q.record.damage ∧
  q.record.damage.id ≠ q.file.order.claim.key ∧
  newDuty q.fault.breach q.record.damage = b

theorem finding_iff (q t s v) :
    (∃ o, assess q t = some (s,v,o)) ↔ s = .ended ∧ Scope q t ∧ Verdict q t v := by
  have st : After.acceptedLate q.core t = true → classify .acceptance q.core true = .ended :=
    fun h => (After.ended ((After.accepted_iff ..).mp h)).1
  unfold assess After.review Scope Verdict
  change _ ↔ s = .ended ∧
    (Frame q.file t ∧ After.DeliveryAt q.core t ∧ q.fault.breach.debt = q.core.order.claim ∧
      q.fault.breach.event = q.core.order.due ∧ q.fault.breach.kind = .missing) ∧ _
  simp only [← entered_iff, ← After.accepted_iff, ← After.subsequent_iff]
  by_cases f : entered q.file t = true
  · by_cases h : After.acceptedLate q.core t = true
    · rw [if_pos f]
      split
      · next a =>
        simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at a
        by_cases k : After.subsequent q.fault = true <;>
          simp [f,h,st h,a.2.1,a.2.2.1,a.2.2.2,k,eq_comm]
      · next a =>
        simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at a
        simp [f,h] at a ⊢
        exact fun _ d u k => (a d u k).elim
    · simp [f,h]
  · simp [f]

theorem award_iff (q t s v b) :
    assess q t = some (s,v,some b) ↔ s = .ended ∧ Scope q t ∧ Title q t v b := by
  constructor
  · intro h
    obtain ⟨e,k,_⟩ := (finding_iff ..).mp ⟨_,h⟩
    subst s
    rw [assess,if_pos ((entered_iff ..).mpr k.1)] at h
    exact ⟨rfl,k,((After.award ..).mp h).2⟩
  · rintro ⟨rfl,k,w⟩
    rw [assess,if_pos ((entered_iff ..).mpr k.1)]
    exact (After.award ..).mpr ⟨k.2.1,w⟩

theorem noAward_iff (q t s v) :
    assess q t = some (s,v,none) ↔
      s = .ended ∧ Scope q t ∧ Verdict q t v ∧ ¬∃ b, Title q t v b := by
  constructor
  · intro h
    obtain ⟨e,k,w⟩ := (finding_iff ..).mp ⟨_,h⟩
    refine ⟨e,k,w,?_⟩
    rintro ⟨b,j⟩
    have z := (award_iff q t s v b).mpr ⟨e,k,j⟩
    rw [h] at z
    cases z
  · rintro ⟨e,k,w,n⟩
    obtain ⟨_|b,h⟩ := (finding_iff q t s v).mpr ⟨e,k,w⟩
    · exact h
    · exact False.elim (n ⟨b,((award_iff ..).mp h).2.2⟩)

theorem outside_iff (q t) : assess q t = none ↔ ¬Scope q t := by
  constructor
  · intro e k
    have w : ∃ v, Verdict q t v := by
      by_cases p : After.Later q.fault
      · exact ⟨_,.inl ⟨p,rfl⟩⟩
      · exact ⟨_,.inr ⟨p,rfl⟩⟩
    obtain ⟨v,g⟩ := w
    obtain ⟨o,h⟩ := (finding_iff q t .ended v).mpr ⟨rfl,k,g⟩
    rw [e] at h
    cases h
  · intro k
    cases h : assess q t with
    | none => rfl
    | some z =>
      obtain ⟨s,v,o⟩ := z
      exact False.elim (k ((finding_iff ..).mp ⟨o,h⟩).2.1)



theorem original {q t s v o} (h : assess q t = some (s,v,o)) :
    s = .ended ∧ classify .acceptance q.file true = .ended ∧
    Completion.read .delivery q.file t = [.noConclusion] ∧
    q.file.order.due.earlier q.file.goods.act.time = true ∧
    q.file.decision.what.finalReceipt = .yes := by
  obtain ⟨e,k,_⟩ := (finding_iff ..).mp ⟨o,h⟩
  obtain ⟨_,_,_,_,_,_,_,late,_,final⟩ := k.2.1
  have r := After.ended k.2.1
  exact ⟨e,no_revival _ _ _ r.1 q.file.awards,r.2.2,late,final⟩

theorem distinctRight {q t s v b} (h : assess q t = some (s,v,some b)) :
    b.key ≠ q.file.order.claim.key ∧ b.source = q.file.order.claim.key ∧
    b.debtor = q.file.order.claim.debtor ∧ b.creditor = q.file.order.claim.creditor ∧
    b.object = .money q.record.damage.currency ∧ b.units = q.record.damage.units ∧
    0 < b.units ∧ b.deal = q.file.order.claim.deal ∧
    b.basis = .derived q.file.order.claim.key ∧ b.key = q.record.damage.id := by
  obtain ⟨_,k,j⟩ := (award_iff ..).mp h
  rw [assess, if_pos ((entered_iff ..).mpr k.1)] at h
  obtain ⟨_,i,r,d,c,m,n,p⟩ := After.separate h
  obtain ⟨_,_,_,_,w,_,eq⟩ := j
  have same := k.2.2.1
  refine ⟨i,r,d,c,m,n,p,?_,?_,?_⟩
  · rw [←eq]
    exact w.2.2.1.trans (congrArg Bond.deal same)
  · rw [←eq,newDuty,same]
  · rw [←eq]; rfl

theorem otherOriginal (q : Request) (t : Moment) (g : q.file.otherGround = true) :
    classify .acceptance q.file true = .noConclusion ∧ assess q t = none := by
  refine ⟨by simp [classify,g],(outside_iff ..).mpr ?_⟩
  intro k
  have h : q.file.otherGround = false := k.2.1.2.2.2.2.2.2.1
  exact Bool.noConfusion (g.symm.trans h)


theorem oldNonempty (f : File) (t : Moment) (a : Fault.File) (x : Edge.Record)
    (h : f.awards ≠ []) : After.review f t a x = none := by
  have g : ¬After.acceptedLate f t = true := by
    rw [After.accepted_iff]
    rintro ⟨_,_,_,_,_,_,_,_,w,_⟩
    exact h w
  simp [After.review,g]

theorem emptyProjection (q : Request) (t : Moment) (h : q.file.awards = []) :
    assess q t = After.review q.file t q.fault q.record := by
  have e : q.core = q.file := by unfold Request.core; rw [← h]
  rw [assess,e]
  split
  · rfl
  · next k => simp [After.review,After.acceptedLate,k]

end Dogma.Accepted.SurvivingLoss
