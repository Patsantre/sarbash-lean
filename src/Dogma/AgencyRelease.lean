import Dogma.AgencyPrefix
import Dogma.AgencyPosted
import Dogma.FinancialRelease
import Dogma.EventKeys


set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Redress.Release.Postings
open Agency.Posted Agency.Ledger

structure Money where
  receiver : Recipient.File
  paths : List Leg
  deriving Repr,DecidableEq

structure EvidenceBook where
  fine : Money
  loss : Money
  deriving Repr,DecidableEq

def raw (m : Money) := rows m.paths
def moves (v : Recipient.Reading) (m : Money) := entries v m.receiver m.paths
def goods (v m t) := total v (m : Money).receiver m.paths t

def forDebt (b : Bond) (s : Moment) (m : Money) :=
  m.receiver.bond==b && Agency.Posted.valid m.receiver m.paths && (raw m).all (s.through ·.time)

def Identified (b : Bond) (s : Moment) (m : Money) :=
  m.receiver.bond=b ∧ Proven m.receiver m.paths ∧ ∀ y∈raw m,s.through y.time=true

theorem named (b s m) : forDebt b s m=true ↔ Identified b s m := by
  simp [forDebt,Identified,Agency.Posted.valid_iff,List.all_eq_true,and_assoc]

def charge (x : File) := component x x.fineId x.fine
def loss (x : File) := component x x.lossId x.separateLoss
def originals (a : EvidenceBook) := arrange (raw a.fine++raw a.loss)
def postings (v : Recipient.Reading) (a : EvidenceBook) := arrange (moves v a.fine++moves v a.loss)
def linked (x : File) (a : EvidenceBook) :=
  x.fineId != x.lossId && forDebt (charge x) x.incident.event a.fine &&
  forDebt (loss x) x.incident.event a.loss && EventKeys.disjoint (raw a.fine) (raw a.loss)

def Both (x : File) (a : EvidenceBook) :=
  x.fineId≠x.lossId ∧ Identified (charge x) x.incident.event a.fine ∧
  Identified (loss x) x.incident.event a.loss ∧
  ∀ y∈raw a.fine,∀ z∈raw a.loss,y.uid≠z.uid

theorem exact (x a) : linked x a=true ↔ Both x a := by
  simp [linked,Both,named,EventKeys.disjoint_iff,and_assoc]

theorem ids (v b s m e) (h : Identified b s m) (g : e∈moves v m) :
    Qualifies b e ∧ s.through e.time=true := by
  rw [←h.1]
  exact ⟨(source v _ _ h.2.1 e g).1,date v _ _ _ h.2.1 h.2.2 e g⟩

theorem other (v b s m t) (h : Identified b s m)
    (c : Bond) (d : c.key≠b.key) :
    volume c t (moves v m)=0 := by
  have w : ∀ y∈moves v m,c.direct y=false := by
    intro y e
    apply Bool.eq_false_iff.mpr
    intro a
    exact d (((direct_iff ..).mp a).2.1.symm.trans (ids v b s m y h e).1.2.1)
  generalize (moves v m)=xs at w ⊢
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [volume,w y (by simp),ih (fun z a => w z (List.mem_cons_of_mem _ a))]

theorem same (v b s m t) (h : Identified b s m) :
    volume b t (moves v m)=goods v m t := by
  rw [←h.1]
  exact (Agency.Posted.paid v _ _ _ h.2.1).1

theorem fromEvent (v x a) (h : Both x a) (y) (e : y∈postings v a) :
    x.incident.event.through y.time=true ∧
    (Qualifies (charge x) y ∨ Qualifies (loss x) y) := by
  rw [postings,orderedSet,combined] at e
  rcases e with u|u
  · have q := ids v _ _ _ y h.2.1 u
    exact ⟨q.2,.inl q.1⟩
  · have q := ids v _ _ _ y h.2.2.1 u
    exact ⟨q.2,.inr q.1⟩

theorem noEarlier (s : Moment) (xs : List Pay) (b t)
    (h : ∀ y∈xs,s.through y.time=true) :
    volume b t (xs.filter (fun e => s.through e.time))=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp [volume,h e (by simp),ih (fun y u => h y (List.mem_cons_of_mem _ u))]

def computed (v : Recipient.Reading) (x : File) (a : EvidenceBook) (t : Moment) :=
  Release.Ledger.mk x.fine x.separateLoss (goods v a.fine t) (goods v a.loss t)

theorem amounts (v x a t) (h : Both x a) :
    ledger x t (postings v a)=computed v x a t := by
  have g := fun y e => (fromEvent v x a h y e).1
  change Release.Ledger.mk _ _ (volume (charge x) t _) (volume (loss x) t _)=_
  rw [noEarlier _ _ _ _ g,noEarlier _ _ _ _ g,postings,aggregate,aggregate,
      appended,appended,same _ _ _ _ _ h.2.1,same _ _ _ _ _ h.2.2.1,
      other v _ _ _ t h.2.1 (loss x) (Ne.symm h.1),other v _ _ _ t h.2.2.1 (charge x) h.1]
  simp [computed]

def cutMoney (m : Money) (t : Moment) := {m with paths:=known m.paths t}
def portion (a : EvidenceBook) (t : Moment) : EvidenceBook :=
  ⟨cutMoney a.fine t,cutMoney a.loss t⟩
def parents (a : EvidenceBook) (t : Moment) := anchored a.fine.paths t && anchored a.loss.paths t
def Parents (a : EvidenceBook) (t : Moment) := Anchored a.fine.paths t ∧ Anchored a.loss.paths t

theorem parents_iff (a t) : parents a t=true ↔ Parents a t := by
  simp [parents,Parents,anchored_iff]

theorem retained (a t e) (h : Parents a t) :
    e∈originals (portion a t) ↔ e∈originals a ∧ e.time.through t=true := by
  simp only [originals,orderedSet,combined,raw,portion,cutMoney,available _ _ _ h.1,
    available _ _ _ h.2,or_and_right]

theorem noLater (v x a t e) (h : Both x (portion a t)) (m : e∈postings v (portion a t)) :
    e.time.through t=true := by
  rw [postings,orderedSet,combined] at m
  rcases m with u|u
  · obtain ⟨y,j,_,eq,_⟩ := (source v _ _ h.2.1.2.1 e u).2
    rw [eq]
    exact (throughDate _ _ _ j).2
  obtain ⟨y,j,_,eq,_⟩ := (source v _ _ h.2.2.1.2.1 e u).2
  rw [eq]
  exact (throughDate _ _ _ j).2

def decision (v x a t r d) :=
  if Trace.ordered (allBefore (originals a) t) && parents a t && linked x (portion a t) then
    released r d x t (postings v (portion a t)) else Evidence.conflict

theorem answers (v x a t r d z) : (decision v x a t r d).allows z=true ↔
    Trace.Admissible (allBefore (originals a) t) ∧ Parents a t ∧ Both x (portion a t) ∧
    Permitted x t (postings v (portion a t)) ∧
    ∃ b,x.coverage.allows b=true ∧
      (ordinary x.arrangement x.incident x.main && whole r d (computed v x (portion a t) t) && b)=z := by
  by_cases k : Trace.Admissible (allBefore (originals a) t)
  · by_cases j : Parents a t
    · by_cases h : Both x (portion a t)
      · simp [decision,Trace.ordered_iff,k,parents_iff,j,exact,h,versions,amounts _ _ _ _ h]
      · simp [decision,Trace.ordered_iff,k,parents_iff,j,exact,h,Evidence.allows]
    simp [decision,Trace.ordered_iff,k,parents_iff,j,Evidence.allows]
  simp [decision,Trace.ordered_iff,k,Evidence.allows]

theorem sameView (v x a b t r d) (u : Parents a t) (w : Parents b t)
    (i : Trace.Admissible (allBefore (originals a) t))
    (j : Trace.Admissible (allBefore (originals b) t)) (e : portion a t=portion b t) :
    decision v x a t r d=decision v x b t r d := by
  simp [decision,Trace.ordered_iff,i,j,parents_iff,u,w,e]

end Dogma.Redress.Release.Postings
