import Dogma.InboxReport




set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 1600
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)

inductive Reading where
  | shared | separate
  deriving DecidableEq, Repr

def basic (v : Reading) (r : Repeat.Reading) (w : Facts) : Rights :=
  match v with
  | .shared => decideRights r w
  | .separate => ⟨w.noRetention,Grounds.personal r w⟩

def Initial (v : Reading) (r : Repeat.Reading) (w : Facts) (p : Rights) :=
  (p.refund=true ↔ w.noRetention=true) ∧
  (p.regress=true ↔ (v=.separate ∨ w.noRetention=true) ∧ Grounds.Independent r w)

theorem basic_iff (v r w p) : basic v r w=p ↔ Initial v r w p := by
  cases v with
  | shared =>
    rw [basic,rights_iff,Initial]
    rw [iff_false_intro (show Reading.shared≠.separate by decide), false_or]
    exact Iff.rfl
  | separate =>
    obtain ⟨a,b⟩ := p
    simp only [basic,Initial,Rights.mk.injEq,true_or,true_and]
    rw [←Grounds.personal_iff,←Bool.eq_iff_iff,←Bool.eq_iff_iff]
    exact and_congr eq_comm eq_comm

theorem change (r w) :
    basic .shared r w ≠ basic .separate r w ↔
      w.noRetention=false ∧ Grounds.Independent r w := by
  have e : (basic .shared r w).regress=true ↔
      w.noRetention=true ∧ Grounds.Independent r w := ((rights_iff r w (basic .shared r w)).mp rfl).2
  have f : (basic .shared r w).refund=w.noRetention := rfl
  generalize h : basic .shared r w=p at *
  obtain ⟨a,b⟩ := p
  change a=w.noRetention at f
  subst a
  simp only [basic,Rights.mk.injEq,true_and,←Grounds.personal_iff] at e ⊢
  cases g : w.noRetention <;> cases t : Grounds.personal r w <;> cases b <;>
    simp [g,t] at e ⊢



def retained (h : Common.History) (q : Plan) (w : Facts) :=
  !w.noRetention && h.pick q.election==some .repeatRegress

inductive Consequence where
  | regular (a : Outcome)
  | retention
  deriving Repr, DecidableEq

def decision (h : Common.History) (q : Plan) (w : Facts) (p : Rights) :=
  if retained h q w then
    if h.permitted q.election p && h.returned==0 then Consequence.retention
    else .regular .incompatible
  else .regular (assess h q p)

def Agrees (h : Common.History) (q : Plan) (w : Facts) (p : Rights) (o : Consequence) :=
  if w.noRetention=false ∧ h.pick q.election=some .repeatRegress then
    h.permitted q.election p=true ∧ h.returned=0 ∧ o=.retention
  else o=.regular (assess h q p) ∧ assess h q p≠.incompatible

theorem decision_iff (h q w p o) :
    decision h q w p=o ∧ o≠.regular .incompatible ↔ Agrees h q w p o := by
  by_cases b : w.noRetention=false ∧ h.pick q.election=some .repeatRegress
  · rw [Agrees,if_pos b]
    have e : retained h q w=true := by simp [retained,b]
    cases a : h.permitted q.election p <;> by_cases z : h.returned=0 <;>
      simp [decision,e,z,a] <;> first | exact Eq.symm | constructor <;> first | rintro ⟨rfl,_⟩;rfl | rintro rfl;exact ⟨rfl,by simp⟩
  · have e : retained h q w=false := by
      apply Bool.eq_false_iff.mpr
      simpa [retained] using b
    rw [Agrees,if_neg b]
    simp [decision,e]
    constructor <;> rintro ⟨rfl,k⟩ <;> exact ⟨rfl,by simpa using k⟩

theorem sharedDecision (h q) (w : Facts) (p : Rights) (no : w.noRetention=false → p.regress=false) :
    decision h q w p=.regular (assess h q p) := by
  unfold decision
  split
  · next b =>
    simp only [retained,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at b
    have denied : h.permitted q.election p=false := by
      simp [Common.History.permitted,b.2,no b.1]
    simp [denied,assess]
  · rfl

theorem back (h q w p d c n r) :
    decision h q w p=.regular (.due d c n r) ↔
    w.noRetention=true ∧ Supported h q p d c n r := by
  constructor
  · intro a
    unfold decision at a
    split at a
    · split at a <;> cases a
    · next f =>
      have yes := (assess_iff ..).mp (Consequence.regular.inj a)
      refine ⟨?_,yes⟩
      have pick := yes.1
      cases t : w.noRetention
      · simp [retained,t,pick] at f
      · rfl
  · rintro ⟨g,y⟩
    simp [decision,retained,g,(assess_iff ..).mpr y]

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
