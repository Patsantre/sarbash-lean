import Dogma.WaitingHistoryLedger



set_option autoImplicit false
namespace Dogma.WaitingHistory
open Verification Verification.CitizenWait Verification.CitizenWait.Share
open Verification.CitizenWait.Share.Ranges Verification.CitizenWait.Share.Ranges.Presented
open Company.Hold (Step)
open Redress.Delay (openAt lateDebt debtor_iff)

structure Book where
  paper : Paper
  reading : Reading
  needReady : Bool
  file : File
  receipts : Log
  gaps : List Gap
  statements : List Conduct



structure Decision where
  potential : Finding
  testimony : Evidence
  protection : Option Bool
  deriving DecidableEq, Repr

def Book.dates (h : Book) (s : Bool) (t : Moment) := calendar h.file h.receipts s t

def Permitted (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  openAt (h.dates s t) n t = true ∧ Entitled h.reading h.file n t

def Grounds (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  Permitted h n s t ∧ (h.needReady = true → Ready h.file h.gaps t)

def Attested (h : Book) (n : Nat) (t : Moment) :=
  ¬ Statements.Conflict h.file n t h.statements ∧
  ∃ c ∈ h.statements, Current h.file n t c

def AtIssue (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  Attested h n t ∧ Overdue (h.dates s t) n t

def Testimony (h : Book) (n : Nat) (t : Moment) : Evidence → Prop
  | .yes => Attested h n t
  | .conflict => Statements.Conflict h.file n t h.statements
  | .unknown => ¬ ∃ z, Statements.Says h.file n t h.statements z
  | .no => ¬ Statements.Conflict h.file n t h.statements ∧
      (∃ z, Statements.Says h.file n t h.statements z) ∧
      ¬ Statements.Says h.file n t h.statements (true,true)

theorem testimony_iff (h n t e) :
    Statements.account h.file n t h.statements = e ↔ Testimony h n t e := by
  cases e
  · exact Statements.silence ..
  · exact Statements.affirmative ..
  · exact Statements.negative ..
  · exact Statements.dispute ..

def Protection (h : Book) (n : Nat) (s : Bool) (t : Moment) : Option Bool → Prop
  | none => ¬AtIssue h n s t
  | some z => AtIssue h n s t ∧ (z = true ↔ Grounds h n s t)

def Law (h : Book) (n : Nat) (s : Bool) (t : Moment) (a : Decision) :=
  Balances h.file.p.bond.units (total h.file s t h.receipts) a.potential.money ∧
  ((Permitted h n s t ∧ a.potential.steps = [.defer,.ask .fromPrincipal,.ask .sealed]) ∨
   (¬Permitted h n s t ∧ a.potential.steps = [])) ∧
  (∃ z, a.potential.delay = some z ∧
     (z = true ↔ Overdue (h.dates s t) n t ∧ ¬Grounds h n s t)) ∧
  Testimony h n t a.testimony ∧ Protection h n s t a.protection

def actions (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  if openAt (h.dates s t) n t then menu (focus h.reading h.file n) t else []

def shield (h : Book) (n : Nat) (t : Moment) :=
  canDefer (focus h.reading h.file n) t && (!h.needReady || ready h.file h.gaps t)

def forecast (h : Book) (n : Nat) (s : Bool) (t : Moment) : Finding :=
  ⟨funds h.file h.receipts s t, actions h n s t,
    some (lateDebt (h.dates s t) n t && !shield h n t)⟩

def rule (h : Book) (n : Nat) (s : Bool) (t : Moment) : Decision :=
  let e := Statements.account h.file n t h.statements
  ⟨forecast h n s t,e,
   if e == .yes && lateDebt (h.dates s t) n t then some (shield h n t) else none⟩

theorem actions_iff (h n s t xs) :
    actions h n s t = xs ↔
    (Permitted h n s t ∧ xs = [.defer,.ask .fromPrincipal,.ask .sealed]) ∨
    (¬Permitted h n s t ∧ xs = []) := by
  unfold actions Permitted
  split
  next o =>
    rw [CitizenWait.steps_iff,Steps,Ranges.right_iff]
    simp [o]
  next o => simp [o,eq_comm]

theorem step_iff (h n s t) (m : Step) :
    m ∈ actions h n s t ↔ Permitted h n s t ∧
      (m = .defer ∨ m = .ask .fromPrincipal ∨ m = .ask .sealed) := by
  rcases (actions_iff h n s t _).mp rfl with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]

theorem due_iff (h : Book) (n s t) :
    lateDebt (h.dates s t) n t = true ↔ Overdue (h.dates s t) n t := debtor_iff ..

theorem shield_iff (h n s t) (due : Overdue (h.dates s t) n t) :
    shield h n t = true ↔ Grounds h n s t := by
  simp only [shield,Grounds,Permitted,due.1,true_and,Bool.and_eq_true,canDefer_iff,
    Ranges.right_iff,←ready_iff]
  cases h.needReady <;> simp

theorem delay_iff (h n s t) :
    (lateDebt (h.dates s t) n t && !shield h n t) = true ↔
    Overdue (h.dates s t) n t ∧ ¬Grounds h n s t := by
  by_cases d : Overdue (h.dates s t) n t
  · rw [←shield_iff h n s t d]
    simp [due_iff,d]
  · simp [due_iff,d]

theorem protection_iff (h n s t z) : (rule h n s t).protection = z ↔ Protection h n s t z := by
  have key : (Statements.account h.file n t h.statements == .yes &&
      lateDebt (h.dates s t) n t) = true ↔ AtIssue h n s t := by
    simp only [Bool.and_eq_true,beq_iff_eq,Statements.affirmative,due_iff,AtIssue,Attested]
  simp only [rule]
  by_cases a : AtIssue h n s t
  · rw [if_pos (key.mpr a)]
    cases z with
    | none => simp [Protection,a]
    | some z =>
      simp only [Protection,a,true_and,Option.some.injEq,←shield_iff h n s t a.2]
      exact ⟨fun e => by rw [e],fun e => (Bool.eq_iff_iff.mpr e).symm⟩
  · rw [if_neg (mt key.mp a)]
    cases z <;> simp [Protection,a]

theorem rule_iff (h n s t a) : rule h n s t = a ↔ Law h n s t a := by
  cases a with
  | mk y e p =>
    cases y with
    | mk money steps delay =>
      have equality : ∀ (x : Option Bool) (d : Bool), some d = x ↔
          ∃ z, x = some z ∧ (z = true ↔ d = true) := by
        intro x d
        cases x <;> simp [←Bool.eq_iff_iff,eq_comm]
      simp only [Law,←settle_iff,←actions_iff,←delay_iff,←equality,←testimony_iff,
        ←protection_iff,rule,forecast,funds,Decision.mk.injEq,Finding.mk.injEq,and_assoc]

end Dogma.WaitingHistory
