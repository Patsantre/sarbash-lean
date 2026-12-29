import Dogma.CessionBundleTrials
import Obligations.TransferDocuments
set_option autoImplicit false
namespace Dogma.Cession.Mail

inductive Reading where | writing | oralAlso
  deriving Repr, DecidableEq

structure Letter where
  about : Move
  fromParty : Person
  addressed : Person
  names : Person
  specific : Bool
  written : Bool
  sent : Moment
  reached : Option Moment
  deriving Repr, DecidableEq

def related (v : Reading) (m : Move) (x : Letter) :=
  x.about == m && (x.fromParty == m.old || x.fromParty == m.next) &&
  x.addressed == m.debtor && x.names == m.next && x.specific &&
    (v == Reading.oralAlso || x.written) && m.date.through x.sent

def Concerns (v : Reading) (m : Move) (x : Letter) :=
  x.about = m ∧ (x.fromParty=m.old ∨ x.fromParty=m.next) ∧
  x.addressed=m.debtor ∧ x.names=m.next ∧ x.specific=true ∧
    (v = .oralAlso ∨ x.written=true) ∧ m.date.through x.sent = true

theorem related_iff (v : Reading) (m : Move) (x : Letter) :
    related v m x = true ↔ Concerns v m x := by simp [related,Concerns,and_assoc]

def effective (v : Reading) (m : Move) (t : Moment) (x : Letter) :=
  related v m x && x.reached.any (fun d => x.sent.through d && d.through t)

def Effective (v : Reading) (m : Move) (t : Moment) (x : Letter) :=
  Concerns v m x ∧ ∃ d, x.reached=some d ∧ x.sent.through d=true ∧ d.through t=true

theorem effective_iff (v : Reading) (m : Move) (t : Moment) (x : Letter) :
    effective v m t x = true ↔ Effective v m t x := by
  cases h : x.reached <;> simp [effective,Effective,related_iff,Option.any,h]

inductive Proof where | confirmation | contract | other
  deriving Repr, DecidableEq
structure Paper where
  about : Move
  toParty : Person
  signer : Person
  offered : Proof
  establishes : Bool
  arrived : Moment
  deriving Repr, DecidableEq

def adequate (m : Move) (t : Moment) (p : Paper) :=
  p.about == m && p.toParty == m.debtor &&
    (p.offered != Proof.confirmation || p.signer == m.old) && p.establishes &&
    m.date.through p.arrived && p.arrived.through t

def Proves (m : Move) (t : Moment) (p : Paper) :=
  p.about=m ∧ p.toParty=m.debtor ∧ (p.offered ≠ .confirmation ∨ p.signer=m.old) ∧
  p.establishes=true ∧ m.date.through p.arrived=true ∧ p.arrived.through t=true

theorem adequate_iff (m : Move) (t : Moment) (p : Paper) :
    adequate m t p = true ↔ Proves m t p := by simp [adequate,Proves,and_assoc]

structure Box where
  view : Reading
  letters : List Letter
  evidence : List Paper
  deriving Repr, DecidableEq

def seen (b : Box) (t : Moment) (m : Move) :=
  b.letters.any (effective b.view m t)

def clear (b : Box) (t : Moment) (m : Move) :=
  b.letters.any (fun x => effective b.view m t x && x.fromParty == m.old) ||
    b.evidence.any (adequate m t)

theorem notified (b : Box) (t : Moment) (m : Move) :
    seen b t m = true ↔ ∃ x ∈ b.letters, Effective b.view m t x := by
  simp [seen,List.any_eq_true,effective_iff]

theorem established (b : Box) (t : Moment) (m : Move) :
    clear b t m = true ↔
    (∃ x ∈ b.letters, Effective b.view m t x ∧ x.fromParty=m.old) ∨
      ∃ p ∈ b.evidence, Proves m t p := by
  simp [clear,List.any_eq_true,effective_iff,adequate_iff]

def wait (b : Box) (t : Moment) (m : Move) :=
  seen b t m && !clear b t m

theorem delay_iff (b : Box) (t : Moment) (m : Move) :
    wait b t m = true ↔
    (∃ x ∈ b.letters, Effective b.view m t x) ∧
    (∀ x ∈ b.letters, Effective b.view m t x → x.fromParty ≠ m.old) ∧
    (∀ p ∈ b.evidence, ¬Proves m t p) := by
  simp [wait,notified]
  intro _ _ _
  rw [show clear b t m = false ↔ ¬clear b t m = true by cases clear b t m <;> simp,established]
  simp

theorem no_wait (b : Box) (t : Moment) (m : Move) (x : Letter)
    (hx : x ∈ b.letters) (e : Effective b.view m t x) (old : x.fromParty = m.old) :
    wait b t m = false := by
  have a := (established ..).mpr (Or.inl ⟨x,hx,e,old⟩)
  simp [wait,a]

def collision (b : Box) (t : Moment) (ms : List Move) :=
  ms.any fun m => b.letters.any (fun x => effective b.view m t x && x.reached == some t)

theorem tie_iff (b : Box) (t : Moment) (ms : List Move) :
    collision b t ms = true ↔
      ∃ m ∈ ms, ∃ x ∈ b.letters, Effective b.view m t x ∧ x.reached=some t := by
  simp [collision,List.any_eq_true,effective_iff]
end Dogma.Cession.Mail
