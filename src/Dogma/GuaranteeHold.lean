import Dogma.GuaranteeAllocation



set_option autoImplicit false
namespace Dogma.Guarantee.Pause
inductive Ground where | paper | trigger | validity | acceptance | other deriving DecidableEq, Repr
inductive Construction where | enumerated | antecedent deriving DecidableEq, Repr
inductive Outlook where | now | hindsight deriving DecidableEq, Repr
structure Basis where
  ground : Ground
  positive : Bool
  known : Moment
  reasonable : Option Bool
  confirmed : Option Bool

def sign (v : Construction) (g : Ground) (positive : Bool) : Bool :=
  match g with
  | .other => false
  | .acceptance => positive
  | _ => if v=.enumerated then !positive else positive

def candidate (v : Construction) (start : Moment) (b : Basis) :=
  sign v b.ground b.positive && b.known.through start
def certain (v : Construction) (r : Outlook) (start : Moment) (b : Basis) :=
  candidate v start b && b.reasonable==some true && (r==Outlook.now || b.confirmed==some true)
def possible (v : Construction) (r : Outlook) (start : Moment) (b : Basis) :=
  candidate v start b && b.reasonable != some false && (r==Outlook.now || b.confirmed != some false)
inductive Support where | yes | no | unknown deriving Repr, DecidableEq
def support (v : Construction) (r : Outlook) (start : Moment) (bs : List Basis) :=
  if bs.any (certain v r start) then Support.yes
  else if bs.any (possible v r start) then .unknown else .no

theorem sign_iff (x : Ground) (p : Bool) :
    sign .enumerated x p=true ↔
      ((x=.paper ∨ x=.trigger ∨ x=.validity) ∧ p=false) ∨ (x=.acceptance ∧ p=true) := by
  cases x <;> cases p <;> decide
theorem support_iff (v r start bs) :
    support v r start bs=.yes ↔
    ∃ b ∈ bs, sign v b.ground b.positive=true ∧ b.known.through start=true ∧
      b.reasonable=some true ∧ (r=.now ∨ b.confirmed=some true) := by
  have h : support v r start bs=.yes ↔ bs.any (certain v r start)=true := by
    unfold support
    split <;> simp_all
    split <;> simp <;> assumption
  rw [h]
  simp [List.any_eq_true,certain,candidate,and_assoc]
theorem unknown_iff (v r start bs) :
    support v r start bs=.unknown ↔
    (∀ b ∈ bs, certain v r start b=false) ∧ ∃ b ∈ bs, possible v r start b=true := by
  have h : support v r start bs=.unknown ↔
      bs.any (certain v r start)=false ∧ bs.any (possible v r start)=true := by
    cases a : bs.any (certain v r start) <;> cases e : bs.any (possible v r start) <;> simp [support,a,e]
  have e : bs.any (certain v r start)=false ↔ ¬bs.any (certain v r start)=true := by
    cases bs.any (certain v r start) <;> decide
  rw [h,e]
  simp [List.any_eq_true]

structure Suspension where
  start : Moment
  duration : Nat
  release : Option Moment
  grounds : List Basis
def granted (v r) (s : Suspension) :=
  support v r s.start s.grounds == Support.yes && decide (0<s.duration ∧ s.duration≤7)
def resume (s : Suspension) : Moment := ⟨s.start.day+(min 7 s.duration)+1,0⟩
def running (s : Suspension) (t : Moment) :=
  s.start.through t && t.earlier (resume s) && s.release.all (fun x => t.earlier x)
def lawful (s : Suspension) (t : Moment) := granted .enumerated .now s && running s t
theorem lawful_iff (s t) : lawful s t=true ↔
    support .enumerated .now s.start s.grounds=.yes ∧ 0<s.duration ∧ s.duration≤7 ∧
    s.start.through t=true ∧ t.earlier (resume s)=true ∧ (∀ x,s.release=some x → t.earlier x=true) := by
  cases a : s.release <;> simp [lawful,granted,running,a,Option.all,and_assoc]
theorem capped (s t) (h : lawful s t=true) : t.day ≤ s.start.day+7 := by
  have e := ((lawful_iff s t).mp h).2.2.2.2.1
  simp [Moment.earlier,resume] at e
  omega

def start : Moment := ⟨33,2⟩
def question (g : Ground) (p : Bool) : Basis := ⟨g,p,⟨32,1⟩,some true,some false⟩
def documentary := question .paper false
def event := question .trigger false
def accepted := question .acceptance true
def pause : Suspension := ⟨start,7,none,[documentary]⟩

theorem four :
    support .enumerated .now start [documentary]=.yes ∧
    support .enumerated .now start [event]=.yes ∧
    support .enumerated .now start [question .validity false]=.yes ∧
    support .enumerated .now start [accepted]=.yes ∧
    support .enumerated .now start [question .other true]=.no ∧
    support .antecedent .now start [event]=.no ∧
    support .antecedent .now start [event,accepted]=.yes ∧
    support .enumerated .hindsight start [documentary]=.no ∧
    support .enumerated .now start [{documentary with known:=⟨33,3⟩}]=.no ∧
    support .enumerated .now start [{documentary with reasonable:=none}]=.unknown ∧
    lawful pause ⟨40,1⟩=true ∧ lawful pause ⟨41,0⟩=false ∧
    lawful {pause with duration:=8} ⟨40,1⟩=false ∧
    lawful {pause with release:=some ⟨36,1⟩} ⟨36,1⟩=false := by
  repeat' first | apply And.intro | rfl

def evidence (n : Nat) : Option Bool := if n=2 then none else some (n==1)
def priorBasis (cut degree known days : Nat) :=
  let s := {pause with duration:=days,grounds:=[{documentary with known:=⟨known,1⟩,reasonable:=evidence degree}]}
  let held := running s ⟨cut,2⟩
  let right := granted .enumerated .now s
  let disputed := !right && support .enumerated .now s.start s.grounds != Support.no
  if right then (if held then [1,2,17] else [0,5,0])
  else if held && disputed then [2,4,0] else [0,1,0]
end Dogma.Guarantee.Pause
