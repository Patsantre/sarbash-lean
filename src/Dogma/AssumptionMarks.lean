import Dogma.VoidAssumption



set_option autoImplicit false
namespace Dogma.Assumption.Marks
open Obligations.DebtAssumption

theorem only_debtors (a ps signed t seen e l w) (h : debtors a ps signed t seen e l=some w) :
    a.ref.original ∈ ps ∧ a.ref.incoming ∈ ps ∧
    a.ref.creditor ∉ ps ∧ OnlyTwo a ps := by
  unfold debtors at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,only_iff,signature] at ok
    obtain ⟨⟨signers,only⟩,roles,new,both⟩ := ok
    simp [signers] at both
    exact ⟨both,new,fun k => (only _ k).elim (Ne.symm roles.1) roles.2.2,only⟩
  · cases h

inductive Role where | party | assent | seen | unclear
  deriving DecidableEq

structure Mark where
  which : Ref Key Person
  who : Person
  effect : Moment
  role : Role

def related (a : Pact) (signed seen : Moment) (m : Mark) :=
  m.which == a.ref && m.who == a.ref.creditor &&
  signed.through m.effect && m.effect.through seen

def note (e : EvidenceOfConsent) (m : Mark) : Option EvidenceOfConsent :=
  match m.role with
  | .party | .unclear => none
  | .seen => some e
  | .assent =>
    match e with
    | .unknown => some (.now m.effect)
    | .now d => if m.effect == d then some e else none
    | _ => none

def decideMark (a : Pact) (ps : List Person) (signed t seen : Moment)
    (e : EvidenceOfConsent) (l : Letter) (m : Mark) := do
  if related a signed seen m then
    let k ← note e m
    debtors a ps signed t seen k l
  else none

theorem when_void (a ps signed t seen e l m) :
    decideMark a ps signed t seen e l m = some .void ↔
    m.which = a.ref ∧ m.who = a.ref.creditor ∧
    signed.through m.effect = true ∧ m.effect.through seen = true ∧
    m.role = .seen ∧ a.signers = .debtors ∧ OnlyTwo a ps ∧ Valid .originalParties a ps ∧
    t.through seen=true ∧ t.earlier signed=false ∧ e=.missing := by
  have g : note e m=some .missing ↔ m.role=.seen ∧ e=.missing := by
    cases h : m.role <;> cases e <;> simp [note,h]
  unfold decideMark
  by_cases check : related a signed seen m = true
  · simp only [if_pos check,bind,Option.bind_eq_some,agreement_void_iff]
    simp only [related,Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨⟨⟨aa,ab⟩,ac⟩,ad⟩ := check
    simp only [aa,ab,ac,ad,true_and]
    constructor
    · rintro ⟨z,v,i,j,k,l,n,rfl⟩
      exact ⟨(g.mp v).1,i,j,k,l,n,(g.mp v).2⟩
    · rintro ⟨u,i,j,k,l,n,h⟩
      exact ⟨_,g.mpr ⟨u,h⟩,i,j,k,l,n,rfl⟩
  · rw [if_neg check]
    constructor
    · intro h; cases h
    · rintro ⟨x,y,z,u,_⟩
      exact False.elim (check (by simp [related,x,y,z,u]))

open Trials
def creditNote (r : Role) : Mark := ⟨two.ref,1,⟨3,1⟩,r⟩
def question (m : Mark) (e := EvidenceOfConsent.missing) :=
  decideMark two [6,7] ⟨3,0⟩ ⟨5,0⟩ ⟨6,0⟩ e (letter 4) m

theorem signature_cases :
    atDay 3 5 .missing [1,6,7] = none ∧
    atDay 3 5 .missing [6,7] = some .void ∧
    question (creditNote .seen) = some .void ∧
    question (creditNote .seen) .unknown = some .unknown ∧
    question (creditNote .assent) = none ∧
    question (creditNote .assent) .unknown = some (.changed ⟨3,1⟩) ∧
    question (creditNote .assent) (.now ⟨3,1⟩) = some (.changed ⟨3,1⟩) ∧
    question (creditNote .assent) (.now ⟨3,2⟩) = none ∧
    question (creditNote .unclear) = none ∧
    question (creditNote .party) = none ∧
    question {creditNote .assent with which:={two.ref with version:=5}} .unknown = none ∧
    question {creditNote .assent with who:=9} .unknown = none ∧
    question {creditNote .assent with effect:=⟨6,1⟩} .unknown = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Assumption.Marks
