import Dogma.DepositCases



set_option autoImplicit false
namespace Dogma.Deposit.Possibility
open Trials

def held (f : File) (c : Option Contribution) :=
  match c with
  | none => 0
  | some d => creditedAtEntry f d f.date

theorem sample (f : File) (ok : access f=true) :
    Effective f (tender f) f.date ∧ held f (some (tender f))=f.debt.units ∧
    0<f.debt.units := by
  have a := (access_basis f).mp ok
  have b : Base f := a.elim (fun h => h.1) (fun h => h.1)
  have e : Effective f (tender f) f.date :=
    ⟨a,⟨rfl,rfl,rfl,⟨rfl,rfl,⟨rfl,rfl,b.2.1,rfl,rfl⟩,b.2.2.1⟩,rfl⟩,
      (Moment.through_iff ..).mpr (Or.inr ⟨rfl,Nat.le_refl _⟩)⟩
  exact ⟨e,(credit_iff ..).mpr (Or.inl ⟨e,rfl⟩),b.2.2.1⟩

theorem possible_iff (f : File) : access f=true ↔ ∃ d, Effective f d f.date := by
  exact ⟨fun h => ⟨_,(sample f h).1⟩,fun ⟨_,h⟩ => (access_basis f).mpr h.1⟩



theorem undecided (f : File) (s : Statutory f) (m : ¬Mandatory f) :
    compulsory f=false ∧ held f none=0 ∧
    ∃ d, Effective f d f.date ∧ held f (some d) ≠ held f none ∧
      toNotify f d [] f.date = some (some (f.office.who,f.debt.creditor)) := by
  obtain ⟨e,u,v⟩ := sample f ((access_basis f).mpr (Or.inl s))
  refine ⟨Bool.eq_false_iff.mpr (fun h => m ((compulsory_iff f).mp h)),
    rfl,tender f,e,by rw [u]; exact Nat.ne_of_gt v,(notify_iff ..).mpr ?_⟩
  exact ⟨⟨.held,e,⟨.nil,fun _ h => by cases h⟩,rfl⟩,
    by simp [part],rfl,rfl⟩

def results (f : File) (info : Evidence) :=
  info.options.map fun flag => held f (if flag then some (tender f) else none)

theorem outcomes (f : File) (i : Evidence) (n : Nat) (ok : access f=true) :
    n ∈ results f i ↔ (i.allows false=true ∧ n=0) ∨ (i.allows true=true ∧ n=f.debt.units) := by
  have g := (sample f ok).2.1
  rw [results,List.mem_map]
  constructor
  · rintro ⟨flag,w,rfl⟩
    cases flag
    · exact Or.inl ⟨(Evidence.option_iff ..).mp w,rfl⟩
    · exact Or.inr ⟨(Evidence.option_iff ..).mp w,g⟩
  · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact ⟨false,(Evidence.option_iff ..).mpr p,rfl⟩
    · exact ⟨true,(Evidence.option_iff ..).mpr p,g⟩

inductive Aim where
  | reciprocalProtection
  | independentRecord
  deriving Repr, DecidableEq

structure Explanation where
  clause : Pact
  aim : Aim
  deriving Repr, DecidableEq

def attributed (f : File) (w : Explanation) :=
  if compulsory f && f.pact == some w.clause then some (w.aim,release f) else none

theorem separately (f w a t) :
    attributed f w=some (a,t) ↔ Mandatory f ∧ f.pact=some w.clause ∧ w.aim=a ∧
      w.clause.trigger=t := by
  unfold attributed
  split
  · rename_i h
    simp only [Bool.and_eq_true,compulsory_iff,beq_iff_eq] at h
    simp [h.1,h.2,duties f w.clause h.2 h.1]
  · rename_i h
    simp only [Bool.and_eq_true,compulsory_iff,beq_iff_eq] at h
    exact ⟨by simp,fun ⟨m,g,_⟩ => False.elim (h ⟨m,g⟩)⟩

def otherPurpose := promised proceeds .simple

theorem motives :
    byLaw otherPurpose=false ∧ compulsory otherPurpose=true ∧
    attributed otherPurpose ⟨pact proceeds .simple,.independentRecord⟩ =
      some (.independentRecord,.simple) ∧
    attributed otherPurpose ⟨pact proceeds (.title 80),.independentRecord⟩=none ∧
    attributed realty ⟨pact proceeds (.title 80),.reciprocalProtection⟩ =
      some (.reciprocalProtection,.title 80) ∧
    compulsory money=false ∧ results money .unknown=[0,100] ∧
    results money .yes=[100] ∧ results money .no=[0] ∧ results money .conflict=[] ∧
    results otherPurpose .unknown=[0,100] := by decide
end Dogma.Deposit.Possibility
