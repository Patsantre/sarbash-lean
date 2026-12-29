import Dogma.EndIdentification




set_option autoImplicit false
namespace Dogma.EndScope.Identification.Law

structure EntryAt where
  source : Unilateral.Ground
  scope : Option Nat
  reason : Key
  deriving DecidableEq, Repr

structure Review where
  deal : Deal
  kind : Nat
  asOf : Moment
  complete : Evidence
  entries : List EntryAt
  deriving DecidableEq, Repr

def namesReason (k : Nat) (g : Key) (x : EntryAt) :=
  (x.source==.code || x.source==.statute) && x.reason==g &&
    (x.scope==none || x.scope==some k)

def Stated (k : Nat) (g : Key) (x : EntryAt) :=
  (x.source=.code ∨ x.source=.statute) ∧ x.reason=g ∧ (x.scope=none ∨ x.scope=some k)

theorem listed (k g x) : namesReason k g x=true ↔ Stated k g x := by
  simp [namesReason,Stated,and_assoc]

inductive Status where | provided | unlisted | openQuestion
  deriving DecidableEq, Repr

def assess (d : Deed) (e : Entry) (k : Nat) (w : Review) :=
  if d.deal==w.deal && k==w.kind && w.asOf==e.time then
    if w.entries.any (namesReason k d.what.circumstance) then Status.provided
    else if w.complete==.yes then .unlisted else .openQuestion
  else .openQuestion

def NotNamed (d : Deed) (e : Entry) (k : Nat) (w : Review) :=
  d.deal=w.deal ∧ k=w.kind ∧ w.asOf=e.time ∧ w.complete=.yes ∧
    ∀ x ∈ w.entries, ¬Stated k d.what.circumstance x

theorem absent (d e k w) : assess d e k w=.unlisted ↔ NotNamed d e k w := by
  have check (h p f : Bool) :
      (if h then if p then Status.provided else if f then .unlisted else .openQuestion
       else .openQuestion)=.unlisted ↔ h=true ∧ f=true ∧ ¬p=true := by
    cases h <;> cases p <;> cases f <;> decide
  rw [assess,check]
  simp only [NotNamed,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,listed,and_assoc]
  simp

def decision (d e t k w) :=
  if contractEnds d e t then some (assess d e k w) else none

theorem byAgreement (d e t k w u) : decision d e t k w=some u ↔
    Established d e t ∧ assess d e k w=u := by
  by_cases h : Established d e t <;> simp [decision,ending,h]

theorem newReason (d e t k w) : decision d e t k w=some .unlisted ↔
    Established d e t ∧ NotNamed d e k w := by rw [byAgreement,absent]

theorem independent (d e t k w) :
    (decision d e t k w).isSome=true ↔ Established d e t := by
  by_cases h : Established d e t <;> simp [decision,ending,h]

namespace Tests
open Trials
def reg : Review := ⟨7,3,⟨2,1⟩,.yes,[⟨.code,some 2,77⟩,⟨.statute,none,78⟩]⟩
def law (w : Review) := decision onlyContract observed ⟨2,1⟩ 3 w

theorem entryAt :
    law reg=some .unlisted ∧
    law {reg with entries:=[⟨.code,some 3,77⟩]}=some .provided ∧
    law {reg with complete:=.unknown,entries:=[⟨.statute,none,77⟩]}=some .provided ∧
    law {reg with complete:=.unknown}=some .openQuestion ∧
    law {reg with asOf:=⟨2,2⟩}=some .openQuestion ∧
    law {reg with deal:=99}=some .openQuestion ∧
    law {reg with kind:=2}=some .openQuestion ∧
    decision {onlyContract with what:={onlyContract.what with lawful:=.unknown}}
      observed ⟨2,1⟩ 3 reg=none ∧
    decision {onlyContract with what:={onlyContract.what with lawful:=.no}}
      observed ⟨2,1⟩ 3 reg=none ∧ query one onlyContract=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.EndScope.Identification.Law
