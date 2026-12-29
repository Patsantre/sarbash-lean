import Dogma.BusinessConnection
import Dogma.Knowledge



set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Interest.Compound.Connection.Quote

structure Record where
  claim : Bond
  term : Evidence
  savings : Evidence
  forDebtor : Evidence
  forCreditor : Evidence
  deriving DecidableEq, Repr

structure Reading where
  term : Bool
  savings : Bool
  forDebtor : Bool
  forCreditor : Bool
  deriving DecidableEq, Repr

def Valid (r : Record) (u : Reading) :=
  r.term.allows u.term=true ∧ r.savings.allows u.savings=true ∧
  r.forDebtor.allows u.forDebtor=true ∧ r.forCreditor.allows u.forCreditor=true

def versions (r : Record) :=
  r.term.options.bind fun t => r.savings.options.bind fun s =>
    r.forDebtor.options.bind fun d => r.forCreditor.options.map fun c =>
      Reading.mk t s d c

theorem consistent (r u) : u∈versions r ↔ Valid r u := by
  simp only [versions,Valid,Joint.collect,List.mem_map,Evidence.option_iff]
  constructor
  · rintro ⟨t,a,s,b,x,c,y,d,rfl⟩
    exact ⟨a,b,c,d⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨_,a,_,b,_,c,_,d,rfl⟩

def facts (u : Reading) (registered : Bool) : Contract :=
  ⟨u.savings,registered,u.forDebtor && u.forCreditor,u.term⟩

def applies (u : Reading) (e : Effect) :=
  match e with
  | .absent => u.term=false
  | .void => u.term=true ∧ u.savings=false ∧ (u.forDebtor=false ∨ u.forCreditor=false)
  | .exception => u.term=true ∧ (u.savings=true ∨ (u.forDebtor=true ∧ u.forCreditor=true))

theorem byText (u r e) : text (facts u r)=e ↔ applies u e := by
  obtain ⟨a,b,c⟩ := literal (facts u r)
  cases e
  · exact c
  · rw [b]
    simp [facts,applies]
    cases u.forDebtor <;> cases u.forCreditor <;> simp
  · rw [a]
    simp [facts,applies]

theorem independent (u a b) : text (facts u a)=text (facts u b) := rfl

def choices (b : Bond) (r : Record) (registered : Bool) :=
  if b=r.claim ∧ b.basis=.agreement ∧ b.debtor≠b.creditor then
    [Effect.absent,.void,.exception].filter fun e =>
      (versions r).any fun u => text (facts u registered)==e
  else []

theorem rule (b r status e) : e∈choices b r status ↔
    b=r.claim ∧ b.basis=.agreement ∧ b.debtor≠b.creditor ∧
    ∃ u, Valid r u ∧ applies u e := by
  have m : e∈[Effect.absent,.void,.exception] := by cases e <;> simp
  simp only [choices]
  split
  · rename_i h
    simp only [List.mem_filter,m,List.any_eq_true,consistent,beq_iff_eq,byText,true_and]
    exact ⟨fun k => ⟨h.1,h.2.1,h.2.2,k⟩,fun k => k.2.2.2⟩
  · rename_i h
    exact ⟨fun k => (by cases k),fun k => False.elim (h ⟨k.1,k.2.1,k.2.2.1⟩)⟩

theorem unchanged (b r s t) : choices b r s=choices b r t := rfl
end Dogma.Interest.Compound.Connection.Quote
