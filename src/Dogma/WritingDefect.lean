import Dogma.EarnestHearingTests




set_option autoImplicit false
namespace Dogma.Earnest.Writing
open Hearing

structure File where
  required : Bool
  complied : Dogma.Evidence
  specialInvalidity : Dogma.Evidence

inductive Result where | noDefect | proofLimit | invalid
  deriving Repr, DecidableEq

def decideOn (required complied special : Bool) :=
  if !required || complied then Result.noDefect
  else if special then .invalid else .proofLimit

def answers (f : File) :=
  f.complied.options.bind fun ok => f.specialInvalidity.options.map (decideOn f.required ok)

theorem possibilities (f z) : z ∈ answers f ↔
    ∃ ok u, f.complied.allows ok=true ∧ f.specialInvalidity.allows u=true ∧
      decideOn f.required ok u=z := by
  have comb (e : Dogma.Evidence) (g : Bool → List Result) :
      z ∈ e.options.bind g ↔ ∃ a, e.allows a=true ∧ z ∈ g a := by
    have append (l r : List Result) : z ∈ l ++ r ↔ z ∈ l ∨ z ∈ r := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih,or_assoc]
    have either (p : Bool → Prop) : (∃ b, p b) ↔ p false ∨ p true := by
      constructor
      · rintro ⟨b,h⟩
        cases b <;> simp [h]
      · exact fun h => h.elim (fun x => ⟨false,x⟩) (fun x => ⟨true,x⟩)
    cases e <;> simp [Dogma.Evidence.options,Dogma.Evidence.allows,List.bind,
      append,either,List.filter_cons]
  simp only [answers,comb,List.mem_map,Dogma.Evidence.option_iff]
  exact ⟨fun ⟨ok,p,u,q,r⟩ => ⟨ok,u,p,q,r⟩,fun ⟨ok,u,p,q,r⟩ => ⟨ok,p,u,q,r⟩⟩

theorem invalid_iff (f) : Result.invalid ∈ answers f ↔
    f.required=true ∧ f.complied.allows false=true ∧ f.specialInvalidity.allows true=true := by
  rw [possibilities]
  constructor
  · rintro ⟨c,s,h,k,g⟩
    cases r : f.required <;> cases c <;> cases s <;> simp_all [decideOn]
  · rintro ⟨r,a,b⟩
    exact ⟨false,true,a,b,by simp [decideOn,r]⟩



theorem limit_iff (f) : Result.proofLimit ∈ answers f ↔
    f.required=true ∧ f.complied.allows false=true ∧ f.specialInvalidity.allows false=true := by
  rw [possibilities]
  constructor
  · rintro ⟨c,s,h,k,g⟩
    cases r : f.required <;> cases c <;> cases s <;> simp_all [decideOn]
  · rintro ⟨r,a,b⟩
    exact ⟨false,false,a,b,by simp [decideOn,r]⟩

theorem distinction :
    answers ⟨true,.no,.no⟩=[.proofLimit] ∧
    answers ⟨true,.no,.yes⟩=[.invalid] ∧
    answers ⟨true,.no,.unknown⟩=[.proofLimit,.invalid] ∧
    answers ⟨true,.conflict,.no⟩=[] ∧ answers ⟨true,.yes,.yes⟩=[.noDefect] ∧
    result (two .unknown .unknown)=some .advance ∧
    result (two .unknown .earnest)=some .earnest := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Writing
