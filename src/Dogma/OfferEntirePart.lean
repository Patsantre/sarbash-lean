import Dogma.BeforeOrderClaims



set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before.Entire
open Actor PersonalOffer

def fragment (t : Tender) :=
  t.frame.principal.debtor != t.frame.principal.creditor && t.frame.intact &&
    t.frame.remote && t.frame.same && t.divisible && t.allTogether &&
    decide (t.frame.proposal.what.units < t.frame.principal.units)

def Fragment (t : Tender) :=
  t.frame.principal.debtor ≠ t.frame.principal.creditor ∧ t.frame.intact = true ∧
    Outsider t.frame ∧ Same t.frame ∧ t.divisible = true ∧ t.allTogether = true ∧
    t.frame.proposal.what.units < t.frame.principal.units

theorem fragment_iff (t) : fragment t = true ↔ Fragment t := by
  simp [fragment,Fragment,remote_iff,same_iff,and_assoc]

theorem distinct {t} (k : Fragment t) : ¬ Within t := by
  obtain ⟨_,_,_,_,_,u,n⟩ := k
  rintro ⟨_,_,_,_,e|⟨_,_,_,y⟩⟩
  · omega
  · change t.allTogether = false at y
    simp [u] at y

def objection (t : Tender) := Instalments.decidePart .ordinary (parts t) t.frame.asDebtor

theorem refusal {t} (k : Fragment t) :
    (objection t = .mustBeWhole ↔ ¬∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p) ∧
    (objection t = .clash ↔ ∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p) := by
  have valid : Instalments.partialOffer (parts t) t.frame.asDebtor = true :=
    (Bool.and_eq_true ..).mpr ⟨(Dogma.direct_iff ..).mpr k.2.2.2.1.1,
      decide_eq_true k.2.2.2.2.2.2⟩
  have eq : Instalments.permits (parts t) t.frame.asDebtor = true ↔
      ∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p :=
    Instalments.permission_iff ..
  have sep : (parts t).separable = true := k.2.2.2.2.1
  have one : (parts t).together = true := k.2.2.2.2.2.1
  rw [objection,Instalments.decidePart,←eq]
  cases Instalments.permits (parts t) t.frame.asDebtor <;> simp [valid,sep,one]

def grading (t : Tender) : Option Choice → Option Bool
  | some .decline => if objection t = .mustBeWhole then some true else none
  | _ => none

theorem grade_iff {t} (k : Fragment t) (c) :
    grading t c = some true ↔ c = some .decline ∧
      ¬∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p := by
  cases c with
  | none => simp [grading]
  | some a => cases a <;> simp [grading,(refusal k).1]

def outcome (a : Ledger) (t : Tender) (c : Option Choice) : Outcome :=
  let b := settle a.principal.units (paid t c)
  let d := Verification.stillOwed a.principal b
  ⟨current a,known a,d.toList ++ (direct a).toList.map Bond.answer,
    some (⟨c,grading t c,d⟩,b)⟩

theorem owing (a t c d) :
    d ∈ (outcome a t c).demands ↔
      (paid t c < a.principal.units ∧
        d = ({a.principal with units := a.principal.units - paid t c} : Bond).answer) ∨
      ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d := by
  have mem {α : Type} (o : Option α) (x : α) : x ∈ o.toList ↔ o = some x := by
    cases o <;> simp [Option.toList,eq_comm (a:=x)]
  simp only [outcome,Joint.append,List.mem_map,mem,direct_iff,Verification.remains,settle,Bond.answer]
  apply or_congr
  · constructor <;> rintro ⟨u,v⟩ <;> exact ⟨by omega,v⟩
  constructor
  · rintro ⟨_,⟨p,q,h,rfl⟩,r⟩; exact ⟨p,q,h,r⟩
  rintro ⟨p,q,h,r⟩
  exact ⟨_,⟨p,q,h,rfl⟩,r⟩

end Dogma.Foreign.PartialDefence.Before.Entire
