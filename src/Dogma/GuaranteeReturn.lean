import Dogma.GuaranteeEndTime




set_option autoImplicit false
namespace Dogma.Guarantee.End
open Obligations.IndependentGuarantee Release

def consentAt (item : Nat) (cut pos : Nat) : Option (List Nat) := do
  let b : Register := {}
  let x := {reply with made:=⟨14,1⟩}
  let y := {offer with made:=⟨14,3⟩}
  let act := Act.agreement ⟨x,⟨14,2⟩,y⟩ {} none
  let register ← if (Moment.mk 14 4).through ⟨cut,pos⟩ then (b.apply 5 3 (fun _ => 1) true ⟨14,4⟩ act).toOption else some b
  let kind := if item=1 then ReturnedItem.copyOnly else
    if item=2 then ReturnedItem.issuedInstrument else ReturnedItem.acceptedEquivalent
  let z ← if item>0 ∧ (Moment.mk 15 1).through ⟨cut,pos⟩=true then
      (register.apply 5 3 (fun _ => 1) true ⟨15,1⟩ (back kind 3)).toOption else some register
  let reasonN := if !z.ends.isEmpty then 2 else if cut>20 then 3 else 0
  return [(reasonN==0).toNat,z.documentBack.toNat,(!z.pending.isEmpty).toNat,reasonN]
def archivePaper (cut a i : Nat) :=
  if a=2 then consentAt i cut 2 else priorPaper cut a i

theorem day14 (i : Nat) :
    consentAt i 14 2=some [1,0,0,0] ∧ consentAt i 14 3=some [1,0,0,0] ∧
    consentAt i 14 4=some [1,0,1,0] := by
  have u (p : Nat) : ¬(i>0 ∧ (Moment.mk 15 1).through ⟨14,p⟩=true) := by
    simp [Moment.through_iff]
  simp only [consentAt,if_neg (u 2),if_neg (u 3),if_neg (u 4)]
  exact ⟨rfl,rfl,rfl⟩
theorem day16 :
    consentAt 2 15 0=some [1,0,1,0] ∧ consentAt 2 15 1=some [0,1,0,2] ∧
    consentAt 2 16 2=some [0,1,0,2] ∧ consentAt 1 16 2=some [1,0,1,0] ∧
    priorPaper 14 2 2=some [1,0,1,0] ∧ archivePaper 14 2 2=some [1,0,0,0] := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.End
