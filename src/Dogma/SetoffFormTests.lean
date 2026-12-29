import Dogma.SetoffForm
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft.Cases
def debt : Bond := ⟨71,170,50,.agreement,11,22,.doAct,.money 3,100⟩
def paid : Item Delivery := ⟨51,170,⟨7,1⟩,⟨71,11,22,.money 3,41⟩⟩
def title : Bond := ⟨91,190,40,.agreement,22,33,.doAct,.money 3,60⟩
def order : Item Actor.Order := ⟨61,170,⟨4,2⟩,⟨11,33,22,71,180,81,true,false⟩⟩
def sent : Moment := ⟨8,1⟩
def tenth : Moment := ⟨10,0⟩
def form (n : Nat) (permitted := 58) : Form :=
  let b := {debt with units:=59}
  let prop : Item Delivery := ⟨81,170,sent,⟨71,33,22,.money 3,n⟩⟩
  let t : Foreign.Tender := {frame:=⟨b,prop,[],[order]⟩,due:=⟨8,2⟩,partRules:=[⟨.terms,71,some 8,some permitted⟩]}
  ⟨debt,[paid],{b:=b,term:=.missing},{b:=title,term:=.on ⟨8,0⟩},
    some t,171,170,sent,33,22,91,71⟩
def part := form 58
def smaller : Plan := ⟨.order,⟨1,2,41,58⟩⟩
def maximum : Plan := ⟨.order,⟨0,1,41,59⟩⟩

theorem choice :
    options {} .part (.issued (text part 60)) = [] ∧
    options {} .part (.issued (text part 58)) = [smaller] ∧
    options {} .part (.preparing part) = [smaller] ∧
    proposed {} .part part 58 = [smaller] ∧
    proposed {} .part part 57 = [] ∧ proposed {} .part part 59 = [] ∧
    proposed {} .whole part 58 = [] ∧
    report {} (text part 58) .sent .part tenth = [] ∧
    report {} (delivered (text part 58) tenth) .sent .part tenth =
      [⟨.order,tenth,smaller.balance⟩] ∧
    options {} .part (.issued (delivered (text part 58) tenth)) = [] := by
  repeat' first | apply And.intro | rfl

theorem limit :
    options {} .part (.issued (text (form 59) 60)) = [maximum] ∧
    options {} .part (.issued (text (form 59) 1000000)) = [maximum] ∧
    options {} .part (.issued (text (form 59) 59)) = [maximum] ∧
    proposed {} .part (form 59) 60 = [] ∧
    proposed {} .part (form 59) 59 = [maximum] ∧
    proposed {} .part (form 58 57) 58 = [] ∧
    proposed {} .part {part with toParty:=11} 58 = [] ∧
    proposed {} .part {part with active:={part.active with bars:=[.agreement]}} 58 = [] ∧
    proposed {} .part {part with paid:=[]} 58 = [] ∧
    proposed {} .part {part with uid:=paid.uid} 58 = [] := by
  repeat' first | apply And.intro | rfl

theorem sole (p) : (∃ n k cut, part.planned.earlier k = true ∧ answer {} (text part n) k p ∈
    report {} (delivered (text part n) k) .sent .part cut) ↔ p = smaller := by
  rw [← preparation {} .part part p,choice.2.2.1]
  simp
end Dogma.Offset.Delegated.Terms.Prospect.Draft.Cases
