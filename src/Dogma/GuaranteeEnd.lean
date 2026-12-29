import Dogma.GuaranteeCeiling
import Obligations.GuaranteeRelease
set_option autoImplicit false
namespace Dogma.Guarantee.End
open Obligations.IndependentGuarantee Release

inductive Reading where | term | always deriving DecidableEq, Repr
inductive Motivation where | listed | goal deriving DecidableEq, Repr
structure File where
  full : Bool
  expired : Bool
  waived : Bool
  agreed : Bool
  replaced : Bool
  returnClause : Bool
  returned : Bool
def reason (r : Reading) (f : File) : Basis → Bool
  | .paid => f.full
  | .expired => f.expired
  | .waiver => f.waived && (f.returned || (r==Reading.term && !f.returnClause))
  | .agreement => f.agreed && (f.returned || (r==Reading.term && !f.returnClause))

def ended (r : Reading) (v : Motivation) (f : File) :=
  (v==Motivation.goal && f.replaced) ||
    [Basis.paid,.expired,.waiver,.agreement].any (reason r f)
theorem listed (r f) : ended r .listed f=true ↔
    f.full=true ∨ f.expired=true ∨
    (f.waived=true ∨ f.agreed=true) ∧ (f.returned=true ∨ (r=.term ∧ f.returnClause=false)) := by
  cases r <;> cases h : f.returned <;> cases u : f.returnClause <;>
    simp [ended,reason,h,u,List.any,or_assoc]

theorem payment (r v f) (h : File.full f=true ∨ f.expired=true) :
    ended r v {f with returned:=false}=true ∧ ended r v {f with returned:=true}=true := by
  rcases h with e|e <;> simp [ended,reason,List.any,e]
theorem separate (r f x) :
    ended r .listed {f with replaced:=x}=ended r .listed f := rfl
def replaced : File := ⟨false,false,false,false,true,false,false⟩
def waived := {replaced with replaced:=false,waived:=true}
theorem will :
    ended .term .listed replaced=false ∧ ended .term .goal replaced=true ∧
    ended .term .listed {replaced with agreed:=true}=true ∧
    ended .term .listed waived=true ∧ ended .always .listed waived=false ∧
    ended .term .listed {waived with returnClause:=true}=false ∧
    ended .term .listed {waived with returnClause:=true,returned:=true}=true ∧
    ended .term .listed {replaced with returned:=true}=false := by
  repeat' first | apply And.intro | rfl

abbrev Register := Release.Book Key Person
abbrev Letter := Statement Key Person
def offer : Letter := {guarantee:=5,text:=6,sender:=3,toParty:=1,made:=⟨12,1⟩}
def reply : Letter := {guarantee:=5,text:=6,sender:=1,toParty:=3,made:=⟨14,1⟩}
def agreement (a b : Letter) : Act Key Person := .agreement ⟨a,⟨13,1⟩,b⟩ {} none
def back (k : ReturnedItem) (p : Person) : Act Key Person :=
  .returned {guarantee:=5,recipient:=p,forHolder:=1,item:=k}
def events (act : Option (Act Key Person)) (item : Option (Act Key Person)) (need : Bool) (t : Nat) :=
  let b : Register := {}
  let a := match act with
    | some e => if 14≤t then b.apply 5 3 (fun _ => 1) need ⟨14,2⟩ e else .ok b
    | none => .ok b
  a.toOption.bind fun z =>
    match item with
    | some m => if 15≤t then (z.apply 5 3 (fun _ => 1) need ⟨15,1⟩ m).toOption else some z
    | none => some z
def result (v : Option Register) : Option (List Nat) := do
  let b ← v
  return [b.ends.length,b.pending.length,b.documentBack.toNat]
def waiver : Act Key Person := .waiver reply {}
def original := back .issuedInstrument 3
theorem paperwork :
    result (events (some waiver) none false 14)=some [1,0,0] ∧
    result (events (some waiver) none true 14)=some [0,1,0] ∧
    result (events (some waiver) (some (back .copyOnly 3)) true 15)=some [0,1,0] ∧
    result (events (some waiver) (some (back .issuedInstrument 9)) true 15)=some [0,1,0] ∧
    result (events (some waiver) (some original) true 15)=some [1,0,1] ∧
    result (events none (some original) true 15)=some [0,0,1] ∧
    result (events (some (agreement offer reply)) (some (back .acceptedEquivalent 3)) true 15)=some [1,0,1] ∧
    result (events (some (agreement offer {reply with text:=7})) (some original) true 15)=some [0,0,1] ∧
    result (events (some (agreement {offer with sender:=2} reply)) none false 15)=some [0,0,0] := by
  repeat' first | apply And.intro | rfl
def priorPaper (cut a i : Nat) : Option (List Nat) := do
  let act := if a=0 then none else if a=1 then some waiver else some (agreement offer reply)
  let item := match i with
    | 0 => none | 1 => some (back .copyOnly 3) | 2 => some original | _ => some (back .acceptedEquivalent 3)
  let b ← events act item true cut
  let reasonN := match b.ends.head? with
    | some e => if e.basis=.waiver then 1 else 2
    | none => if cut>20 then 3 else 0
  return [(reasonN==0).toNat,b.documentBack.toNat,(!b.pending.isEmpty).toNat,reasonN]
end Dogma.Guarantee.End
