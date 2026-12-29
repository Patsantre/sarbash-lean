import Dogma.GuaranteeBridge


set_option autoImplicit false
namespace Dogma.Guarantee.Unified
open Guarantee.Call Guarantee.Review Guarantee.Ledger

inductive Reference where | text | supported deriving Repr, DecidableEq

def witness (v : Reference) (unknown : Bool) (f : Request) :=
  decide (f.ground ∈ f.bodyStates) || f.main.annexes.any (fun a =>
    decide (f.ground ∈ a.stated) && (v == .text || a.conforms.getD unknown))

theorem witness_iff (v m f) :
    witness v m f=true ↔ f.ground ∈ f.bodyStates ∨
      ∃ a ∈ f.main.annexes, f.ground ∈ a.stated ∧ (v=.text ∨
        a.conforms=some true ∨ (a.conforms=none ∧ m=true)) := by
  have c (a : Annexure) : a.conforms.getD m=true ↔
      a.conforms=some true ∨ (a.conforms=none ∧ m=true) := by
    cases a.conforms <;> simp
  simp [witness,List.any_eq_true,c,and_assoc,or_assoc]

def usingLetter (v : Reference) (m : Bool) (x : Inquiry) (f : Request)
    (e : Item Payment) (t : Moment) :=
  if witness v m f then scene x f e t else none

theorem usingLetter_iff (v m x f e t z) :
    usingLetter v m x f e t=some z ↔
      (f.ground ∈ f.bodyStates ∨ ∃ a ∈ f.main.annexes, f.ground ∈ a.stated ∧
        (v=.text ∨ a.conforms=some true ∨ (a.conforms=none ∧ m=true))) ∧
      Conditions x f e t ∧ z=(x.payable-e.what.units,f.requested-e.what.units,e.what.units) := by
  rw [←witness_iff,←scene_iff]
  unfold usingLetter
  split <;> simp_all

theorem textSuffices (x f e t m) : usingLetter .text m x f e t = scene x f e t := by
  unfold usingLetter
  split
  · rfl
  · next h =>
    cases a : scene x f e t with
    | none => rfl
    | some z =>
      have i := ((scene_iff ..).mp a).1.1.2.2.1
      obtain ⟨_,_,_,_,_,tell,_⟩ := (form_iff ..).mp i
      exact (h (by simpa [witness_iff] using tell)).elim

def record (valid : Option Bool) (own : Bool) (document := true) : Request :=
  {amended with
    bodyStates:=if own then [14] else []
    main:={sheet with annexes:=[{act with conforms:=some document},{explanation with conforms:=valid}]}}

def inquiry (v : Reference) (m : Bool) (f : Request) :=
  usingLetter v m audit f Recourse.order Recourse.time

theorem explanationOnly :
    inquiry .text false (record (some false) false)=some (0,0,100) ∧
    inquiry .supported false (record (some false) false)=none ∧
    inquiry .supported true (record (some false) false)=none ∧
    inquiry .supported false (record (some false) true)=some (0,0,100) ∧
    inquiry .supported false (record none false)=none ∧
    inquiry .supported true (record none false)=some (0,0,100) ∧
    inquiry .supported false (record (some true) false)=some (0,0,100) ∧
    inquiry .text true (record (some true) true false)=none ∧
    inquiry .supported true (record (some true) true false)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Unified
