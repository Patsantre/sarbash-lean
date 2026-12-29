import Dogma.ConveyanceCases
set_option autoImplicit false
set_option maxRecDepth 22000
namespace Dogma.Cession.Bargains.Separate
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain
open Cession.Bargains.Trials

inductive RuleAtSigning where | last | each deriving Repr

def signed (r : RuleAtSigning) (base v : Voices) : Option Nat := do
  let a ← joint base
  match r with
  | .last => release (.byAct v) a
  | .each => joint ⟨v.give.filter (a ≤ ·),v.take.filter (a ≤ ·)⟩

theorem lastLaw (u v) : signed .last u v = day u (.byAct v) none := rfl

theorem eachLaw (u v d) :
    signed .each u v = some d ↔ ∃ a p q, joint u = some a ∧
      v.give = some p ∧ v.take = some q ∧ a ≤ p ∧ a ≤ q ∧ max p q = d := by
  cases u with | mk x y =>
   cases v with | mk p q =>
    cases x <;> cases y <;> cases p <;> cases q <;>
      simp [signed,joint,Option.filter,and_assoc] <;>
      first | (constructor
               · rintro ⟨i,h,rfl,j,k,rfl,e⟩
                 exact ⟨h,k,e⟩
               · rintro ⟨h,k,e⟩
                 exact ⟨_,h,rfl,_,k,rfl,e⟩) | omega

theorem strictIncluded (u v d) (h : signed .each u v = some d) :
    signed .last u v = some d := by
  obtain ⟨a,p,q,w,x,y,g,_,k⟩ := (eachLaw _ _ _).mp h
  rw [lastLaw,passage]
  exact ⟨a,(assent _ _).mp w,by omega,p,q,x,y,k⟩



def observed (r : RuleAtSigning) (b : Book Key Person Object) (right : Key) (cut : Stamp) :
    Option Stamp := do
  let c := b.contract
  guard (c.statute.isNone && b.facts.judgments.isEmpty && c.assignor != c.assignee)
  let .separateAct doc := c.closing | none
  let a ← c.mutual b.facts.declarations c.document .contract cut
  match r with
  | .each => c.mutual b.facts.declarations doc (.convey right) cut (some a)
  | .last =>
    let d ← c.mutual b.facts.declarations doc (.convey right) cut
    guard (!d.before a)
    return d

def file (p q : Nat) (v := 1) :=
  let b := exampleBook (.separateAct 22) 0
  {b with facts:={b.facts with declarations:= b.facts.declarations ++ (
      [⟨11,1,22,.convey 7,3,6,⟨p,0⟩⟩,⟨11,v,22,.convey 7,6,3,⟨q,0⟩⟩] : List (Declaration Key Person))}}

def audit (p q v cut : Nat) :=
  let b := file p q v
  (observed .last b 7 ⟨cut,0⟩,observed .each b 7 ⟨cut,0⟩,result b cut)

theorem discord :
    audit 3 6 1 6 = (some ⟨6,0⟩,none,some [10000,0,4000]) ∧
    audit 4 6 1 6 = (some ⟨6,0⟩,some ⟨6,0⟩,some [0,10000,4000]) ∧
    audit 6 3 1 6 = (some ⟨6,0⟩,none,some [10000,0,4000]) ∧
    audit 4 6 1 5 = (none,none,some [10000,0,4000]) ∧
    audit 4 6 2 6 = (none,none,some [10000,0,4000]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Bargains.Separate
