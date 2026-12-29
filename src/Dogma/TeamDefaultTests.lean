import Dogma.TeamDefault
set_option autoImplicit false
namespace Dogma.Personal.Team.Book

def includePart (d : Person) (asked : List Person) (z : Part) :=
  decide (d ∈ asked ∨ z.who ∈ asked)

theorem shares (d ask paid xs) :
    capacity .each d ask paid xs =
    sum (fun z => if includePart d ask z then z.face-paid z.who else 0) xs := by
  have k (x) : access .each d ask x = includePart d ask x := by
    apply Bool.eq_iff_iff.mpr
    simp only [access_iff,includePart,decide_eq_true_iff]
    constructor
    · rintro ⟨i,h,rfl|g|⟨_,rfl⟩|g⟩
      · exact .inl h
      · cases g
      · exact .inr h
      · cases g
    · rintro (h|h)
      · exact ⟨d,h,.inl rfl⟩
      · exact ⟨x.who,h,.inr (.inr (.inl ⟨True.intro,rfl⟩))⟩
  simp only [capacity,k]

theorem limited (v xs t ask paid) (l : v.limited=true) (s : v.change=.silent)
    (u : united v xs t=true) (h : ask≠[])
    (a : ∀ i ∈ ask, i ∈ v.header.debt.debtor::v.header.members)
    (b : ∀ z ∈ v.parts, paid z.who ≤ z.face) :
    available v xs t ask paid=some (sum
      (fun z => if includePart v.header.debt.debtor ask z then z.face-paid z.who else 0) v.parts) :=
  (available_iff ..).mpr ⟨.each,⟨u,(defaultParts _).mpr ⟨l,s⟩,h,a,b⟩,(shares ..).symm⟩

theorem sameSelection (r d a b paid xs) (h : ∀ i, i ∈ a ↔ i ∈ b) :
    capacity r d a paid xs=capacity r d b paid xs := by
  have k (z) : access r d a z = access r d b z := by
    apply Bool.eq_iff_iff.mpr
    simp only [access_iff,h]
  simp only [capacity,k]

namespace Cases
def quarters : Form :=
  ⟨⟨loan 7 100,[2,3,4,5],76⟩,[⟨2,25⟩,⟨3,25⟩,⟨4,25⟩,⟨5,25⟩],true,.silent⟩
def commonPart := {quarters with change:=.common 2}
def solid := {quarters with limited:=false}
def three : Form := ⟨⟨old.debt,[2,3,4],76⟩,[⟨2,10⟩,⟨3,20⟩,⟨4,40⟩],true,.silent⟩
def sign (f : Form) (i : Person) : Sign := ⟨i,f.header.debt.deal,⟨1,i⟩,(i,f)⟩
def signed (f : Form) := (f.header.debt.creditor::f.header.members).map (sign f)
def quote (f : Form) (targets : List Person) (p := 0) :=
  available f (signed f) ⟨4,0⟩ targets (fun i => if i=2 then p else 0)

theorem four :
    quote quarters [2,3,4,5]=some 100 ∧ quote commonPart [2,3,4,5]=some 25 ∧
    quote quarters [2,4]=some 50 ∧ quote quarters [2,2,2]=some 25 ∧
    quote quarters [2] 13=some 12 ∧ quote quarters [3] 13=some 25 ∧
    quote commonPart [3] 13=some 12 ∧ quote commonPart [3] 25=some 0 ∧
    quote quarters [0] 13=some 87 ∧ quote quarters [0,2] 13=some 87 ∧
    quote quarters [1]=none ∧ quote quarters [2,7]=none ∧ quote quarters []=none ∧
    quote quarters [3] 26=none := by
  repeat' first | apply And.intro | rfl

theorem free :
    quote solid [2]=some 100 ∧ quote solid [5,3]=some 100 ∧
    quote solid [5,4,3,2]=some 100 ∧ quote solid [3] 13=some 87 ∧
    quote {solid with change:=.other} [2]=none ∧
    available commonPart (signed quarters) ⟨4,0⟩ [2] (fun _ => 0)=none ∧
    available solid (signed solid) ⟨1,4⟩ [2] (fun _ => 0)=none ∧
    quote three [3,4] 4=some 60 ∧ quote three [0,3] 4=some 66 ∧
    quote {three with change:=.common 2} [2]=none ∧
    quote {three with parts:=[⟨2,10⟩,⟨2,20⟩,⟨4,40⟩]} [2]=none := by
  repeat' first | apply And.intro | rfl
end Cases
end Dogma.Personal.Team.Book
