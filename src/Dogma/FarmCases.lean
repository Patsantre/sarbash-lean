import Dogma.Farm
set_option autoImplicit false
namespace Dogma.Plural.Farm
def letter : Deposit.Agent := ⟨⟨21,20,7,17,.valid⟩,⟨2,1⟩,none⟩
def hand (n : Nat) : Item Delivery := ⟨8,17,⟨5,3⟩,⟨7,10,21,.money 1,n⟩⟩
def one := statement .externalBasis .individual none
def answers (proof : Evidence) :=
  proof.options.bind (fun valid => (one (if valid then some letter else none) (hand 100)).toList)
theorem incomplete_iff (p : Evidence) (r : Figures) :
    r ∈ answers p ↔ (p.allows false = true ∧ r = ⟨50,50,50,50,50⟩) ∨
      (p.allows true = true ∧ r = ⟨50,100,100,0,0⟩) := by
  have aux (b : Bool) : r ∈ (one (if b then some letter else none) (hand 100)).toList ↔
      r = (if b then ⟨50,100,100,0,0⟩ else ⟨50,50,50,50,50⟩) := by
    cases b
    · change r ∈ [Figures.mk 50 50 50 50 50] ↔ _
      simp
    · change r ∈ [Figures.mk 50 100 100 0 0] ↔ _
      simp
  simp only [answers,Joint.collect,Evidence.option_iff,aux]
  constructor
  · rintro ⟨b,h,g⟩; cases b
    · exact Or.inl ⟨h,g⟩
    · exact Or.inr ⟨h,g⟩
  · rintro (⟨h,g⟩|⟨h,g⟩)
    · exact ⟨false,h,g⟩
    · exact ⟨true,h,g⟩

theorem principal :
    one none (hand 100) = some ⟨50,50,50,50,50⟩ ∧ one (some letter) (hand 100) = some ⟨50,100,100,0,0⟩ ∧
    one (some letter) (hand 115) = some ⟨50,100,100,15,0⟩ ∧
    statement .externalBasis .everyone none none (hand 100) = some ⟨50,0,0,100,100⟩ ∧
    one (some {letter with endedAt:=some ⟨5,3⟩}) (hand 100) = some ⟨50,50,50,50,50⟩ ∧
    one (some {letter with endedAt:=some ⟨5,4⟩}) (hand 100) = some ⟨50,100,100,0,0⟩ ∧
    one (some {letter with paper:={letter.paper with which:=9}}) (hand 100) = some ⟨50,50,50,50,50⟩ ∧
    one none {hand 100 with deal:=18} = none ∧
    answers .unknown = [⟨50,50,50,50,50⟩,⟨50,100,100,0,0⟩] ∧ answers .conflict = [] := by decide

def own (v : Reading) (s : Scope) := due v tractor .holders 21 (some (split s))
def lease (v : Reading) (a : Option Agreement) := due v house .payers 11 a

theorem purpose :
    own .externalBasis .proceeds = some 50 ∧ own .rightHolders .proceeds = some 50 ∧
    own .externalBasis (.rights false) = some 50 ∧ own .rightHolders (.rights false) = some 70 ∧
    own .externalBasis (.rights true) = some 70 ∧ own .rightHolders (.rights true) = some 70 ∧
    due .externalBasis tractor .holders 21
      (some {split .law with contents:=[(20,40),(21,70)]}) = none ∧
    due .externalBasis tractor .holders 21
      (some {split .law with contents:=[(21,50),(21,50)]}) = none ∧
    lease .externalBasis none = some 50 ∧
    lease .externalBasis (some (tenant (.rights true))) = some 30 ∧
    lease .externalBasis (some (tenant .regulation)) = some 30 ∧
    lease .rightHolders (some (tenant (.rights false))) = some 50 := by decide

namespace Bridge
open Obligations.PluralObligation

def sellers : Obligations.PluralObligation.Parties Person 2 where
  multiple := by decide
  member i := 20 + i.val
  distinct := by intro i j h; change 20 + i.val = 20 + j.val at h; apply Fin.ext; omega
  opposite := 10
  outside := by intro i; change 20 + i.val ≠ 10; omega

def account := Account.start (Exposure.severalCreditors (Division.equal 2 50))
def present (agent : Bool) :=
  let received := account.handTo sellers 1 21 .unauthorized 50
  (received.handTo sellers 0 21 (if agent then .authorized else .unauthorized) 50).remaining

theorem prior (b : Bool) :
    (one (if b then some letter else none) (hand 100)).map Figures.totalDue = some (present b) := by
  cases b <;> decide

def first := Account.start (Exposure.severalDebtors (Division.equal 2 50))
theorem landlord :
    lease .externalBasis none = some (first.claimAmount 1) ∧
    (first.post 1 100).claimAmount 0 = 50 ∧ (first.post 1 100).remaining = 50 := by decide
end Bridge
end Dogma.Plural.Farm
