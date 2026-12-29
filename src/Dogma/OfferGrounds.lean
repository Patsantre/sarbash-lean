import Dogma.OfferMeasuredLot






set_option autoImplicit false
namespace Dogma.OfferScale.MeasuredLot
open Redress.Cooperate

def needed (c : DefaultTime.Case) (b : DefaultTime.Block) :=
  match b.response with
  | .omission _ _ => current true c b
  | _ => false

def Basis (c : DefaultTime.Case) (b : DefaultTime.Block) :=
  ∃ s, b.response=.omission s true ∧ DefaultTime.Open c ∧ c.readyWithHelp=true ∧
    DefaultTime.Current c.claim c.cut b ∧ c.noOtherWay=true ∧
    (s=.terms ∨ s=.law ∨ s=.habit ∨ s=.nature)

theorem needed_iff (c b) : needed c b = true ↔ Basis c b := by
  cases h : b.response with
  | refusal e t => simp [needed,Basis,h]
  | ignored => simp [needed,Basis,h]
  | omission s n =>
    simp only [needed,h,omission_iff c b s n h,Basis]
    cases n <;> simp [and_assoc]

def withheld (c : DefaultTime.Case) := c.blocked.any (needed c)

theorem withheld_iff (c) :
    withheld c = true ↔ ∃ b ∈ c.blocked, Basis c b := by
  simp [withheld,needed_iff]

structure Help where
  events : List DefaultTime.Block
  readyIfDone : Bool
  noOtherWay : Bool
  deriving Repr, DecidableEq

def assistance (x : Input) (a : Help) : DefaultTime.Case :=
  {scene x with blocked:=a.events, readyWithHelp:=a.readyIfDone, noOtherWay:=a.noOtherWay}

def together (x : Input) (p : Instalments.Policy) (a : Help) :=
  (checked x p,withheld (assistance x a))

def either (x : Input) (p : Instalments.Policy) (a : Help) :=
  let r := together x p a
  if r.2 then some Evidence.yes else r.1.map Prod.fst

theorem either_iff (x p a) :
    either x p a = some Evidence.yes ↔ Claim x p ∨
      ∃ b ∈ a.events, Basis (assistance x a) b := by
  rw [←yes]
  change _ ↔ _ ∨ ∃ b ∈ (assistance x a).blocked, _
  rw [←withheld_iff]
  unfold either together
  cases h : withheld (assistance x a) <;> cases q : checked x p <;> simp [h,q]
  next z => cases z <;> simp

theorem missing (x p a) (h : ¬Diary.AtCut x) (v : withheld (assistance x a)=false) :
    either x p a = none := by
  simp only [Diary.AtCut,←Trace.ordered_iff,←Bool.and_eq_true] at h
  simp [either,together,checked,h,v]

end Dogma.OfferScale.MeasuredLot
