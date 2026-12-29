import Dogma.BeforePayment


set_option autoImplicit false
namespace Dogma.Redress.WrongPay.Effect
open Recipient

theorem sameFlow (f : File) (x t a ys) (c : Bool) :
    flow {f with careful:=c} x t a ys=flow f x t a ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [flow,flow,ih]; rfl

theorem care (v f x ys t c) :
    routed v {f with careful:=c} x ys t=routed v f x ys t := by
  unfold routed
  simp only [sameFlow]
  rfl

def alter (s : Story) (c : Bool) (d : Fault.File) :=
  {s with receiver:={s.receiver with careful:=c},fault:=d}

theorem debt (v s t c d) : ledger v (alter s c d) t=ledger v s t ∧
    principal v (alter s c d) t=principal v s t := by
  have a : ledger v (alter s c d) t=ledger v s t := care ..
  exact ⟨a,by rw [principal,principal,a];rfl⟩

theorem timely (v s a) (done : ledger v s s.fault.breach.event=some a)
    (full : a.openAmount=0) :
    principal v s s.fault.breach.event=none ∧ ∀ t, claim v s t=none := by
  constructor
  · rw [principal,done]
    simp [Verification.stillOwed,full]
  · intro t
    cases e : claim v s t with
    | none => rfl
    | some z =>
      obtain ⟨x,h,_,_,_,_,_,pos,_⟩ := (past ..).mp ((compensation ..).mp e).2
      have link : a=x := Option.some.inj (done.symm.trans ((routed_iff ..).mpr h))
      rw [←link,full] at pos
      exact False.elim (Nat.lt_irrefl _ pos)

open Relay Fault.Trials
def late := {confirmed with later:=[sentTo 20 100 2 6]}
def onTime := {confirmed with later:=[sentTo 20 100 2 4]}
theorem compare :
    report onTime ⟨6,2⟩=(some 0,none) ∧
    report late ⟨6,2⟩=(some 0,some 9) ∧
    report (alter confirmed false confirmed.fault) ⟨6,2⟩=(some 70,some 9) ∧
    report (alter confirmed true (sent .forged yes).fault) ⟨6,2⟩=(some 70,none) ∧
    report confirmed ⟨8,2⟩=(some 0,some 9) ∧
    principal .author confirmed ⟨8,2⟩=none ∧
    report {confirmed with later:=[sentTo 21 100 2]} ⟨6,2⟩=(some 100,some 9) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.WrongPay.Effect
