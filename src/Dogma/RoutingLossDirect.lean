import Dogma.RoutingLoss



set_option autoImplicit false
namespace Dogma.RoutingLoss
open Recipient Redress Verification Verification.Request
open Redress.WrongPay (Story)



def firstOnly (x y : Pay) : Option Pay :=
  if y.what.giver=x.what.recipient then some x else none

def Flat (o : Origin) (f : File) (x : Pay) (ys : List Pay) :=
  ∀ y∈ys, ∀ t, Leg o f x t y ↔ Spent f x y t

theorem giver (f x y t) (h : Spent f x y t) :
    y.what.giver=x.what.recipient := h.2.2.2.2.1.1.symm

theorem sameHolder (x y : Pay) (e : y.what.giver=x.what.recipient) :
    fromHolder x y=x := by simp [fromHolder,e]

theorem oldFlat (f x ys) : Flat (firstOnly x) f x ys := by
  intro y _ t
  by_cases g : y.what.giver=x.what.recipient
  · simp [Leg,firstOnly,g,sameHolder _ _ g]
  · simp [Leg,firstOnly,g,show ¬ Spent f x y t from fun h => g (giver _ _ _ _ h)]

theorem directRows (o f x ys)
    (h : ∀ y ∈ ys, y.what.giver=x.what.recipient ∧ o y=some x) :
    Flat o f x ys := by
  intro y u t
  have k := h y u
  simp [Leg,k.2,sameHolder _ _ k.1]

theorem directSum (o f x t ys s) (flat : Flat o f x ys) :
    (run o f x t ys s).map State.reached =
    if flow f x t (fun _ => true) ys ≤ held x.what.recipient s.cash
    then some (s.reached + flow f x t (arrives f) ys)
    else none := by
  induction ys generalizing s with
  | nil => simp [run,flow]
  | cons y ys ih =>
    have link : select o f x t y=true ↔ sentOut f x y t=true :=
      (select_iff ..).trans ((flat y (List.mem_cons_self ..) t).trans (sent_iff ..).symm)
    have tail : Flat o f x ys := fun z i => flat z (List.mem_cons_of_mem _ i)
    rw [run,flow,flow]
    by_cases q : sentOut f x y t=true
    · have h := (sent_iff ..).mp q
      have g := giver _ _ _ _ h
      rw [if_pos (link.mpr q),if_pos (show sentOut f x y t=true ∧ true=true from ⟨q,rfl⟩)]
      split
      · next ok =>
        have diff : y.what.giver ≠ y.what.recipient := g ▸ h.2.1
        have k := sender f y s diff ok
        rw [g] at k
        have cap : flow f x t (fun _ => true) ys ≤ held x.what.recipient (advance f y s).cash ↔
            y.what.units + flow f x t (fun _ => true) ys ≤ held x.what.recipient s.cash := by omega
        rw [ih _ tail]
        simp only [cap]
        cases e : arrives f y <;> simp [advance,q,e,Nat.add_assoc]
      · next bad =>
        rw [g] at bad
        rw [if_neg (show ¬ y.what.units + flow f x t (fun _ => true) ys ≤ held x.what.recipient s.cash from by omega)]
        rfl
    · rw [if_neg (mt link.mp q)]
      simp [q,ih _ tail]

theorem directLedger (o v s t) (flat : Flat o s.receiver s.payment s.later) :
    ledger o v s t = WrongPay.ledger v s t := by
  have red := directSum _ _ _ t _ (start s.payment) flat
  have init : held s.payment.what.recipient (start s.payment).cash=s.payment.what.units := by
    simp [held,start]
  rw [init,show (start s.payment).reached=0 from rfl,Nat.zero_add] at red
  let close := fun n => settle s.receiver.bond.units (amount v s t n)
  have via (m : Option State) :
      m.map (fun r => close r.reached) = (m.map State.reached).map close := by cases m <;> rfl
  unfold ledger WrongPay.ledger routed
  rw [via,red]
  by_cases cap : flow s.receiver s.payment t (fun _ => true) s.later ≤ s.payment.what.units
  · simp only [cap,decide_eq_true cap,Bool.and_true,if_true,Option.map_some]
    dsimp only [close,amount]
    cases s.payment.time.through t <;> simp
  · simp [cap]

theorem directStory (o v s t) (flat : Flat o s.receiver s.payment s.later) :
    ledger o v s t = WrongPay.ledger v s t ∧ principal o v s t = WrongPay.principal v s t ∧
    historical o v s t = WrongPay.historical v s t ∧ claim o v s t = WrongPay.claim v s t := by
  have now := directLedger o v s t flat
  have past := oldRule o v s t (directLedger _ _ _ _ flat)
  exact ⟨now,by rw [principal,WrongPay.principal,now],past,
    by simp only [claim,WrongPay.claim,now,past]⟩

theorem directCut (o v l s xs t) (flat : Flat o s.receiver s.payment (before t s.later)) :
    evaluate o v l s xs t = Cut.combined v l s xs t := by
  have u := directLedger o v (Cut.history s t) t flat
  have k := oldRule o v (Cut.history s t) t (directLedger _ _ _ _ flat)
  simp only [evaluate,u,k,Cut.combined,Cut.application,Request.assess,WrongPay.claim]
  split
  · unfold WrongPay.ledger Cut.history
    cases routed v s.receiver s.payment (before t s.later) t <;> rfl
  · rfl



theorem legacy (v l s xs t) :
    let o := firstOnly s.payment
    evaluate o v l s xs t = Cut.combined v l s xs t ∧
    ledger o v s t = WrongPay.ledger v s t ∧ principal o v s t = WrongPay.principal v s t ∧
    historical o v s t = WrongPay.historical v s t ∧ claim o v s t = WrongPay.claim v s t :=
  ⟨directCut _ _ _ _ _ _ (oldFlat _ _ _),directStory _ _ _ _ (oldFlat _ _ _)⟩

end Dogma.RoutingLoss
