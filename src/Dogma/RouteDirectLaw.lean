import Dogma.RouteDirect
set_option autoImplicit false
namespace Dogma.RoutingLoss.DirectPlus
open Recipient Redress
open Redress.WrongPay (Story)
open Verification Verification.Request

private def remedy (s : Story) (t : Moment) (previous : Option Account) :=
  let i := s.fault.breach
  previous.bind fun a =>
    if Fault.attributed s.fault && i.debt==s.receiver.bond && i.kind==Breach.missing &&
        s.payment.time.through i.event && i.event.through t && decide (0<a.openAmount)
    then Fault.award .business .text s.fault t s.harm else none

def historical (o v) (s : Story) (t : Moment) :=
  remedy s t (ledger o v s s.fault.breach.event)


def Grounds (o : Origin) (v : Reading) (s : Story) (t : Moment) (b : Bond) :=
  let i := s.fault.breach
  (∃ a, Record o v s i.event a ∧ 0<a.openAmount) ∧
  i.debt.debtor≠i.debt.creditor ∧ i.event.through s.fault.wrongful.atTime=true ∧
  i.debt=s.receiver.bond ∧ i.kind=.missing ∧ s.payment.time.through i.event=true ∧
  i.event.through t=true ∧ Fault.liable (Fault.resolve .business .text s.fault t)=.yes ∧
  Interest i t s.harm ∧ s.harm.id≠i.debt.key ∧ newDuty i s.harm=b

theorem historical_iff (o v s t b) : historical o v s t=some b ↔ Grounds o v s t b := by
  have test (c : Bool) (a : Option Bond) : (if c then a else none)=some b ↔ c=true ∧ a=some b := by
    cases c <;> simp
  simp only [historical,remedy,Option.bind_eq_some,test]
  simp only [Bool.and_eq_true,
    Fault.attributed_iff,Fault.attach,beq_iff_eq,decide_eq_true_eq,ledger_iff,Grounds,and_assoc]
  constructor
  · rintro ⟨a,h,d,w,e,k,p,m,g,rest⟩
    exact ⟨⟨a,h,g⟩,d,w,e,k,p,m,rest⟩
  · rintro ⟨⟨a,h,g⟩,d,w,e,k,p,m,rest⟩
    exact ⟨a,h,d,w,e,k,p,m,g,rest⟩


theorem separateDuty (o v s t b) (h : Grounds o v s t b) :
    b.key≠s.receiver.bond.key ∧ b.source=s.receiver.bond.key ∧
    b.basis=.derived s.receiver.bond.key ∧ b.debtor=s.receiver.bond.debtor ∧
    b.creditor=s.receiver.bond.creditor ∧ b.units=s.harm.units ∧
    b.object=.money s.harm.currency ∧ s.harm.linked=true ∧
    s.harm.atTime.inside s.fault.breach.event t=true := by
  obtain ⟨_,_,_,e,_,_,_,_,interest,ne,rfl⟩ := h
  obtain ⟨_,time,_,_,_,_,link,_⟩ := interest
  rw [←e]
  exact ⟨ne,rfl,rfl,rfl,rfl,rfl,rfl,link,time⟩


def evaluate (o : Origin) (v : Reading) (l : Limits) (s : Story)
    (xs : List (Item Ask)) (t : Moment) : Option Answer :=
  let h := Cut.history s t
  if scope s.receiver s.payment s.later xs t then
    (ledger o v h t).map fun a =>
      (rights l s.receiver.bond s.payment (before t xs) a, historical o v h t)
  else none


private theorem option_ext {α : Type} (x y : Option α) :
    x=y ↔ ∀ a, y=some a ↔ x=some a := by
  constructor
  · rintro rfl a; exact Iff.rfl
  · intro h
    cases x with
    | some a => exact ((h a).mpr rfl).symm
    | none =>
      cases y with
      | none => rfl
      | some a => exact (h a).mp rfl


def Permitted (o : Origin) (v : Reading) (l : Limits) (s : Story) (xs : List (Item Ask))
    (t : Moment) (z : Answer) :=
  Visible s xs t ∧ Record o v (Cut.history s t) t z.1.account ∧
  Effects l s.receiver.bond s.payment (before t xs) z.1 ∧
  ∀ b, z.2=some b ↔ Grounds o v (Cut.history s t) t b

theorem evaluate_iff (o v l s xs t z) :
    evaluate o v l s xs t = some z ↔ Permitted o v l s xs t z := by
  cases z with
  | mk p q =>
    unfold evaluate Permitted
    dsimp only
    split
    · next h =>
      have duty : historical o v (Cut.history s t) t=q ↔
          ∀ b, q=some b ↔ Grounds o v (Cut.history s t) t b := by
        rw [option_ext]
        simp only [historical_iff]
      simp only [Option.map_eq_some',Prod.mk.injEq,ledger_iff,effects_iff,duty,
        (visible_iff ..).mp h,true_and]
      constructor
      · rintro ⟨a,u,⟨rfl,g⟩,k⟩; exact ⟨u,g,k⟩
      · rintro ⟨u,g,k⟩; exact ⟨_,u,⟨rfl,g⟩,k⟩
    · next h => simp [mt (visible_iff ..).mpr h]

theorem rejected_iff (o v l s xs t) : evaluate o v l s xs t = none ↔
    ¬(Visible s xs t ∧ ∃ a, Record o v (Cut.history s t) t a) := by
  simp only [evaluate,← visible_iff,← ledger_iff]
  cases scope s.receiver s.payment s.later xs t <;>
    cases ledger o v (Cut.history s t) t <;> simp

theorem independent (o v s t l l' xs ys p q)
    (u : evaluate o v l s xs t=some p) (w : evaluate o v l' s ys t=some q) :
    p.1.account=q.1.account ∧ p.1.claim=q.1.claim ∧ p.2=q.2 := by
  obtain ⟨_,a,g,k⟩ := (evaluate_iff ..).mp u
  obtain ⟨_,b,d,j⟩ := (evaluate_iff ..).mp w
  have same := Option.some.inj (((ledger_iff ..).mpr a).symm.trans ((ledger_iff ..).mpr b))
  refine ⟨same,(option_ext ..).mpr ?_,(option_ext ..).mpr fun e => (j e).trans (k e).symm⟩
  intro e
  rw [g.2.2.2.2 e,d.2.2.2.2 e,same]


theorem duty_iff (o v l s xs t z b) (ok : evaluate o v l s xs t=some z) :
    let h := Cut.history s t
    let i := s.fault.breach
    z.2=some b ↔
      amount v h i.event (arrivals o h i.event) +
        volume s.receiver.bond i.event h.later < s.receiver.bond.units ∧
      i.debt.debtor≠i.debt.creditor ∧ i.event.through s.fault.wrongful.atTime=true ∧
      i.debt=s.receiver.bond ∧ i.kind=.missing ∧ s.payment.time.through i.event=true ∧
      i.event.through t=true ∧ Fault.liable (Fault.resolve .business .text s.fault t)=.yes ∧
      Interest i t s.harm ∧ s.harm.id≠i.debt.key ∧ newDuty i s.harm=b := by
  obtain ⟨_,a,_,e⟩ := (evaluate_iff ..).mp ok
  have gap (c : Account) (g : Record o v (Cut.history s t) s.fault.breach.event c) :
      0<c.openAmount ↔ amount v (Cut.history s t) s.fault.breach.event
        (arrivals o (Cut.history s t) s.fault.breach.event) +
        volume s.receiver.bond s.fault.breach.event (Cut.history s t).later < s.receiver.bond.units := by
    have w := count _ _ _ _ _ g
    rw [← (settle_iff ..).mpr w]
    simp only [settle,Cut.history]
    omega
  dsimp only
  rw [e]
  constructor
  · rintro ⟨⟨c,g,k⟩,rest⟩
    exact ⟨(gap c g).mp k,rest⟩
  · rintro ⟨k,d,w,h,m,x,y,rest⟩
    obtain ⟨c,g,_⟩ := prior _ _ _ _ _ _ y a
    exact ⟨⟨c,g,(gap c g).mpr k⟩,d,w,h,m,x,y,rest⟩


theorem accounting (o v l s xs t z) (h : evaluate o v l s xs t=some z) :
    let a := z.1.account
    let u := Cut.history s t
    a.credited + a.openAmount = s.receiver.bond.units ∧
    a.credited + a.extra =
      amount v u t (arrivals o u t) + volume s.receiver.bond t u.later ∧
    (∀ d, z.1.claim=some d ↔ Outstanding s.receiver.bond a d) ∧
    ∀ y∈u.later, y.time.through t=true → Qualifies s.receiver.bond y →
      ¬Leg o s.receiver s.payment t y := by
  obtain ⟨_,q,g,_⟩ := (evaluate_iff ..).mp h
  have b := count _ _ _ _ _ q
  exact ⟨b.1,b.2.1,g.2.2.2.2,fun _ m k w => distinct q.1 m k w⟩

theorem oldAmount (o v s t a) (ok : RoutingLoss.Record o v s t a)
    (known : Separate o s t) (noneAdded : volume s.receiver.bond t s.later=0) :
    ledger o v s t=some a := by
  rw [ledger,if_pos ((clear_iff ..).mpr known),(RoutingLoss.ledger_iff ..).mpr ok]
  have b := (settle_iff ..).mp (visibleAmount _ _ _ _ _ ok).symm
  simp only [Option.map,noneAdded,Nat.add_zero,b.2.1]
  exact congrArg some (visibleAmount _ _ _ _ _ ok).symm

end Dogma.RoutingLoss.DirectPlus
