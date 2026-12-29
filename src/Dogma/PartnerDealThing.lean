import Dogma.PartnerDeal
import Dogma.WholeDelivery





set_option autoImplicit false
namespace Dogma.PartnerDeal
open Secondary Secondary.Means.Instant
open Instalments

structure Division where
  rule : Whole.Reading
  facts : Whole.Facts

def whole (v : Division) (b : Book) (d : Writ) (x : Case) :=
  !Whole.physical v.rule v.facts && Offset.tangible d.what.body.object &&
    !x.a.claim.fungible && x.a.b.units == 1 && x.g.link.bound == 1 &&
    d.what.body.quantity == 1 && decide (paid b x.a d.time ≤ 1)

def Single (v : Division) (b : Book) (d : Writ) (x : Case) :=
  Whole.Excepted v.rule v.facts ∧ (∃ i, d.what.body.object=.thing i) ∧
  x.a.claim.fungible=false ∧ x.a.b.units=1 ∧ x.g.link.bound=1 ∧
  d.what.body.quantity=1 ∧ paid b x.a d.time ≤ 1

theorem indivisible (v b d x) : whole v b d x=true ↔ Single v b d x := by
  simp [whole,Single,Offset.tangible_iff,Whole.physical_iff,and_assoc]

def transfer (v : Division) (b : Book) (d : Writ) : Option Bool := do
  let x ← select b d
  if whole v b d x then
    some (decide (0 < window x d) && (rows b x.a d.time).isEmpty)
  else none

theorem exactObject {v b d x} (ok : Bound b d x) (h : Single v b d x) :
    (∃ i, x.a.b.object=.thing i ∧ d.what.body.object=.thing i ∧
      x.g.link.debt.object=.thing i) ∧ x.h.request.what.amount=1 ∧
    (∀ y : Offset.Claim, Offset.sameKind x.a.claim y=false) ∧
    (∀ f : Bank, correct x.a.b f=false) := by
  obtain ⟨_,⟨i,m⟩,nf,u,_,_,_⟩ := h
  obtain ⟨_,_,_,lk,_,_,_,_,_,_,_,obj,_,_,_,_,first,_⟩ := ok.2.2.2.2
  have a : x.a.b.object=.thing i := obj.symm.trans m
  have addr := (addressed_iff ..).mp first
  have pos : 0 < x.h.request.what.amount := addr.2.2.2.2.1
  have am : x.h.request.what.amount ≤ x.g.link.debt.units := addr.2.2.2.2.2.1
  rw [lk,u] at am
  refine ⟨⟨i,a,m,by rw [lk,a]⟩,by omega,?_,?_⟩
  · intro y
    apply Bool.eq_false_iff.mpr
    intro e
    have z : x.a.claim.b.object=.thing i := a
    simpa [z,nf] using ((Offset.kind_iff ..).mp e).2
  · intro f
    simp [correct,a]

theorem singleReceipt {v b d x} (ok : Bound b d x) (h : Single v b d x) :
    rows b x.a d.time=[] ∨
    ∃ e, rows b x.a d.time=[e] ∧ e.what.units=1 ∧ e.deal=d.deal ∧
      e.what.forKey=d.what.key ∧ e.what.object=d.what.body.object ∧
      e.what.recipient=d.what.body.byWhom ∧ e.time.earlier d.time=true ∧ Posted b x.a d.time e := by
  have lim := h.2.2.2.2.2.2
  have id := identity ok
  obtain ⟨_,_,_,_,_,_,_,_,wh,_,_,obj,_,_,_,_,_,_,_,_,_,post⟩ := ok.2.2.2.2
  unfold paid at lim
  cases k : rows b x.a d.time with
  | nil => exact Or.inl rfl
  | cons e es =>
    have em : e ∈ rows b x.a d.time := by rw [k];simp
    have p := (post e em).1
    have j := (entered ..).mp em
    have pos := p.2.2.1
    rw [k,Presentation.Members.Receipts.total] at lim
    cases es with
    | nil =>
      exact .inr ⟨e,rfl,by omega,j.2.2.1.trans id.2.1,j.2.2.2.trans id.2.2.1,
        p.2.1.trans obj.symm,p.1.trans wh.symm,p.2.2.2.2.1,p⟩
    | cons f fs =>
      have m := (post f (by rw [k];simp)).1.2.2.1
      rw [Presentation.Members.Receipts.total] at lim
      omega

theorem transfer_iff (v b d q) : transfer v b d=some q ↔
    ∃ x, Bound b d x ∧ Single v b d x ∧
      (q=true ↔ Trigger x d 1 ∧ rows b x.a d.time=[]) := by
  have step (x : Case) (u : Bound b d x) (s : Single v b d x) :
      (decide (0 < window x d) && (rows b x.a d.time).isEmpty)=q ↔
      (q=true ↔ Trigger x d 1 ∧ rows b x.a d.time=[]) := by
    have eq := sequence u
    rw [s.2.2.2.2.2.1,(exactObject u s).2.1] at eq
    have free : (rows b x.a d.time).isEmpty=true ↔ rows b x.a d.time=[] := by
      cases rows b x.a d.time <;> simp [List.isEmpty]
    rw [eq_comm,Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,free]
    have a : 0 < window x d ↔ Trigger x d 1 := by simpa using eq
    rw [a]
  simp only [transfer,bind,Option.bind_eq_some,selected]
  apply exists_congr
  intro x
  apply and_congr_right
  intro u
  cases k : whole v b d x with
  | false => simp [←indivisible,k]
  | true =>
    have s := (indivisible ..).mp k
    simp only [if_true,Option.some.injEq,step x u s,and_iff_right s]

theorem delivered {v b d x} (ok : Bound b d x) (h : Single v b d x)
    (got : ∃ e, e ∈ rows b x.a d.time) : transfer v b d=some false := by
  obtain ⟨e,m⟩ := got
  refine (transfer_iff ..).mpr ⟨x,ok,h,?_⟩
  have ne : rows b x.a d.time ≠ [] := by intro t; rw [t] at m; cases m
  simp [ne]

theorem notCash (v b) (d : Presentation.Demand) : transfer v b (fromCash d)=none := by
  cases e : transfer v b (fromCash d) with
  | none => rfl
  | some q =>
    obtain ⟨_,_,h,_⟩ := (transfer_iff ..).mp e
    obtain ⟨i,k⟩ := h.2.1
    cases k

end Dogma.PartnerDeal
