import Dogma.SecuritiesSequence
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.SecuritiesPerformance.Sequence
open Cession (Right)
open SecurityInKind

variable {f : Case} {t : Moment} {b : Book} {us : List Lot} {used : Nat}



theorem accounting (h : Course f t used us b) (s : used ≤ f.stock.available) :
    total f t + used + registered us ≤ f.original.b.units ∧
    b.balance=initial f (total f t + used + registered us) ∧
    used+registered us+b.room=f.cover.cap ∧ used+registered us≤f.stock.available ∧
    acquired b.awards=registered us ∧ registered us=units us ∧
    b.awards.length=us.length := by
  induction h with
  | done paid lim funds =>
    rw [(recordTotal ..).mpr paid]
    exact ⟨funds,rfl,lim,s,rfl,rfl,rfl⟩
  | @add n used u z us b _ first _ ih =>
    obtain ⟨_,_,_,_,supply,_⟩ := extent first
    have qty := first.recorded
    obtain ⟨room,fin,lim,stock,bought,unitsEq,count⟩ := ih (by omega)
    change total f t + used + (u.record.what.units + registered us) ≤ _ ∧
      b.balance = initial f (total f t + used + (u.record.what.units + registered us)) ∧
      used+(u.record.what.units + registered us)+b.room=_ ∧
      used+(u.record.what.units + registered us)≤_ ∧
      z.share.acquired.b.units+acquired b.awards=u.record.what.units+registered us ∧
      u.record.what.units+registered us=u.act.raw.attributed+units us ∧
      b.awards.length+1=us.length+1
    exact ⟨by omega,by rw [fin];congr 1;omega,by omega,by omega,by omega,by rw [first.1.2.2.2.2.1.2.2.2,unitsEq],by omega⟩

theorem balance (ok : read f t us=some b) :
    total f t + acquired b.awards + b.balance.b.units=f.original.b.units ∧
    acquired b.awards + b.room=f.cover.cap ∧
    acquired b.awards ≤ f.stock.available ∧
    acquired b.awards=registered us ∧ b.awards.length=us.length := by
  obtain ⟨k,h,lim,stock,a,_,l⟩ :=
    accounting ((read_iff ..).mp ok).2 (Nat.zero_le _)
  have v := congrArg (fun r : Right => r.b.units) h
  change b.balance.b.units=f.original.b.units-(total f t+0+registered us) at v
  exact ⟨by omega,by omega,by omega,a,l⟩



theorem item (h : Course f t used us b) (z : Award) (m : z∈b.awards) :
    ∃ u ∈ us, ∃ k n, used ≤ k ∧ Dogma.Received f.original.b t (available f u) n ∧
      Due f t (initial f (n+k)) k u z ∧
      z.share.acquired.b.units=u.record.what.units ∧
      z.share.prior.b.units + u.record.what.units + (n+k)=f.original.b.units := by
  induction h with
  | done => contradiction
  | @add n used u w us b paid first _ ih =>
    rcases List.mem_cons.mp m with rfl|g
    · have recd := first.recorded
      obtain ⟨pos,qty,left,_⟩ := extent first
      have avail : (initial f (n+used)).b.units=f.original.b.units-(n+used) := rfl
      exact ⟨u,List.mem_cons_self ..,used,n,Nat.le_refl _,paid,first,recd,by omega⟩
    · obtain ⟨v,l,k,j,hk,p,a,d,r⟩ := ih g
      exact ⟨v,List.mem_cons_of_mem _ l,k,j,by omega,p,a,d,r⟩

theorem beforeAll {u : Lot} (h : ∀ a∈f.prior, a.time.earlier u.act.raw.delivery.time=true) :
    before f t u=total f t := by
  have eq (xs : List (Item Delivery)) (g : ∀ a∈xs, a.time.earlier u.act.raw.delivery.time=true) :
      xs.filter (fun e => e.time.earlier u.act.raw.delivery.time)=xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons,g x (by simp),if_true]
      rw [ih fun a p => g a (by simp [p])]
  unfold before available total
  rw [eq _ h]

def Earlier (f : Case) (us : List Lot) :=
  ∀ a∈f.prior, ∀ u∈us, a.time.earlier u.act.raw.delivery.time=true

theorem previousOrder (h : Earlier f us) : Order f t us ↔ Ready f t us := by
  have g : ∀ a∈f.prior, ∀ u∈us, a.time.earlier u.act.raw.delivery.time=true ∨
      u.act.move.date.earlier a.time=true := fun a m u p => .inl (h a m u p)
  constructor
  · rintro ⟨a,b,_,c⟩; exact ⟨a,b,h,c⟩
  · rintro ⟨a,b,_,c⟩; exact ⟨a,b,g,c⟩

theorem shrink {u z} {v : Nat} (p : Due f t (initial f (v+used)) used u z) :
    z.share.prior=initial f (v+(used+u.record.what.units)) := by
  rw [p.2.2.1.1,p.1.2.2.2.2.1.2.2.2]
  simp [initial,Nat.sub_sub,Nat.add_assoc]

theorem oldWalk (pre : Earlier f us) (n : Nat) (bound : total f t+n ≤ f.original.b.units) :
    walk f t n us=enter f t (initial f (total f t+n)) n us := by
  induction us generalizing n with
  | nil => simp [walk,enter,bound]
  | cons u us ih =>
    have q : before f t u=total f t := beforeAll (fun a m => pre a m u (by simp))
    rw [walk,enter,q]
    cases h : step f t (initial f (total f t+n)) n u with
    | none => rfl
    | some z =>
      have p := (step_iff ..).mp h
      have amt := (extent p).2.2.1
      have l : (initial f (total f t+n)).b.units=f.original.b.units-(total f t+n) := rfl
      have c := p.1.2.2.2.2.1.2.2.2
      have early : Earlier f us := fun a m v g => pre a m v (by simp [g])
      simp only [bind, Option.bind, shrink p, p.recorded, ih early (n+u.record.what.units) (by omega)]

theorem oldAnswer (pre : Earlier f us) : read f t us=settleBook f t us := by
  have same : order f t us=ready f t us :=
    Bool.eq_iff_iff.mpr ((order_iff ..).trans ((previousOrder pre).trans (ready_iff ..).symm))
  by_cases h : total f t≤f.original.b.units
  · rw [read,same,settleBook]
    have v : volume f.original.b t f.prior≤f.original.b.units := h
    rw [oldWalk pre 0 h]
    simp [v,total]
  · have no : read f t us=none := by
      cases g : read f t us with
      | none => rfl
      | some b => have z := (balance g).1; omega
    rw [no]
    have v : ¬ volume f.original.b t f.prior≤f.original.b.units := h
    simp [settleBook,v]

end Dogma.SecuritiesPerformance.Sequence
