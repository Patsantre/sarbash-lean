import Dogma.EstateJoined
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral Mortal.Pool

def support (b : Case) (last : Moment) : Mortal.Pool.Support :=
  ⟨b.payment.primary.b,b.payment.i.surety,cap b,last⟩
def rows (b : Case) (e : Data) : Mortal.Pool.Ledger :=
  ⟨[],[b.payment.paid.delivery],e.paid⟩




def AfterAcceptance (b : Case) (e : Data) (last : Moment) :=
  b.cut.through last=true ∧
  e.accepted.date.through b.payment.move.date=true ∧
  b.payment.paid.delivery.what.units=b.payment.paid.attributed
instance (b e last) : Decidable (AfterAcceptance b e last) := by
  unfold AfterAcceptance; infer_instance

def pool (b : Case) (e : Data) (last : Moment) :=
  (inspect b e).bind fun _ =>
    if AfterAcceptance b e last then
      check (original b e) e.accepted b.cut e.known true false false (support b last) (rows b e)
    else none

theorem sameVolume (b e last) :
    volume (Mortal.Pool.title (inherited b e) (support b last)) b.cut e.paid=amount b e := by
  suffices ∀ ps, volume (Mortal.Pool.title (inherited b e) (support b last)) b.cut ps=
      volume (payable b e) b.cut ps from this _
  intro ps
  induction ps with
  | nil => rfl
  | cons a ps ih => rw [volume,volume,ih];rfl

theorem paidOnce (b : Case) (e : Data) (last) (z) (t : titleOf b=some z) :
    Qualifies (pledge (inherited b e) (support b last)) b.payment.paid.delivery ∧
    b.payment.paid.delivery.time=b.payment.move.date ∧ b.payment.move.date.through b.cut=true := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,visible,g,_,_,k,p,_,_,m,_⟩,_⟩ := (Papers.convey_iff ..).mp t
  obtain ⟨_,atTime,d,id,fromP,toK,obj,pos,limit⟩ := p
  refine ⟨⟨d,id,⟨?_,?_,m.1,obj.symm,rfl⟩,by omega⟩,atTime,visible⟩
  · exact k.2.1.trans fromP.symm
  · exact g.2.2.2.1.trans toK.symm

theorem timeline (b e y last) (h : inspect b e=some y)
    (live : b.cut.through last=true)
    (start : e.accepted.date.through b.payment.move.date=true) :
    Connected (original b e) e.accepted b.cut (inherited b e) (support b last) (rows b e) := by
  obtain ⟨⟨_,trace,back⟩,x,z,t,_⟩ := (inspect_iff ..).mp h
  obtain ⟨ok,k,v⟩ := paidOnce _ e last _ t
  obtain ⟨_,_,⟨fo,s,_⟩,_⟩ := (Papers.convey_iff ..).mp t
  obtain ⟨d,c,_⟩ := (selected ..).mp s
  refine ⟨rfl,x.2.2.2.2.2.2.2.2,rfl,Ne.symm (d ▸ fo.1),Ne.symm x.2.2.2.2.2.1,Ne.symm (c ▸ fo.2.1),
    live,rfl,trace,?_,?_⟩
  · intro a w
    have same : a=b.payment.paid.delivery := by simpa [rows] using w
    rw [same,k]
    exact ⟨ok,start,v⟩
  · intro a p
    obtain ⟨u,c,t⟩ := back _ p
    exact ⟨(direct_iff ..).mp (show (payable b e).direct a=true from (direct_iff ..).mpr u),c,t⟩

def balance (b : Case) (e : Data) : Mortal.Pool.Result :=
  let d := b.payment.primary.b.units
  let q := b.payment.paid.attributed
  ⟨inherited b e,0,q,amount b e,cap b,d-q,q,e.accepted.value-e.accepted.consumed-amount b e,
    q-amount b e⟩

theorem pool_agrees (b e y last) (h : inspect b e=some y)
    (live : b.cut.through last=true)
    (start : e.accepted.date.through b.payment.move.date=true)
    (exactPayment : b.payment.paid.delivery.what.units=b.payment.paid.attributed) :
    pool b e last=some (balance b e) := by
  simp only [pool,h,Option.bind,if_pos (show AfterAcceptance b e last from ⟨live,start,exactPayment⟩)]
  refine (check_iff ..).mpr ⟨_,_,handover _ _ _ h,timeline _ _ _ _ h live start,Nat.zero_le _,?_⟩
  obtain ⟨_,w,z,t,_⟩ := (inspect_iff ..).mp h
  obtain ⟨ok,k,v⟩ := paidOnce _ e last _ t
  have a : volume (pledge (inherited b e) (support b last)) b.cut (rows b e).aid=
      b.payment.paid.attributed := by
    simp only [rows,volume,k,v,(direct_iff ..).mpr ok,exactPayment,true_and,if_true,Nat.add_zero]
  have u := qualified _ _ t (record b e).estate rfl w.2.2.1 ((ready_iff ..).mp w).2.2.1
      _ w.2.2.2.2.2.2.2.1
  obtain ⟨p,l,_⟩ := bounds _ _ t
  have m : z.held=b.payment.primary.b.units-b.payment.paid.attributed := by omega
  unfold Mortal.Pool.split
  rw [a]
  change Option.map _ (Rank.dossier (record b e).estate b.cut b.payment.primary.b.units
    (cap b) b.payment.paid.attributed
    (volume (Mortal.Pool.title (inherited b e) (support b last)) b.cut e.paid))=_
  rw [show (record b e).fromHeir=amount b e from rfl] at u
  simp only [rows,sameVolume,u,Option.map_some,p,m]
  rfl


theorem pool_iff (b e last z) :
    pool b e last=some z ↔
      (∃ y, inspect b e=some y) ∧ AfterAcceptance b e last ∧ z=balance b e := by
  constructor
  · intro ok
    cases h : inspect b e with
    | none => simp [pool,h] at ok
    | some y =>
      by_cases scope : AfterAcceptance b e last
      · rw [pool_agrees b e y last h scope.1 scope.2.1 scope.2.2] at ok
        exact ⟨⟨y,rfl⟩,scope,(Option.some.inj ok).symm⟩
      simp [pool,h,scope] at ok
  rintro ⟨⟨y,h⟩,⟨a,v,x⟩,rfl⟩
  exact pool_agrees _ _ _ _ h a v x

end Dogma.Personal.Transfer.Inheritance.File
