import Dogma.PenaltyBoundary
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit



def comparison (x : Award) (xs : List Row) (e : Row) : Substitute.Episode :=
  let amount := (balance x.fine e.time (received xs)).credited
  let p := {e.what.cash with forKey:=x.suit.obligation.key,units:=amount}
  ⟨x.terms,e.what.paper,⟨e.uid,e.deal,e.time,p⟩,e.what.reached,none⟩

theorem asFee (m x xs t out e) (h : inspect m x xs t=some out) (i : e∈out) :
    inLieu x.suit t x.currency (comparison x xs e)=true := by
  obtain ⟨_,claim,mem,time,cross⟩ := (found ..).mp ⟨out,h,i⟩
  obtain ⟨_,_,deal,_,_,giver,recipient,_,money,intent,asset,no,amount,pos,assent,existed⟩ := claim
  have u : e.time.through e.time=true := by simp [Moment.through]
  have q := liquidated _ _ _ _ cross _ u
  obtain ⟨paper,dated⟩ := cross.2.2.1 e mem u cross.1
  have wire := (direct_iff ..).mpr cross.1.2
  simp only [Bond.direct,transfer,Bool.and_eq_true,beq_iff_eq] at wire
  obtain ⟨⟨⟨⟨⟨⟨_,eq⟩,_⟩,who⟩,other⟩,what⟩,_⟩ := wire
  apply (inLieu_iff ..).mpr
  refine ⟨(alternative_iff ..).mpr ⟨intent,asset.trans money,assent,?_⟩,existed,cross.2.1.1,Or.inl no⟩
  exact ⟨cross.1.1,paper,eq.trans deal,rfl,who.trans giver,other.trans recipient,
    Or.inr ⟨_,asset.trans money⟩,what.trans asset.symm,pos,by simp [comparison,q,amount],
    dated,time,fun u => Bool.noConfusion (no.symm.trans u)⟩

theorem released (m x xs t out e) (h : inspect m x xs t=some out) (i : e∈out) :
    ceased .either x.suit t none (some (comparison x xs e))=true ∧
    accordAt x.suit t (some (comparison x xs e))=some e.time := by
  have u := asFee _ _ _ _ _ _ h i
  exact ⟨(each ..).mpr (Or.inr ⟨_,rfl,_,u⟩),(accord_date ..).mpr ⟨_,rfl,⟨_,u⟩,rfl⟩⟩

theorem beforeFinish (m x xs t out e) (h : inspect m x xs t=some out) (i : e∈out)
    (u) (q : x.suit.completed=some u) : e.time.earlier u=true :=
  beforeDone _ _ _ _ _ (asFee _ _ _ _ _ _ h i) q

theorem separate (x : Award) (t : Moment) (nm : Named x t) (xs : List (Item Delivery)) :
    Received x.suit.obligation t (xs.filter x.fine.direct) 0 ∧
    volume x.suit.obligation t (xs.filter fun q => !x.fine.direct q)=volume x.suit.obligation t xs := by
  induction xs with
  | nil => exact ⟨.start,rfl⟩
  | cons e xs ih =>
    cases a : x.fine.direct e with
    | false => simpa [List.filter_cons,a,volume,ih.2] using ih.1
    | true =>
      have miss : ¬Qualifies x.suit.obligation e := by
        intro p
        exact nm.2.1 (((direct_iff ..).mp a).2.1.symm.trans p.2.1)
      have no : x.suit.obligation.direct e≠true := fun u => miss ((direct_iff ..).mp u)
      simp only [List.filter_cons,a,if_true,Bool.not_true,Bool.false_eq_true,if_false]
      exact ⟨.omitEvent ih.1 (fun r => miss r.2),by simp [volume,no,ih.2]⟩
end Dogma.Redress.Release.Penalty.Series
