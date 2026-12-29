import Dogma.DefencePleadingTests
import Dogma.AllPayers




set_option autoImplicit false
namespace Dogma.Plural.Defence.Delivery
open Pleading (Suit)
structure Answer where
  claim : Suit
  defendant : Person
  deriving Repr, DecidableEq
abbrev Response := Item Answer

def price (f : File) (k : Person) (a : Exchange.Case) :=
  let d := a.p.second.debtor
  Exchange.pair a.p && f.group.holders.ids==[k] && f.group.payers.member d && a.p.second==f.route d k &&
    a.p.first.conduct==.doAct && merchandise a.p.first.object &&
    Foreign.money f.object && oneSale f a

theorem linked (f k a) :
    price f k a=true ↔ Exchange.Linked a.p ∧ f.group.holders.ids=[k] ∧ a.p.second.debtor∈f.group.payers.ids ∧
      a.p.second=f.route a.p.second.debtor k ∧ a.p.first.conduct=.doAct ∧
      (∃ n,a.p.first.object=.thing n) ∧ (∃ n,f.object=.money n) ∧ oneSale f a=true := by
  simp [price,Exchange.pair_iff,Parties.member_iff,merchandise_iff,Foreign.money_iff,and_assoc]

def route (s : Suit) (x : Response) (a : Exchange.Case) (complete seen : Moment) :=
  let f := s.what.file
  wellFormed f && external f s.what.defendant s.what.holder &&
    s.deal==f.deal && 0<s.what.requested && x.deal==s.deal && x.what.claim==s &&
    x.what.defendant==s.what.defendant && s.uid != x.uid &&
    price f s.what.holder a && Trace.ordered a.xs &&
    s.time.earlier x.time && x.time.through complete && complete.through seen &&
    a.xs.all fun e => e.uid != s.uid && e.uid != x.uid && e.time != s.time && e.time != x.time

theorem links (s x a complete seen) : route s x a complete seen=true ↔
    Frame s.what.file ∧ s.what.defendant∈s.what.file.group.payers.ids ∧
    s.what.holder∈s.what.file.group.holders.ids ∧ s.deal=s.what.file.deal ∧
    0<s.what.requested ∧ x.deal=s.deal ∧ x.what.claim=s ∧ x.what.defendant=s.what.defendant ∧
    s.uid≠x.uid ∧ price s.what.file s.what.holder a=true ∧ Trace.Admissible a.xs ∧
    s.time.earlier x.time=true ∧ x.time.through complete=true ∧ complete.through seen=true ∧
    ∀ e∈a.xs,e.uid≠s.uid ∧ e.uid≠x.uid ∧ e.time≠s.time ∧ e.time≠x.time := by
  simp [route,frame_iff,endpoints,Trace.ordered_iff,List.all_eq_true,and_assoc]

def amount (f : File) (k : Person) (t : Moment) (a : Exchange.Case) :=
  Passive.received ⟨f,{}⟩ ((Trace.snapshot a.xs f.deal t).map fun e =>
    ⟨e.uid,e.deal,e.time,⟨e.what.forKey,.paid e.what.giver e.what.recipient e.what.object
      (if e.what.recipient=k then e.what.units else 0)⟩⟩)

structure At where
  left : Nat
  withoutGoods : Bool
  suspendAll : Bool
  deriving Repr, DecidableEq

def stage (s : Suit) (a : Exchange.Case) (t : Moment) :=
  let f := s.what.file
  let k := s.what.holder
  let n := f.face-amount f k t a
  let noGoods := a.due.earlier t && volume a.p.first t a.xs==0 && 0<n
  At.mk n noGoods (noGoods && n==f.face && commonGoods f k t a)

def both (s : Suit) (x : Response) (a : Exchange.Case) (complete seen : Moment) :=
  if route s x a complete seen then some (stage s a s.time,stage s a x.time)
  else none

theorem claimAndReply (s x a c t u w) :
    both s x a c t=some (u,w) ↔
    route s x a c t=true ∧ stage s a s.time=u ∧ stage s a x.time=w := by
  cases h : route s x a c t <;> simp [both,h,and_assoc]

theorem unpaid (s a t) : (stage s a t).withoutGoods=true ↔
    a.due.earlier t=true ∧ Received a.p.first t a.xs 0 ∧
      amount s.what.file s.what.holder t a<s.what.file.face := by
  have pos (x y : Nat) : 0<x-y ↔ y<x := by omega
  simp [stage,received_iff,pos,and_assoc]

theorem right {s a t}
    (frame : Frame s.what.file) (holder : s.what.holder∈s.what.file.group.holders.ids)
    (h : (stage s a t).suspendAll=true) (p : Person) (i : p∈s.what.file.group.payers.ids) :
    (stage s a t).withoutGoods=true ∧ owns s.what.file t p
      ⟨s.what.file.key,s.what.file.deal,s.what.holder,.shared,.goods a⟩=true := by
  have k := (Bool.and_eq_true ..).mp h
  exact ⟨((Bool.and_eq_true ..).mp k.1).1,
    (owns_iff ..).mpr ⟨frame,rfl,rfl,i,holder,.inl rfl,k.2⟩⟩
theorem sameClaim (s : Suit) (a : Exchange.Case) (t : Moment) (p : Person) :
    stage {s with what:={s.what with defendant:=p}} a t=stage s a t := rfl

theorem smaller {s a t}
    (somePaid : 0<amount s.what.file s.what.holder t a)
    (rest : amount s.what.file s.what.holder t a<s.what.file.face)
    (late : a.due.earlier t=true) (noneYet : Received a.p.first t a.xs 0) :
    (stage s a t).withoutGoods=true ∧ (stage s a t).suspendAll=false := by
  refine ⟨(unpaid ..).mpr ⟨late,noneYet,rest⟩,?_⟩
  have ne : s.what.file.face-amount s.what.file s.what.holder t a≠s.what.file.face := by omega
  simp [stage,ne]
end Dogma.Plural.Defence.Delivery
