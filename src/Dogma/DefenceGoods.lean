import Dogma.DefenceScope


set_option autoImplicit false
namespace Dogma.Plural.Defence.Goods

structure Dispute where
  key : Key
  deal : Deal
  creditor : Person
  history : Exchange.Case

def reason (d : Dispute) (names : List Person) (common : Bool) : Reason :=
  ⟨d.key,d.deal,d.creditor,if common then .shared else .parties names,.goods d.history⟩

def beneficiaries (f : File) (t : Moment) (d : Dispute) (names : List Person) (b : Bool) :=
  f.group.payers.ids.filter (fun p => owns f t p (reason d names b))

def answer (f : File) (t : Moment) (d : Dispute) (names : List Person) (e : Evidence) :=
  e.options.map (fun b => (b,beneficiaries f t d names b))

theorem options (f t d names e b ps) : (b,ps) ∈ answer f t d names e ↔
    e.allows b=true ∧ beneficiaries f t d names b=ps := by
  simp [answer,List.mem_map,Evidence.option_iff]
  exact ⟨fun ⟨_,h,rfl,m⟩ => ⟨h,m⟩,fun ⟨h,m⟩ => ⟨_,h,rfl,m⟩⟩

theorem ground_iff (f t d names b p) :
    p ∈ beneficiaries f t d names b ↔
    Frame f ∧ f.key=d.key ∧ f.deal=d.deal ∧
    p ∈ f.group.payers.ids ∧ d.creditor ∈ f.group.holders.ids ∧
    (if b then commonGoods f d.creditor t d.history=true
     else p ∈ names ∧ valid f p d.creditor t (.goods d.history)=true) := by
  cases b <;>
    simp [beneficiaries,List.mem_filter,owns_iff,Own,reason,ground,
      and_assoc,and_left_comm,and_comm]

theorem commonNames (f t d xs ys) :
    beneficiaries f t d xs true = beneficiaries f t d ys true := rfl

theorem indivisible {f t d names e b ps qs}
    (one : (b,ps) ∈ answer f t d names e) (two : (b,qs) ∈ answer f t d names e) :
    ps=qs := ((options ..).mp one).2.symm.trans ((options ..).mp two).2

open Trials
def both (es : List (Item Delivery)) (e : Evidence) :=
  answer house now ⟨7,17,20,{missing 10 with xs:=es}⟩ [10,11] e

theorem examples :
    both [] .yes = [(true,[10,11])] ∧ both [] .no = [(false,[10])] ∧
    both [] .unknown = [(false,[10]),(true,[10,11])] ∧
    both [paidOther] .yes = [(true,[])] ∧
    both [paidOther] .no = [(false,[10])] ∧
    both [paidOther] .unknown = [(false,[10]),(true,[])] ∧
    both [paidOther] .conflict = [] := by decide
end Dogma.Plural.Defence.Goods
