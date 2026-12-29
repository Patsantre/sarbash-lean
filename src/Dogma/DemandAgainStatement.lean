import Dogma.DemandAgainHistory
import Dogma.SecondaryBatchAnswer



set_option autoImplicit false
namespace Dogma.DemandAgain
open Secondary Secondary.Triangle Secondary.Triangle.Opposition
open Secondary.Correspondence.Settlement
open Writ Writ.Requests



structure Plea where
  sender : Person
  recipient : Person
  responds : Key
  ground : Key
  deriving DecidableEq, Repr

abbrev DeliveryNote := Item Plea



def header (w : DeliveryNote) (q : Bill) : Step := ⟨w.uid,w.deal,w.time,.ask q.what⟩

def delivered (s : Requests.File) (xs : List Step) (q : Bill) (c : Moment) (w : DeliveryNote) :=
  w.what==⟨s.objection.holder,q.what.creditor,q.uid,s.objection.id⟩ &&
  q.time.earlier w.time && w.time.through c &&
  w.uid != s.objection.id && fresh s c (header w q) &&
  (visible xs c++[asking q]).all (fun a => a.uid != w.uid && a.time != w.time)

def Directed (s : Requests.File) (xs : List Step) (q : Bill) (c : Moment) (w : DeliveryNote) :=
  w.what.sender=s.objection.holder ∧ w.what.recipient=q.what.creditor ∧
  w.what.responds=q.uid ∧ w.what.ground=s.objection.id ∧
  q.time.earlier w.time=true ∧ w.time.through c=true ∧
  w.uid≠s.objection.id ∧ Fresh s c (header w q) ∧
  ∀ a∈visible xs c++[asking q],a.uid≠w.uid ∧ a.time≠w.time

theorem directed_iff (s xs q c w) : delivered s xs q c w=true ↔ Directed s xs q c w := by
  have empty {α : Type} (u : Option α) : u.isNone=true ↔ u=none := by cases u <;> simp
  obtain ⟨i,d,t,⟨fromP,toP,against,reason⟩⟩ := w
  simp [delivered,Directed,fresh,Fresh,List.all_eq_true,and_assoc,empty]



def follow (s : Requests.File) (xs : List Step) (q : Bill) (c : Moment) :=
  q.time.through c && visible xs c==visible xs q.time &&
  Requests.valid s c (visible xs c++[asking q]) && (root s c).isSome && (checkAt s c).isSome

def Follow (s : Requests.File) (xs : List Step) (q : Bill) (c : Moment) :=
  q.time.through c=true ∧ visible xs c=visible xs q.time ∧
  Valid s c (visible xs c++[asking q]) ∧
  (∃ t,Entitled s.share s.start s.clock (dated s c) s.es t) ∧ ∃ b,Conditions s c b

theorem follow_iff (s xs q c) : follow s xs q c=true ↔ Follow s xs q c := by
  have present {α : Type} (u : Option α) : u.isSome=true ↔ ∃ z,u=some z := by cases u <;> simp
  simp only [follow,Follow,Bool.and_eq_true,beq_iff_eq,Requests.valid_iff,present,
    root,originates,checkAt,tested,Conditions,and_assoc]




def reviewPlea (s : Requests.File) (xs : List Step) (q : Bill) (c : Moment)
    (note : Option DeliveryNote) : Option ((Nat × Evidence) × Bool) :=
  if follow s xs q c then
    (replyAgain s xs q).map (fun r => (r,note.any (delivered s xs q c)))
  else none

theorem review_iff (s xs q c note k e b) :
    reviewPlea s xs q c note=some ((k,e),b) ↔ Follow s xs q c ∧
    Facts s xs q k ∧ (∃ u,Conditions s q.time u ∧ e=power u s.objection.heldThen) ∧
    (b=true ↔ ∃ w,note=some w ∧ Directed s xs q c w) := by
  have found : note.any (delivered s xs q c)=b ↔
      (b=true ↔ ∃ w,note=some w ∧ Directed s xs q c w) := by
    cases note <;> cases b <;> simp [Option.any,←directed_iff]
  rw [reviewPlea,gate,follow_iff,Option.map_eq_some']
  simp only [Prod.mk.injEq,found]
  constructor
  · rintro ⟨f,r,ok,rfl,g⟩
    exact ⟨f,((decision_iff ..).mp ok).1,((decision_iff ..).mp ok).2,g⟩
  · rintro ⟨f,h,d,g⟩
    exact ⟨f,_,(decision_iff ..).mpr ⟨h,d⟩,rfl,g⟩

theorem use_iff (s xs q c note k) : reviewPlea s xs q c note=some ((k,.yes),true) ↔
    Follow s xs q c ∧ Facts s xs q k ∧ s.objection.heldThen=.yes ∧ Breach s q.time ∧
    ∃ w,note=some w ∧ Directed s xs q c w := by
  rw [review_iff]
  constructor
  · rintro ⟨f,h,d,g⟩
    obtain ⟨_,held,miss⟩ := (right_iff ..).mp ((decision_iff ..).mpr ⟨h,d⟩)
    exact ⟨f,h,held,miss,g.mp rfl⟩
  · rintro ⟨f,h,held,miss,g⟩
    exact ⟨f,h,((decision_iff ..).mp ((right_iff ..).mpr ⟨h,held,miss⟩)).2,
      ⟨fun _ => g,fun _ => rfl⟩⟩

theorem same_reply (s xs q c note) :
    (reviewPlea s xs q c note).map Prod.fst=
    if follow s xs q c then replyAgain s xs q else none := by
  cases h : follow s xs q c <;> cases u : replyAgain s xs q <;> simp [reviewPlea,h,u]



theorem unchanged_balance {s xs q c note k e b}
    (ok : reviewPlea s xs q c note=some ((k,e),b)) :
    ∃ z w,ledgerAt s (xs++[asking q]) q.time=some z ∧ ledgerAt s (xs++[asking q]) c=some w ∧
      z.basis=w.basis ∧ z.account=w.account ∧ w.account.left=k := by
  obtain ⟨⟨le,same,v,⟨t,ent⟩,u,test⟩,h,d,_⟩ := (review_iff ..).mp ok
  have ans := (decision_iff ..).mpr ⟨h,d⟩
  simp only [replyAgain,bind,Option.bind_eq_some,gate,Option.some.injEq,Prod.mk.injEq] at ans
  obtain ⟨z,g,_,l,_⟩ := ans
  obtain ⟨_,o,_,r⟩ := (ledger_iff ..).mp g
  have eq := fixed (s:=s) (c:=q.time) (d:=c) ((originates ..).mpr o) ((originates ..).mpr ent)
  subst t
  have start : visible (xs++[asking q]) c=visible xs c++[asking q] := by
    rw [visible_append]
    simp [visible,asking,le]
  refine ⟨z,⟨z.basis,z.account,u⟩,g,(ledger_iff ..).mpr ?_,rfl,rfl,l⟩
  rw [start]
  rw [relevant,←same] at r
  exact ⟨v,ent,test,r⟩



def noticeOf (w : Batch.Statement) : DeliveryNote :=
  ⟨w.uid,w.deal,w.time,⟨w.what.sender,w.what.recipient,w.what.responds,w.what.report⟩⟩

theorem batch_link {s xs q c k e lot w} (ok : replyAgain s xs q=some (k,e))
    (old : s.objection=Batch.Answer.earlierRight s.p lot)
    (raised : Batch.Answer.Raised s.p lot ⟨⟨q,s.complete⟩,none,some w,c,.yes⟩ w)
    (sep : w.uid≠s.objection.id) (free : Fresh s c (header (noticeOf w) q))
    (other : ∀ a∈visible xs c++[asking q],a.uid≠w.uid ∧ a.time≠w.time) :
    Directed s xs q c (noticeOf w) := by
  obtain ⟨⟨_,who,whom,which,ground,_⟩,after,byCut⟩ := raised
  have creditor := (balance ok).2.2.1
  refine ⟨?_,whom.trans creditor.symm,which,?_,after,byCut,sep,free,other⟩
  · rw [old]; exact who
  · rw [old]; exact ground

end Dogma.DemandAgain
