import Dogma.LoanClosingBook




set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Property
open Closing (Assignment Bound binds bound_iff pass authorize)
open Cession (Right Share)

structure Book where
  debts : List Bond
  asset : Option Right
  deriving Repr, DecidableEq

def keys (d : Book) := (d.debts.map Bond.key) ++ (d.asset.toList.map fun r => r.b.key)

def events (b : Bond) (f : File) (a : Option Assignment) :=
  [b.source,f.offer.key,f.trace.receipt.uid] ++ (a.toList.map fun x => x.right.b.source)

def paid (b : Bond) (f : File) : Option Assignment → Option (Option Share)
  | none => if read b f f.trace.receipt.time == some true then some none else none
  | some x =>
    if binds b f x && authorize x then
      match pass x with
      | .shifted p => some (some p)
      | _ => none
    else none

def Handover (b : Bond) (f : File) : Option Assignment → Option Share → Prop
  | none, none => Given b (episode f) f.trace.receipt.time
  | some x, some p =>
    Bound b f x ∧ authorize x=true ∧
    Cession.Votes.lawfulSubject x.right x.move x.bargain.quantity x.facts=true ∧
    Cession.Votes.Permitted x.right x.move x.bargain.quantity x.facts ∧
    Cession.Change x.right ⟨x.move,.agreement x.bargain,some x.move.date⟩ x.move.date true p
  | _, _ => False

theorem paid_iff (b f a p) (r : records f=true) (m : Mutual b f.offer f.trace.receipt.time) :
    paid b f a=some p ↔ Handover b f a p := by
  cases a with
  | none => cases p <;> simp [paid,Handover,exact,r,m]
  | some x =>
    cases p with
    | none =>
      simp only [paid]
      cases binds b f x <;> cases authorize x <;> cases pass x <;> simp [Handover]
    | some p =>
      have h : paid b f (some x)=some (some p) ↔
          binds b f x=true ∧ authorize x=true ∧ pass x=.shifted p := by
        simp only [paid]
        cases binds b f x <;> cases authorize x <;> cases pass x <;> simp
      simp [h,bound_iff,Closing.pass,Cession.Votes.title_iff,Handover]


theorem credit {b f x p} (h : Handover b f (some x) (some p)) :
    x.right.b.creditor=b.debtor ∧ x.right.b.key≠b.key ∧
    p.prior.b.units=0 ∧ p.acquired={x.right with b:={x.right.b with creditor:=b.creditor}} ∧
    p.source=f.trace.receipt.uid ∧ p.atDate=f.trace.receipt.time := by
  obtain ⟨⟨_,_,key,q,old,next,id,day,_⟩,_,_,_,chg⟩ := h
  obtain ⟨_,_,m,_,_,_,_,_,sp⟩ := chg
  change Cession.Split x.right x.move (min x.right.b.units x.bargain.quantity) p at sp
  rw [q,Nat.min_self] at sp
  obtain ⟨r,w,i,j⟩ := sp
  refine ⟨m.2.2.2.1.trans old,key,?_,?_,i.trans id,j.trans day⟩
  · simp [r]
  · rw [w,next]

def source (a : Option Assignment) (b : Bond) (xs : List Bond) : Book :=
  ⟨b::xs,a.map Assignment.right⟩

def verify (since : Moment) (b : Bond) (f : File) (a : Option Assignment)
    (d : Book) (xs : List Bond) : Option (Option Share) :=
  if d == source a b xs && Many.distinct (keys d) && Many.distinct (events b f a) &&
      since.through f.offer.atTime && f.offer.atTime.through f.trace.dispatched.time &&
      records f && assent b f.offer f.trace.receipt.time then paid b f a else none

def Established (since : Moment) (b : Bond) (f : File) (a : Option Assignment)
    (d : Book) (xs : List Bond) (p : Option Share) :=
  d = source a b xs ∧ Many.Distinct (keys d) ∧ Many.Distinct (events b f a) ∧
    since.through f.offer.atTime=true ∧ f.offer.atTime.through f.trace.dispatched.time=true ∧
    records f=true ∧ Mutual b f.offer f.trace.receipt.time ∧ Handover b f a p

theorem verify_iff (s b f a d xs p) :
    verify s b f a d xs=some p ↔ Established s b f a d xs p := by
  unfold verify Established
  split
  next e =>
    simp only [Bool.and_eq_true,Many.distinct_iff,beq_iff_eq,mutual_iff] at e
    obtain ⟨⟨⟨⟨⟨⟨eq,j⟩,k⟩,w⟩,v⟩,r⟩,m⟩ := e
    rw [paid_iff _ _ _ _ r m]
    exact ⟨fun l => ⟨eq,j,k,w,v,r,m,l⟩,fun h => h.2.2.2.2.2.2.2⟩
  next e =>
    simp only [Bool.and_eq_true,Many.distinct_iff,beq_iff_eq,mutual_iff,and_assoc] at e
    exact ⟨by simp,fun h => False.elim (e ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
      h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩)⟩

end Dogma.Substitute.Receipt.Property
