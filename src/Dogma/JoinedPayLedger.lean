import Dogma.JoinedPayStep
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset

structure Tape where
  entries : List Receipt
  balance : Balance
  deriving Repr, DecidableEq

def applyAll (f : Events) (b : Balance) : List (Item Delivery) → Tape
  | [] => ⟨[],b⟩
  | x::xs =>
    let e := post f b x
    let t := applyAll f e.after xs
    ⟨e::t.entries,t.balance⟩

inductive Accounts (f : Events) : Balance → List (Item Delivery) → Tape → Prop where
  | nil {b} : Accounts f b [] ⟨[],b⟩
  | cons {b x xs e rs c} : Proper f b x e → Accounts f e.after xs ⟨rs,c⟩ →
      Accounts f b (x::xs) ⟨e::rs,c⟩

theorem tape_iff (f : Events) (h : f.Admissible) (b : Balance) (g : b.Safe) (xs r) :
    applyAll f b xs=r ↔ Accounts f b xs r := by
  constructor
  · rintro rfl
    induction xs generalizing b with
    | nil => exact .nil
    | cons x xs ih =>
      have safe := (funds f b x).2.2.2.2
      exact .cons ((post_iff f h b g _ _).mp rfl) (ih _ safe)
  · intro a
    induction a with
    | nil => rfl
    | @cons b x xs e rs c v _ ih =>
      have eq := (post_iff f h _ g _ _).mpr v
      subst e
      have m := ih (funds f b x).2.2.2.2
      rw [applyAll]
      simp only [m]

def taken : List Receipt → Nat
  | [] => 0
  | e::es => e.used+taken es

def idle : List Receipt → Nat
  | [] => 0
  | e::es => e.unapplied+idle es

def sent : List (Item Delivery) → Nat
  | [] => 0
  | x::xs => x.what.units+sent xs

theorem total (f : Events) (b : Balance) (g : b.Safe) (xs) :
    let t := applyAll f b xs
    t.entries.map Receipt.actual=xs ∧
    taken t.entries + idle t.entries=sent xs ∧
    taken t.entries + t.balance.openDebt=b.openDebt ∧
    t.balance.secured=min b.secured t.balance.openDebt ∧ t.balance.Safe := by
  induction xs generalizing b with
  | nil =>
    exact ⟨rfl,rfl,Nat.zero_add _,(Nat.min_eq_left g).symm,g⟩
  | cons x xs ih =>
    obtain ⟨_,_,money,left,safe⟩ := funds f b x
    obtain ⟨p,u,v,w,m⟩ := ih _ safe
    dsimp only [applyAll,taken,idle,sent,List.map]
    refine ⟨congrArg (List.cons x) p,by omega,by omega,?_,m⟩
    rw [w]
    have eq : (post f b x).after.secured=min b.secured (post f b x).after.openDebt := rfl
    rw [eq,Nat.min_assoc]
    rw [Nat.min_eq_right (show (applyAll f (post f b x).after xs).balance.openDebt ≤
      (post f b x).after.openDebt by omega)]

theorem individual (f : Events) (h : f.Admissible) (b : Balance) (g : b.Safe) (xs)
    (e : Receipt) (p : e ∈ (applyAll f b xs).entries) :
    (e.addressed=true ↔ Directed f e.actual) ∧ e.used+e.unapplied=e.actual.what.units ∧
    (0<e.used → Directed f e.actual) ∧ e.after.Safe ∧
    ∃ c : Balance, c.Safe ∧ Proper f c e.actual e := by
  induction xs generalizing b with
  | nil => simp [applyAll] at p
  | cons x xs ih =>
    have k := (funds f b x).2.2.2.2
    change e ∈ post f b x :: _ at p
    rcases List.mem_cons.mp p with rfl|m
    · have t := (post_iff f h b g x _).mp rfl
      refine ⟨t.2.1,t.2.2.2.1,?_,k,b,g,t⟩
      intro pos
      rcases t.2.2.1 with ⟨y,_⟩|⟨_,y⟩
      · exact y
      · omega
    · exact ih _ k m

theorem visit (b : File) (h : Regular b) :
    sent (early b) + sent (late b)=sent (b.original.cash::b.more) := by
  have sum (es : List (Item Delivery)) :
      sent (es.filter (fun x => x.time.earlier b.original.testAt)) +
      sent (es.filter (fun x => !x.time.earlier b.original.testAt))=sent es := by
    induction es with
    | nil => rfl
    | cons x xs ih =>
      cases k : x.time.earlier b.original.testAt <;>
        simp [List.filter,k,sent] <;> omega
  simpa [List.filter,moment _ h.1,early,late] using sum (b.original.cash::b.more)

end Dogma.Joined.Payments
