import Dogma.Chapter01
import Dogma.GainAllocation




set_option autoImplicit false
namespace Dogma.One.GainReturn
open Priority

structure Entry where
  sender : Person
  receiver : Person
  money : Nat
  amount : Nat
  atSenderExpense : Bool
  lawful : Option Nat
  deriving Repr, DecidableEq

def fact (x : Item Entry) (l : Nat) : Item Gain.Transfer :=
  ⟨x.uid,x.deal,x.time,⟨x.what.sender,x.what.receiver,x.what.money,x.what.amount,
    l,x.what.atSenderExpense⟩⟩

structure File where
  x : Item Entry
  accepted : List (Item Delivery)
  offer : Item Delivery
  search : Inquiry := gap
  exceptions : Exceptions := {}
  deriving Repr, DecidableEq

def events (f : File) := f.accepted ++ [f.offer]

def records (f : File) (b : Bond) :=
  Trace.ordered (events f) && (events f).all fun e =>
    e.uid != f.x.uid && f.x.time.earlier e.time && b.direct e

def Proper (f : File) (b : Bond) :=
  Trace.Admissible (events f) ∧ ∀ e ∈ events f,
    e.uid ≠ f.x.uid ∧ f.x.time.earlier e.time = true ∧ Qualifies b e

theorem records_iff (f b) : records f b = true ↔ Proper f b := by
  simp [records,Proper,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

inductive Reply where
  | missingBasis | noExcess | badPayment
  | otherRule (debt : Bond)
  | examined (debt : Bond) (account : Account) (canDeclineAsPart : Bool)
  deriving Repr, DecidableEq

def present (f : File) (b : Bond) :=
  let a := balance b f.offer.time f.accepted
  if !records f b then Reply.badPayment
  else if !accesses .gain .parts f.search then .otherRule b
  else .examined b a (partialRefusal a.openAmount f.offer.what.units f.exceptions)

def answer (f : File) :=
  match f.x.what.lawful with
  | none => Reply.missingBasis
  | some l => match Gain.recover (fact f.x l) with
    | none => .noExcess
    | some b => present f b

def Source (f : File) (b : Bond) :=
  ∃ l, f.x.what.lawful = some l ∧ Gain.Unjust (fact f.x l) b

def Consulted (f : File) (b : Bond) (a : Account) :=
  Source f b ∧ Proper f b ∧ Subsidiary .gain f.search ∧
    ∃ n, Received b f.offer.time f.accepted n ∧ Balances b.units n a

theorem examined_iff (f b a v) :
    answer f = .examined b a v ↔
    Consulted f b a ∧ partialRefusal a.openAmount f.offer.what.units f.exceptions = v := by
  simp only [Consulted,Source,←Gain.recover_iff,←records_iff,
    ←accesses_iff (i:=.parts),←balance_iff]
  cases h : f.x.what.lawful with
  | none => simp [answer,h]
  | some l =>
    cases u : Gain.recover (fact f.x l) with
    | none => simp [answer,h,u]
    | some c =>
      by_cases p : records f c = true
      · by_cases q : accesses .gain .parts f.search = true
        · simp only [answer,h,u,present,p,q,Bool.not_true,Bool.false_eq_true,if_false,
            Reply.examined.injEq,Option.some.injEq,exists_eq_left]
          by_cases e : c=b
          · subst b
            by_cases w : balance c f.offer.time f.accepted = a <;> simp [p,q,u,w]
          · simp [e,u]
        · simp [answer,h,u,present,p,q]
      · simp [answer,h,u,present,p]
        intro e; subst b; simp [p]

theorem refusal (f b a) :
    answer f = .examined b a true ↔
    Consulted f b a ∧ 0 < f.offer.what.units ∧
      f.offer.what.units < a.openAmount ∧ NoException f.exceptions := by
  rw [examined_iff]
  simp [partialRefusal,clear_iff,and_assoc]

theorem left (f b a v) (h : answer f = .examined b a v) :
    ∃ l n, f.x.what.lawful = some l ∧ Received b f.offer.time f.accepted n ∧
      l + a.credited + a.openAmount = f.x.what.amount ∧
      a.credited + a.extra = n ∧ b.creditor = f.x.what.sender ∧
      b.debtor = f.x.what.receiver := by
  obtain ⟨⟨⟨l,g,u⟩,_,_,n,r,e,s,_⟩,_⟩ := (examined_iff ..).mp h
  obtain ⟨_,d,c,k⟩ := Gain.Author.excess _ _ ((Gain.recover_iff ..).mpr u)
  exact ⟨l,n,g,r,by rw [Nat.add_assoc,e]; exact k,s,c,d⟩

theorem unknown (f) : answer f = .missingBasis ↔ f.x.what.lawful = none := by
  cases h : f.x.what.lawful with
  | none => simp [answer,h]
  | some l =>
    cases h' : Gain.recover (fact f.x l) <;> simp [answer,h,h',present]
    split
    · simp
    split <;> simp

end Dogma.One.GainReturn
