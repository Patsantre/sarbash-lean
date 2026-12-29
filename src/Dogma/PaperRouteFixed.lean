import Dogma.PaperRouteLoss
import Dogma.EventKeys





set_option autoImplicit false
namespace Dogma.Personal.PaperRoute.Fixed
open LaterPapers (Episode Silence)
open Injury.Selection (Coverage)

structure Leaf where
  episode : Episode
  loss : Key
  fee : Key
  deriving DecidableEq, Repr

structure Account where
  file : File
  leaf : Leaf
  first : List (Item Delivery)
  next : List (Item Delivery)
  complete : Evidence

def Account.entries (a : Account) := a.first ++ a.next

def Account.docket (a : Account) (cap : Nat) : Request :=
  ⟨a.leaf.episode,a.leaf.loss,a.leaf.fee,a.entries,a.complete,cap⟩

def matched (a : Account) (q : Leaf) :=
  decide (q=a.leaf) && a.leaf.episode.covered==0 &&
    EventKeys.distinct [a.file.funds.cover.original.key,a.file.funds.cover.i.id,q.loss,q.fee] &&
    a.entries.all fun m => m.what.forKey==q.loss || m.what.forKey==q.fee

def Address (a : Account) (q : Leaf) :=
  q=a.leaf ∧ a.leaf.episode.covered=0 ∧
  EventKeys.Unique [a.file.funds.cover.original.key,a.file.funds.cover.i.id,q.loss,q.fee] ∧
  ∀ m ∈ a.entries, m.what.forKey=q.loss ∨ m.what.forKey=q.fee

theorem address_iff (a q) : matched a q=true ↔ Address a q := by
  simp [matched,Address,EventKeys.distinct_iff,List.all_eq_true,and_assoc]

def query (a : Account) (q : Leaf) (cap : Nat) (s : Silence) (m : Mode) (u n : Nat) :=
  if matched a q then possible a.file (a.docket cap) s m u n else none

theorem query_iff (a q cap s m u n) :
    query a q cap s m u n=some true ↔
      Address a q ∧ ∃ z b, Assessed a.file (a.docket cap) s z b ∧
        Within (a.docket cap) m b u n := by
  by_cases h : Address a q <;> simp [query,address_iff,h,possible_iff]

theorem sameBasis (a q r c d s t m k u v n j)
    (h : query a q c s m u n=some true) (g : query a r d t k v j=some true) :
    q=r := ((query_iff ..).mp h).1.1.trans ((query_iff ..).mp g).1.1.symm

theorem joined (a : Account) (q cap s m u n) :
    query {a with first:=[],next:=a.entries} q cap s m u n=query a q cap s m u n := rfl

theorem move (a : Account) (q cap s m u n) (p : Item Delivery) :
    query {a with first:=a.first ++ [p]} q cap s m u n =
      query {a with next:=p :: a.next} q cap s m u n := by
  simp only [query,matched,Account.docket,Account.entries,List.append_assoc,
    List.cons_append,List.nil_append]

theorem together (k : Key) (xs ys : List (Item Delivery)) :
    receipts k (xs ++ ys)=receipts k xs+receipts k ys := by
  induction xs with
  | nil => simp [receipts]
  | cons x xs ih =>
    change receipts k (x :: (xs ++ ys))=receipts k (x::xs)+receipts k ys
    rw [receipts,ih,←Nat.add_assoc]
    rfl

def total : List (Item Delivery) → Nat
  | [] => 0
  | p::ps => p.what.units + total ps

theorem splitPaid (l f : Key) (ne : l ≠ f) (ms : List (Item Delivery))
    (route : ∀ p ∈ ms, p.what.forKey=l ∨ p.what.forKey=f) :
    receipts l ms+receipts f ms=total ms := by
  induction ms with
  | nil => rfl
  | cons p ps ih =>
    have rec := ih (fun w e => route w (List.mem_cons_of_mem _ e))
    have val : total (p::ps)=p.what.units+total ps := rfl
    rcases route p (List.mem_cons_self ..) with h|h <;>
      simp [receipts,h,ne,Ne.symm ne,val] <;> omega

end Dogma.Personal.PaperRoute.Fixed
