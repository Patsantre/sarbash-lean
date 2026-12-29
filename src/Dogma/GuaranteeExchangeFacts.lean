import Dogma.GuaranteeException
import Dogma.Reciprocal



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside
open Dogma.Exchange (Pair Linked afterFull)
structure Business where
  pair : Pair
  history : List (Item Dogma.Delivery)
  order : Order
  immediate : Evidence
  complete : Evidence

def thenDue (x : File) := Review.point x.request.main.sent
def market : Asset → Object
  | .money c => .money c
  | .shares k | .bonds k => .right k
  | .genericGoods k => .thing k

def terms (x : File) (b : Business) :=
  let p := b.pair
  b.complete==.yes && b.immediate==.yes &&
  issue .applicant (text x) p.second b.order && p.first.basis==.agreement &&
  p.second.basis==.agreement && p.second.object==market (text x).object &&
  p.second.conduct==.doAct && b.history.all (fun e => e.uid != x.request.main.demand && e.uid != x.paid.uid)

def amount (x : File) (b : Business) :=
  volume b.pair.second (thenDue x) b.history

def facts (x : File) (b : Business) :=
  if terms x b && afterFull b.pair b.history (thenDue x) && decide (amount x b≤b.pair.second.units)
    then some (b.pair.second.units-amount x b)
  else none

theorem earned (x b n) : facts x b=some n ↔
    terms x b=true ∧ Linked b.pair ∧ Trace.Admissible b.history ∧ 0<b.pair.first.units ∧
    (∃ a, Received b.pair.first (thenDue x) b.history a ∧ b.pair.first.units≤a) ∧
    ∃ c, Received b.pair.second (thenDue x) b.history c ∧ c+n=b.pair.second.units := by
  have w : (amount x b≤b.pair.second.units ∧ b.pair.second.units-amount x b=n) ↔
      ∃ c, Received b.pair.second (thenDue x) b.history c ∧ c+n=b.pair.second.units := by
    simp only [←received_iff]
    simp [amount];omega
  simp [facts,←w,Exchange.after_iff,and_assoc]

theorem rightPeople {x b n} (h : facts x b=some n) :
    b.pair.first.debtor=(text x).parties.named ∧
    b.pair.first.creditor=(text x).parties.principal ∧
    b.pair.second.key=(text x).secured ∧ b.pair.second.deal=b.order.contract := by
  obtain ⟨z,g,_⟩ := (earned ..).mp h
  have q : issue .applicant (text x) b.pair.second b.order=true := by
    simp only [terms,Bool.and_eq_true] at z
    exact z.1.1.1.1.1.2
  obtain ⟨_,_,_,_,_,k,d,m,p,_⟩ := (links ..).mp q
  exact ⟨g.2.2.2.1.trans p,g.2.2.2.2.1.trans m,k,d⟩

def scenario (x : File) (b : Business) (u : Approach) :=
  (facts x b,report x u)

theorem independent (x b c u) : (scenario x b u).2=(scenario x c u).2 := rfl

theorem approves {x a n} (m : actual x=true) (e : settled x=true) (d : missing x=true)
    (i : a ∈ x.grants) (c : Covers (text x) x.paid .performance x.cut .approval n a)
    (z : 0<n) (r : n≤x.paid.what.units) (v : Approach) :
    ∃ q k, report x v=some (false,q,k) ∧ n≤k := by
  refine ⟨approved v x,part (text x) x.paid .performance x.cut .common x.grants,
    (defect ..).mpr ⟨m,e,d,rfl,rfl⟩,?_⟩
  exact (part_iff _ _ _ _ _ _ _ z).mpr ⟨r,Or.inr ⟨Or.inl rfl,a,i,c⟩⟩
end Dogma.Guarantee.Recourse.Inside
