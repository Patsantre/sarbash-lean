import Dogma.BilateralResponse
import Dogma.NegativeTrials
import Dogma.SingleConformDelivery





set_option autoImplicit false
namespace Dogma.SingleConform.TwoSides
open Quality

structure Receipt where
  delivery : Key
  sender : Person
  recipient : Person
  deriving Repr, DecidableEq
structure Run where
  event : Event
  paper : Option (Item Receipt)
  complete : Bool
  calls : Bool
  purpose : Evidence
  deriving Repr, DecidableEq

def who (b : Bond) (x : Run) :=
  if b.direct x.event.act then Evidence.yes else .no

def terms (o : Order) (start : Moment) (x : Run) :=
  if who o.claim x == .yes then check .jointly o start x.event else Evidence.unknown





def confirm (b : Bond) (finish : Moment) (x : Run) : Evidence :=
  if who b x != .yes || !x.event.received then .unknown
  else match x.paper with
    | none => if x.complete then .no else .unknown
    | some p =>
      if p.deal == b.deal && p.uid != b.source && p.uid != x.event.act.uid &&
         p.what == ⟨x.event.act.uid,b.creditor,b.debtor⟩ &&
         x.event.act.time.earlier p.time && p.time.through finish then .yes
      else if x.complete then .no else .unknown

def delivery (o : Order) (start finish : Moment) : List (Test Run) :=
  [⟨.debtor,.performanceRule,1,who o.claim⟩,⟨.debtor,.condition,2,terms o start⟩,
   ⟨.creditor,.condition,3,confirm o.claim finish⟩]

theorem confirms (b f x) :
    confirm b f x = .yes ↔ Qualifies b x.event.act ∧ x.event.received = true ∧
    ∃ p, x.paper = some p ∧ p.deal = b.deal ∧ p.uid ≠ b.source ∧
      p.uid ≠ x.event.act.uid ∧ p.what = ⟨x.event.act.uid,b.creditor,b.debtor⟩ ∧
      x.event.act.time.earlier p.time = true ∧ p.time.through f = true := by
  cases h : x.paper <;> cases u : x.complete <;>
    simp [confirm,who,← direct_iff,h,u,bne_iff_ne,and_assoc] <;>
    split <;> simp_all <;> (intro a b; simp_all)

theorem delivery_iff (o a f x) :
    Together (delivery o a f) x ↔
      check .jointly o a x.event = .yes ∧ confirm o.claim f x = .yes := by
  have k (h : check .jointly o a x.event = .yes) : who o.claim x = .yes := by
    simp only [who,(direct_iff ..).mpr ((check_yes ..).mp h).1,if_true]
  simp only [both,delivery,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨p,q,r⟩
    exact ⟨by simpa [terms,p] using q,r⟩
  · rintro ⟨p,q⟩
    exact ⟨k p,by simp [terms,k p,p],q⟩



def doubleAim (x : Run) : Evidence :=
  if x.event.received && x.calls then x.purpose else .no

theorem guarantee (x : Run) (p : Bool)
    (h : x.purpose = if p then .yes else .no) :
    Faith.assurance ⟨true,x.event.received,x.calls,p⟩ =
      some (false, doubleAim x == .yes) := by
  simp only [Faith.assurance,doubleAim,h]
  cases x.event.received <;> cases x.calls <;> cases p <;> rfl

namespace Ban
open Injury.Restraint

def canRead (t : Terms) (u s : Moment) :=
  t.start.earlier t.stop && t.user != t.owner && t.start.through u &&
    u.through s && t.compatible == .yes

def observed (v : Rule) (t : Terms) (u s : Moment) (complete : Bool) (xs : List Lot) :=
  if !canRead t u s then Evidence.unknown
  else if xs.any (fun x => verdict v t x u s == .yes) then .no
  else if xs.any (fun x => verdict v t x u s == .conflict) then .conflict
  else if complete && xs.all (fun x => verdict v t x u s == .no) then .yes
  else .unknown

theorem sale_iff (v t u s c xs) :
    observed v t u s c xs = .no ↔ canRead t u s = true ∧
    ∃ x ∈ xs, clock t x u s = true ∧ candidate v t x = true ∧ actual t x = true ∧
      overlaps t x u = true ∧ x.known.through s = true ∧ x.established = .yes := by
  simp [observed,List.any_eq_true,sold]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem kept_iff (v t u s c xs) :
    observed v t u s c xs = .yes ↔ canRead t u s = true ∧ c = true ∧
      ∀ x ∈ xs, verdict v t x u s = .no := by
  simp only [observed,List.any_eq_true,List.all_eq_true,beq_iff_eq,Bool.and_eq_true]
  constructor
  · intro e
    split at e
    · contradiction
    next g =>
      split at e
      · contradiction
      split at e
      · contradiction
      split at e
      next h => exact ⟨by simpa using g,h⟩
      contradiction
  · rintro ⟨h,rfl,k⟩
    have q (x) (e : x ∈ xs) : verdict v t x u s ≠ .yes ∧ verdict v t x u s ≠ .conflict := by
      rw [k x e]
      decide
    have a : ¬∃ x ∈ xs, verdict v t x u s = .yes := fun ⟨x,e,b⟩ => (q x e).1 b
    have b : ¬∃ x ∈ xs, verdict v t x u s = .conflict := fun ⟨x,e,b⟩ => (q x e).2 b
    rw [if_neg (by simp [h]),if_neg a,if_neg b,if_pos ⟨rfl,k⟩]

def stop (v : Rule) (t : Terms) (u s : Moment) : Test (List Lot) :=
  ⟨.debtor,.condition,(duty t).key,observed v t u s true⟩

theorem required (fallback v t u s) (h : canRead t u s = true) :
    Instruction.Required fallback [item (stop v t u s)]
      (fun xs => ∀ x ∈ xs, verdict v t x u s = .no) := by
  constructor
  · refine ⟨[],⟨_,List.mem_cons_self ..⟩,?_⟩
    intro q m
    simp at m
    subst q
    apply (one ..).mpr
    exact (kept_iff ..).mpr ⟨h,rfl,by simp⟩
  · intro xs k
    exact ((kept_iff ..).mp ((one ..).mp (k.2 _ (List.mem_cons_self ..)))).2.2

end Ban
end Dogma.SingleConform.TwoSides
