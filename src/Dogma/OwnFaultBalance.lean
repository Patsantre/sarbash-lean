import Dogma.OwnFaultGround
import Dogma.EventKeys




set_option autoImplicit false
namespace Dogma.Defects.OwnFault
open Redress

abbrev Receipts := List (Item Delivery)


def filterFor (z : Expense) (p : Person) : Bond :=
  {newDuty ⟨z.bond,z.delivery.time,.defective⟩ z.loss with debtor := p}

def fromD (z : Expense) := filterFor z z.bond.debtor
def fromT (z : Expense) := filterFor z z.delivery.what.giver

theorem disjointPayers (x z e) (h : Available x) (k : Related x z) :
    ¬ (Qualifies (fromD z) e ∧ Qualifies (fromT z) e) := by
  rintro ⟨d,t⟩
  have diff : z.delivery.what.giver ≠ z.bond.debtor := by
    rw [k.1,k.2.2.1]
    exact h.2.2.2.2.2.2.2.2.1.1
  exact diff (t.2.2.1.1.trans d.2.2.1.1.symm)

def valid (x : Input) (z : Expense) (xs : Receipts) :=
  Trace.ordered xs && EventKeys.disjoint (Actor.opened x.c.frame) xs &&
    xs.all (fun e => e.uid != x.chain.pack.uid && e.uid != z.delivery.uid &&
      (e.what.forKey != z.loss.id ||
        (z.loss.atTime.earlier e.time && ((fromD z).direct e || (fromT z).direct e))))

def Ledger (x : Input) (z : Expense) (xs : Receipts) :=
  Trace.Admissible xs ∧
  (∀ a ∈ Actor.opened x.c.frame, ∀ e ∈ xs, a.uid ≠ e.uid) ∧
  ∀ e ∈ xs, e.uid ≠ x.chain.pack.uid ∧ e.uid ≠ z.delivery.uid ∧
    (e.what.forKey = z.loss.id → z.loss.atTime.earlier e.time = true ∧
      (Qualifies (fromD z) e ∨ Qualifies (fromT z) e))

theorem valid_iff (x z xs) : valid x z xs = true ↔ Ledger x z xs := by
  simp only [valid,Ledger,Trace.ordered_iff,EventKeys.disjoint_iff,Bool.and_eq_true,
    List.all_eq_true,Bool.or_eq_true,bne_iff_ne,direct_iff,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro e
  by_cases k : e.what.forKey = z.loss.id <;> simp [k]

def paid (z : Expense) (t : Moment) (xs : Receipts) :=
  volume (fromD z) t xs + volume (fromT z) t xs




def evaluate (v : Reading) (x : Input) (f : Files) (z : Expense) (xs : Receipts) :
    Option (Source × Bond × Account) := do
  let g ← isolate x
  let b ← gross v x f z g
  if valid x z xs then some (g,b,settle b.units (paid z x.c.asOf xs)) else none

def Recoverable (x : Input) (f : Files) (z : Expense) (xs : Receipts)
    (g : Source) (b : Bond) (a : Account) :=
  Due x f z g b ∧ Ledger x z xs ∧
    ∃ d t, Received (fromD z) x.c.asOf xs d ∧ Received (fromT z) x.c.asOf xs t ∧
      Balances z.loss.units (d+t) a

theorem evaluate_iff (v x f z xs g b a) :
    evaluate v x f z xs = some (g,b,a) ↔ Recoverable x f z xs g b a := by
  simp only [evaluate,bind,Option.bind_eq_some,if_result,valid_iff,Option.some.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i,_,u,r,l,rfl,rfl,m⟩
    have n := (obligation _ _ _ _ _ _ r).2.2.2.2.2.2.2.1
    rw [n,settle_iff] at m
    exact ⟨(gross_iff ..).mp r,l,_,_,(received_iff ..).mp rfl,(received_iff ..).mp rfl,m⟩
  · rintro ⟨d,l,p,q,t,k,h⟩
    have r := (gross_iff v x f z g b).mpr d
    have n := (obligation _ _ _ _ _ _ r).2.2.2.2.2.2.2.1
    refine ⟨g,(isolate_iff x g d.1).mpr d.2.1,b,r,l,rfl,rfl,?_⟩
    rw [n,settle_iff,paid,(received_iff ..).mpr t,(received_iff ..).mpr k]
    exact h

theorem account (v x f z xs g b a) (h : evaluate v x f z xs = some (g,b,a)) :
    gross v x f z g = some b ∧
    a.credited + a.openAmount = z.loss.units ∧
    a.credited + a.extra = paid z x.c.asOf xs ∧
    a.openAmount = z.loss.units - paid z x.c.asOf xs ∧
    (a.openAmount = 0 ↔ z.loss.units ≤ paid z x.c.asOf xs) := by
  obtain ⟨d,_,p,q,t,k,r⟩ := (evaluate_iff ..).mp h
  rw [paid,(received_iff ..).mpr t,(received_iff ..).mpr k]
  refine ⟨(gross_iff ..).mpr d,r.1,r.2.1,?_,?_⟩
  · rw [← (settle_iff ..).mpr r]; rfl
  · rw [← (settle_iff ..).mpr r,exhausted_iff]



theorem unique (v w x f f' z xs g g' b b' a a')
    (h : evaluate v x f z xs = some (g,b,a))
    (k : evaluate w x f' z xs = some (g',b',a')) :
    g = g' ∧ b = b' ∧ a = a' := by
  obtain ⟨r,_,_,_,_⟩ := account _ _ _ _ _ _ _ _ h
  obtain ⟨u,_,_,_,_⟩ := account _ _ _ _ _ _ _ _ k
  have s := oneGround _ _ _ _ _ _ _ _ _ _ r u
  obtain ⟨_,_,_,_,hp,hq,m⟩ := (evaluate_iff ..).mp h
  obtain ⟨_,_,_,_,jp,jq,n⟩ := (evaluate_iff ..).mp k
  rw [← received_iff] at hp hq jp jq
  rw [← hp,← hq] at m
  rw [← jp,← jq] at n
  exact ⟨s.1,s.2,((settle_iff ..).mpr m).symm.trans ((settle_iff ..).mpr n)⟩

theorem more (b : Bond) (t : Moment) (xs ys : Receipts) :
    volume b t xs ≤ volume b t (xs ++ ys) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.cons_append,volume,volume]
    exact Nat.add_le_add_left ih _



theorem noRepeat (v w x y f f' z xs ys g g' b b' a a')
    (h : evaluate v x f z xs = some (g,b,a))
    (k : evaluate w y f' z (xs ++ ys) = some (g',b',a'))
    (time : x.c.asOf.through y.c.asOf = true) :
    a.credited + a'.openAmount ≤ z.loss.units ∧ a'.openAmount ≤ a.openAmount ∧
    (z.loss.units ≤ paid z x.c.asOf xs → a'.openAmount = 0) := by
  obtain ⟨_,j,_,r,_⟩ := account _ _ _ _ _ _ _ _ h
  have u := (account _ _ _ _ _ _ _ _ k).2.2.2.1
  have mono (p : Bond) : volume p x.c.asOf xs ≤ volume p y.c.asOf (xs ++ ys) :=
    Nat.le_trans (cut_monotone p xs _ _ time) (more p _ xs ys)
  have i : paid z x.c.asOf xs ≤ paid z y.c.asOf (xs ++ ys) :=
    Nat.add_le_add (mono (fromD z)) (mono (fromT z))
  omega



def outstanding (v : Reading) (x : Input) (f : Files) (z : Expense) (xs : Receipts) :
    Option (Source × Bond) := do
  let (g,b,a) ← evaluate v x f z xs
  if 0 < a.openAmount then some (g,{b with units := a.openAmount}) else none

theorem outstanding_iff (v x f z xs g r) :
    outstanding v x f z xs = some (g,r) ↔
    ∃ b a, Recoverable x f z xs g b a ∧ 0 < a.openAmount ∧
      r = {b with units := a.openAmount} := by
  simp only [outstanding,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨p,b,a⟩,h,k⟩
    simp only [if_result,Option.some.injEq,Prod.mk.injEq] at k
    obtain ⟨pos,rfl,rfl⟩ := k
    exact ⟨b,a,(evaluate_iff ..).mp h,pos,rfl⟩
  · rintro ⟨b,a,h,pos,rfl⟩
    exact ⟨(g,b,a),(evaluate_iff ..).mpr h,by simp [pos]⟩

theorem exhausted (v) (x : Input) (f) (z : Expense) (xs) (p : z.loss.units ≤ paid z x.c.asOf xs) :
    outstanding v x f z xs = none := by
  cases e : outstanding v x f z xs with
  | none => rfl
  | some pair =>
    obtain ⟨g,r⟩ := pair
    obtain ⟨b,a,h,pos,_⟩ := (outstanding_iff ..).mp e
    have zero := ((account _ _ _ _ _ _ _ _ ((evaluate_iff v x f z xs g b a).mpr h)).2.2.2.2).mpr p
    omega

end Dogma.Defects.OwnFault
