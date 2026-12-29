import Dogma.CessionDefenceTrials
import Obligations.FutureClaim
set_option autoImplicit false
namespace Dogma.Cession.Prospect



structure Sale where
  right : Right
  born : Moment
  series : Key
  deriving Repr, DecidableEq




structure Description where
  seller : Person
  deal : Option Deal := none
  series : Option Key := none
  object : Option Object := none
  clients : Option (List Person) := none
  quantity : Option Nat := none
  due : Option Moment := none
  key : Option Key := none
  bands : List (Nat × Nat) := []
  ground : Option Ground := none
  conduct : Option Mode := none
  deriving Repr, DecidableEq

def test {α : Type} [DecidableEq α] (c : Option α) (x : α) :=
  match c with | none => true | some y => decide (x=y)

theorem test_iff {α : Type} [DecidableEq α] (c : Option α) (x : α) :
    test c x=true ↔ (c=none ∨ c=some x) := by
  cases c <;> simp [test];exact eq_comm

def covers (a : Description) (x : Sale) :=
  let b := x.right.b
  test a.conduct b.conduct && test a.ground b.basis && b.creditor != b.debtor &&
    decide (0 < b.units) && a.seller == b.creditor && test a.deal b.deal && test a.series x.series &&
    test a.object b.object && test a.quantity b.units && test a.due x.right.terms.due &&
    test a.key b.key && a.bands.all (fun p => decide (p.1≤b.units ∧ b.units≤p.2)) && (match a.clients with
      | none => true
      | some ps => decide (b.debtor ∈ ps))

def Within (a : Description) (x : Sale) :=
  let b := x.right.b
  (a.conduct=none ∨ a.conduct=some b.conduct) ∧ (a.ground=none ∨ a.ground=some b.basis) ∧
    b.creditor≠b.debtor ∧ 0<b.units ∧
    a.seller=b.creditor ∧ (a.deal=none ∨ a.deal=some b.deal) ∧
    (a.series=none ∨ a.series=some x.series) ∧ (a.object=none ∨ a.object=some b.object) ∧
    (a.quantity=none ∨ a.quantity=some b.units) ∧ (a.due=none ∨ a.due=some x.right.terms.due) ∧
    (a.key=none ∨ a.key=some b.key) ∧
    (∀ p ∈ a.bands, p.1≤b.units ∧ b.units≤p.2) ∧ ∀ ps, a.clients=some ps → b.debtor ∈ ps

theorem covers_iff (a : Description) (x : Sale) :
    covers a x=true ↔ Within a x := by
  cases h : a.clients <;> simp [covers,Within,h,test_iff,List.all_eq_true,and_assoc]

def unique (a : Description) (xs : List Sale) (x : Sale) :=
  decide (x ∈ xs) && covers a x &&
  xs.all (fun y => !covers a y || decide (x=y))

theorem unique_iff (a : Description) (xs : List Sale) (x : Sale) :
    unique a xs x=true ↔
      x ∈ xs ∧ Within a x ∧ ∀ y ∈ xs, Within a y → x=y := by
  simp only [unique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,←covers_iff,and_assoc]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply forall_congr';intro y
  apply forall_congr';intro _
  cases covers a y <;> simp

def selected (a : Description) (xs : List Sale) := xs.filter (covers a)

theorem series_iff (a : Description) (xs : List Sale) (x : Sale) :
    x ∈ selected a xs ↔ x ∈ xs ∧ Within a x := by simp [selected,List.mem_filter,covers_iff]

def maxTime (x y : Moment) := if x.earlier y then y else x

theorem bounds (x y t : Moment) :
    (maxTime x y).through t=true ↔ x.through t=true ∧ y.through t=true := by
  unfold maxTime
  split <;> simp only [Moment.through_iff] <;>
    rename_i e <;> simp [Moment.before_iff] at e <;> omega

inductive Statute where
 | ordinary | overrideAt (t : Moment) | unspecified
 deriving DecidableEq, Repr

structure Agreement where
  id : Key
  buyer : Person
  seller : Person
  agreed : Moment
  waitUntil : Option Moment := none
  special : Statute := .ordinary
  deriving DecidableEq, Repr

def gate (a : Agreement) :=
  match a.special with
  | .ordinary => some (a.waitUntil.getD a.agreed)
  | .overrideAt stamp => some stamp
  | .unspecified => none

def whenAt (a : Agreement) (x : Sale) (acquired : Moment) :=
  (gate a).map (fun k => maxTime (maxTime x.born acquired) (maxTime a.agreed k))

def Available (a : Agreement) (x : Sale) (acquired stamp : Moment) :=
  x.born.through stamp=true ∧ acquired.through stamp=true ∧ a.agreed.through stamp=true ∧
  ∃ k, gate a=some k ∧ k.through stamp=true

theorem available_iff (a : Agreement) (x : Sale) (acquired t : Moment) :
    (whenAt a x acquired).any (·.through t)=true ↔ Available a x acquired t := by
  cases h : gate a <;> simp [Available,whenAt,h,Option.any,bounds,and_assoc]

theorem never_early (a : Agreement) (x : Sale) (acquired t : Moment)
    (ok : whenAt a x acquired = some t) : x.born.through t=true ∧ acquired.through t=true := by
  have h : (whenAt a x acquired).any (·.through t)=true := by simp [ok,Option.any,Moment.through]
  have g := (available_iff ..).mp h
  exact ⟨g.1,g.2.1⟩

theorem immediately (a : Agreement) (x : Sale) (h : a.agreed.through x.born=true)
    (s : a.special=.ordinary) (q : a.waitUntil=none) :
    whenAt a x x.born=some x.born := by
  simp only [whenAt,gate,s,q,Option.getD,Option.map,maxTime]
  simp [Moment.earlier]
  rw [Moment.through_iff] at h
  intro bad;exfalso;omega
end Dogma.Cession.Prospect
