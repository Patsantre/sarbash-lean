import Dogma.PromiseSaleBill
import Dogma.DamagesChoice
import Dogma.LossValue





set_option autoImplicit false

namespace Dogma.Personal.Volume.PledgeTerms

open Bill (Award Conclusion Findings)
open Obligations.Penalty (DamagesRule)
open Obligations.Surety (Debt Component)
open Injury.Selection (Basis)

inductive Combination where
  | offset
  | above (authority : Basis)
  deriving Repr, DecidableEq

def Combination.rule : Combination → DamagesRule
  | .offset => .offset
  | .above _ => .cumulative

def harm (f : Findings) := if f.caused then f.harm else 0


def included (i : Instrument) (a : Award) : Award :=
  ⟨if i.covers .principal then a.price else 0,
   if i.covers .interest then a.interest else 0,
   if i.covers .penalty then a.fine else 0,
   if i.covers .damages then a.rest else 0,
   if i.covers .courtCosts then a.costs else 0⟩

def payable (i : Instrument) (spent : Nat) (a : Award) :=
  let n := Bill.gross (included i a)
  min n ((i.totalPaymentLimit.map (·-spent)).getD n)

theorem usual (i : Instrument) (s : Nat) (x : Claim) :
    payable i s (Bill.granted x) = Bill.charge i s x := rfl

theorem bounds (i s a) :
    payable i s a ≤ Bill.gross a ∧
    (∀ n, i.totalPaymentLimit=some n → payable i s a ≤ n-s) ∧
    (i.covers=all → i.totalPaymentLimit=none → payable i s a=Bill.gross a) := by
  refine ⟨Nat.le_trans (Nat.min_le_left ..) ?_,?_,?_⟩
  · simp only [included,Bill.gross]
    repeat' first | apply Nat.add_le_add | (split <;> omega)
  · intro n h
    simp only [payable,h,Option.map,Option.getD]
    exact Nat.min_le_right ..
  · intro h k
    simp [payable,included,h,k,all,Bill.gross]



def applyRule (k : Combination) (i : Instrument) (s : Nat) (f : Findings) (r : Conclusion) :=
  let z := k.rule.split r.award.fine (harm f)
  let a := {r.award with fine:=z.penalty, rest:=z.damages}
  Conclusion.mk r.law r.pact a (payable i s a)

def options (k : Combination) (i : Instrument) (s n : Nat) (f : Findings) :=
  (Bill.possible i s n f).map (applyRule k i s f)

theorem bridge (k i s n f r) :
    r ∈ options k i s n f ↔
      ∃ old ∈ Bill.possible i s n f, applyRule k i s f old=r :=
  List.mem_map

def damages (k : Combination) (h fee : Nat) :=
  match k with
  | .offset => h-fee
  | .above _ => h


def Lines (k : Combination) (n : Nat) (f : Findings) (l p : Bool) (a : Award) : Prop :=
  a.price=n ∧ a.interest=(if f.creditDue then f.credit else 0) ∧
  a.fine=(if l || p then f.penalty else 0) ∧
  a.rest=damages k (if f.caused then f.harm else 0) a.fine ∧ a.costs=f.costs

theorem entries (k i s n f l p a q) :
    Conclusion.mk l p a q ∈ options k i s n f ↔
    f.law.allows l=true ∧ f.pact.allows p=true ∧
    Lines k n f l p a ∧ q=payable i s a := by
  rw [bridge]
  constructor
  · rintro ⟨⟨x,y,b,w⟩,h,e⟩
    obtain ⟨u,v,rfl,rfl⟩ := (Bill.bill ..).mp h
    cases e
    exact ⟨u,v,by cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  rintro ⟨u,v,lines,rfl⟩
  refine ⟨⟨l,p,_,_⟩,(Bill.bill ..).mpr ⟨u,v,rfl,rfl⟩,?_⟩
  cases a
  simp only [Lines] at lines
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := lines
  cases k <;> rfl

theorem full (k i s n f l p a q) (cover : i.covers=all) (uncapped : i.totalPaymentLimit=none) :
    Conclusion.mk l p a q ∈ options k i s n f ↔
      f.law.allows l=true ∧ f.pact.allows p=true ∧
      Lines k n f l p a ∧ q=a.price+a.interest+a.fine+a.rest+a.costs := by
  rw [entries,(bounds i s a).2.2 cover uncapped]
  rfl

theorem offset (i s n f r) :
    r ∈ options .offset i s n f ↔ r ∈ Bill.possible i s n f := by
  obtain ⟨l,p,a,q⟩ := r
  rw [entries,Bill.bill,← usual]
  change (_ ∧ _ ∧ (a.price=n ∧ _ ∧ _ ∧ _ ∧ _) ∧ _) ↔ _
  constructor
  · rintro ⟨u,v,g,rfl⟩
    have m := (Bill.itemized n f (l || p) a).mpr g
    exact ⟨u,v,m,by rw [m]⟩
  rintro ⟨u,v,m,w⟩
  exact ⟨u,v,(Bill.itemized ..).mp m,by rw [← m,w]⟩

theorem once (k i s n f r) (ok : r ∈ options k i s n f) :
    r.award.rest ≤ harm f ∧
    (k=.offset → r.award.rest + min r.award.fine (harm f) = harm f) ∧
    (∀ b, k=.above b → r.award.rest=harm f ∧
      r.award.fine+r.award.rest=r.award.fine+harm f) ∧
    (0<r.award.fine → (r.law=true ∨ r.pact=true) ∧ 0<f.penalty) := by
  obtain ⟨l,p,a,q⟩ := r
  obtain ⟨_,_,⟨_,_,fee,loss,_⟩,_⟩ := (entries ..).mp ok
  change a.rest=damages k (harm f) a.fine at loss
  refine ⟨?_,?_,?_,?_⟩
  · cases k <;> simp [damages] at loss <;> simp only [loss] <;> omega
  · intro h
    subst k
    simp only [damages] at loss
    simp only [loss]
    omega
  · intro b h
    subst k
    exact ⟨loss,congrArg _ loss⟩
  · simp only [fee]
    split
    · rename_i h
      exact fun m => ⟨(Bool.or_eq_true ..).mp h,m⟩
    · simp




theorem difference (b i s n f r) (old : r ∈ Bill.possible i s n f) :
    let u := applyRule (.above b) i s f r
    u.award.rest=harm f ∧
    Bill.gross u.award=Bill.gross r.award+min r.award.fine (harm f) ∧
    (u.award=r.award ↔ r.award.fine=0 ∨ harm f=0) ∧
    (i.covers .damages=false → u.recoverable=r.recoverable) := by
  obtain ⟨l,p,a,q⟩ := r
  obtain ⟨_,_,⟨_,_,_,rest,_⟩,value⟩ := (entries ..).mp ((offset ..).mpr old)
  change a.rest=harm f-a.fine at rest
  change _ ∧ Bill.gross {a with rest:=harm f}=Bill.gross a+min a.fine (harm f) ∧
    ({a with rest:=harm f}=a ↔ a.fine=0 ∨ harm f=0) ∧
    (i.covers .damages=false → payable i s {a with rest:=harm f}=q)
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [Bill.gross]
    omega
  · cases a
    simp only [Award.mk.injEq,true_and,and_true] at *
    omega
  · intro h
    simp [value,payable,included,h]


theorem lost (b i s n f r) (ok : r ∈ options (.above b) i s n f)
    (fine : 0<r.award.fine) (loss : 0<r.award.rest) :
    ∀ y ∈ Bill.possible i s n f, y.award≠r.award := by
  have eq := ((once _ _ _ _ _ _ ok).2.2.1 b rfl).1
  intro y allowed same
  have cap := (once _ _ _ _ _ _ ((offset ..).mpr allowed)).2.1 rfl
  rw [same] at cap
  omega


def exposure (b : Bond) (a : Award) : Exposure :=
  ⟨b.key,b.debtor,b.creditor,a.price,⟨a.interest,⟨a.fine,a.rest⟩,true,a.costs⟩,{}⟩

theorem oldCovered (b a i day) :
    (exposure b a).covered i.covers day []=.ok (Bill.gross (included i a)) := by
  simp [exposure,Debt.covered,Bill.gross,included,Obligations.Surety.received,
    pure,bind,Except.pure,Except.bind]
  <;> rfl

end Dogma.Personal.Volume.PledgeTerms
