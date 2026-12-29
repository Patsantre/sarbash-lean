import Dogma.Forgiveness
import Dogma.RenewalDeadline
set_option autoImplicit false
namespace Dogma.Mercy




structure Interest where
  owner : Person
  holder : Person
  decision : Key
  property : Bool
  impaired : Bool
  deriving Repr, DecidableEq

def injury (b : Bond) (key : Key) (a : Interest) :=
  a.owner==b.creditor && a.holder != b.creditor && a.holder != b.debtor &&
    a.decision==key && a.property && a.impaired

def Harm (b : Bond) (key : Key) (a : Interest) :=
  a.owner=b.creditor ∧ a.holder≠b.creditor ∧ a.holder≠b.debtor ∧
    a.decision=key ∧ a.property=true ∧ a.impaired=true

theorem harm (b key) (xs : List Interest) :
    xs.any (injury b key)=true ↔ ∃ a ∈ xs, Harm b key a := by
  simp [List.any_eq_true,injury,Harm,and_assoc]

structure Will where
  wantsGift : Bool
  expectsBenefit : Bool
  giftAllowed : Bool
  deriving Repr, DecidableEq

def gift (v : Will) (consents : Bool) := v.wantsGift && consents
def admissible (v : Will) := !v.wantsGift || v.giftAllowed

theorem donative (v c) : gift v c=true ↔ v.wantsGift=true ∧ c=true := by
  simp [gift]
theorem reason (a : Will) (b : Bool) :
    (∀ c, gift {a with expectsBenefit:=b} c=gift a c) ∧
    admissible {a with expectsBenefit:=b}=admissible a := by exact ⟨fun _ => rfl,rfl⟩

inductive Reading where | contract | creditorAlone | ignoreOthers
  deriving Repr, DecidableEq

structure Pact where
  id : Key
  deal : Deal
  key : Key
  byCreditor : Person
  toDebtor : Person
  creditorYes : Bool
  debtorYes : Bool
  signed : Moment
  remission : Nat
  purpose : Will
  effectiveForm : Bool
  deriving Repr, DecidableEq

def agrees (v : Reading) (p : Pact) (b : Bond) (c : Moment) (xs : List Interest) :=
  p.deal==b.deal && p.key==b.key && p.byCreditor==b.creditor &&
  p.toDebtor==b.debtor && b.debtor != b.creditor && p.creditorYes &&
  (v== .creditorAlone || p.debtorYes) && p.signed.through c && decide (p.remission>0) &&
  p.effectiveForm && admissible p.purpose &&
  (v== .ignoreOthers || !xs.any (injury b p.id))

def Agreement (v : Reading) (p : Pact) (b : Bond) (c : Moment) (xs : List Interest) :=
  p.deal=b.deal ∧ p.key=b.key ∧ p.byCreditor=b.creditor ∧ p.toDebtor=b.debtor ∧
  b.debtor≠b.creditor ∧ p.creditorYes=true ∧ (v=.creditorAlone ∨ p.debtorYes=true) ∧
  p.signed.through c=true ∧ 0<p.remission ∧ p.effectiveForm=true ∧
  (p.purpose.wantsGift=false ∨ p.purpose.giftAllowed=true) ∧
  (v=.ignoreOthers ∨ ¬∃ a ∈ xs, Harm b p.id a)

theorem agreement (v p b c xs) :
    agrees v p b c xs=true ↔ Agreement v p b c xs := by
  rw [Agreement,←harm]
  cases f : xs.any (injury b p.id) <;> simp [agrees,admissible,and_assoc,f]

def amount (v : Reading) (p : Pact) (b : Bond) (c : Moment) (xs : List Interest) :=
  if agrees v p b c xs then min b.units p.remission else 0

theorem positive (v p b c xs n) (h : 0<n) :
    amount v p b c xs=n ↔ Agreement v p b c xs ∧ n≤b.units ∧
      n≤p.remission ∧ (n=b.units ∨ n=p.remission) := by
  rw [←agreement]
  cases t : agrees v p b c xs <;> simp [amount,t] <;> omega

theorem objecting (p b c xs) (h : p.debtorYes=false) :
    amount .contract p b c xs=0 := by simp [amount,agrees,h]

theorem injured (p b c xs) (h : ∃ a ∈ xs, Harm b p.id a) :
    amount .contract p b c xs=0 := by
  have w := (harm ..).mpr h
  simp [amount,agrees,w]



def both (p q : Pact) (b d : Bond) (c : Moment) (xs : List Interest) :=
  if b.debtor=d.creditor ∧ b.creditor=d.debtor ∧ p.id=q.id ∧ p.signed=q.signed ∧
      agrees .contract p b c xs ∧ agrees .contract q d c xs
  then some (b.units-p.remission,d.units-q.remission) else none

theorem mutualTerms (p q b d c xs i j) :
    both p q b d c xs=some (i,j) ↔
      b.debtor=d.creditor ∧ b.creditor=d.debtor ∧ p.id=q.id ∧ p.signed=q.signed ∧
      Agreement .contract p b c xs ∧ Agreement .contract q d c xs ∧
      i=b.units-p.remission ∧ j=d.units-q.remission := by
  rw [←agreement,←agreement]
  unfold both
  split
  · rename_i g
    obtain ⟨a,h,k,t,x,y⟩ := g
    simp [a,h,k,t,x,y,eq_comm]
  · rename_i g
    exact ⟨(fun w => by cases w),fun ⟨a,h,k,t,x,y,_⟩ => False.elim (g ⟨a,h,k,t,x,y⟩)⟩
end Dogma.Mercy
