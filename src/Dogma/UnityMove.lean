import Dogma.Unity
set_option autoImplicit false
namespace Dogma.Unity
open Cession



def shift (r : Right) (e : Event) (t : Moment) (a l n : Bool) :=
  if e.move.next=e.move.debtor then toSelf r e t a l n
  else (change r e t a).map (fun s => (s,Fate.separate))

theorem unchanged (r e t a l n s) :
    shift r e t a l n = some (s,.separate) ↔ Change r e t a s := by
  by_cases h : e.move.next=e.move.debtor
  · rw [shift,if_pos h,transmission]
    have x : ¬Change r e t a s := fun p => p.2.2.1.2.2.2.2.2.1 h.symm
    cases l <;> cases n <;> simp [x]
  · simp [shift,h,Option.map_eq_some',change_iff]

theorem combined (r e t a l n s f) :
    shift r e t a l n = some (s,f) ↔
      (Change r e t a s ∧ f=.separate) ∨
      (ToDebtor r e t a ∧ Split r e.move (count r e.cause) s ∧
      (f=if l || n then Fate.retained else Fate.gone)) := by
  by_cases h : e.move.next=e.move.debtor
  · have x : ¬Change r e t a s := fun p => p.2.2.1.2.2.2.2.2.1 h.symm
    simp only [shift,if_pos h,transmission,x,false_and,false_or]
  · have x : ¬ToDebtor r e t a := fun p => h p.2.2.2.2.2.1
    cases f <;> simp [shift,h,Option.map_eq_some',change_iff,x]



structure Lease where
  contract : Bond
  property : Key
  deriving Repr, DecidableEq

structure Sale where
  property : Key
  seller : Person
  buyer : Person
  vesting : Moment
  effective : Bool
  deriving Repr, DecidableEq

def lease (a : Lease) (e : Sale) (t : Moment) :=
  if e.property=a.property ∧ e.seller=a.contract.creditor ∧ e.vesting.through t ∧ e.effective
  then rule {a.contract with creditor:=e.buyer} false false
  else rule a.contract false false

theorem rental (a e t) (h : a.contract.debtor≠a.contract.creditor) :
    lease a e t=.gone ↔ e.property=a.property ∧ e.seller=a.contract.creditor ∧
      e.vesting.through t=true ∧ e.effective=true ∧ a.contract.debtor=e.buyer := by
  unfold lease
  split
  · rename_i x; simp [normal,x.1,x.2.1,x.2.2.1,x.2.2.2]
  · rename_i x; simp [normal,h];rintro u v w y _
    exact x ⟨u,v,w,y⟩

namespace Trials
open Cession.Trials
def purchase (v : Nat) := {m with next:=m.debtor, date:=⟨5,v⟩}
def assignment (v k : Nat) : Event :=
  ⟨purchase v,.agreement ⟨3,2,true,true,k⟩,some ⟨5,v⟩⟩
def succ (yes : Bool) : Event := ⟨purchase 1,.inheritance 2 yes,some ⟨5,2⟩⟩
def student := claim 75
def self (e : Event) (n := false) (v := 2) :=
  (shift student e ⟨5,v⟩ true false n).map fun z => (z.1.prior.b.units,z.1.acquired.b.units,z.2)
def rent : Lease := ⟨student.b,81⟩
def deed : Sale := ⟨81,3,2,⟨5,2⟩,true⟩

theorem moves :
    self (succ true)=some (0,75,.gone) ∧ self (succ true) false 1=none ∧
    self (succ false)=none ∧ self (assignment 2 30)=some (45,30,.gone) ∧
    self (assignment 3 30)=none ∧ self (assignment 2 30) true=some (45,30,.retained) ∧
    self (event (deal true true 30)) false 3=some (45,30,.separate) ∧
    lease rent deed ⟨5,2⟩=.gone ∧ lease rent deed ⟨5,1⟩=.separate ∧
    lease rent {deed with property:=82} ⟨5,2⟩=.separate ∧
    lease rent {deed with buyer:=4} ⟨5,2⟩=.separate := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Unity
