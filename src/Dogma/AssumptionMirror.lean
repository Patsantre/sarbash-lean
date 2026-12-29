import Dogma.AssumedRoll
import Dogma.AssumptionPleas
import Dogma.OffsetHearing




set_option autoImplicit false
namespace Dogma.Assumption.Defence.Mirror
open Obligations.DebtAssumption

def who (a : Pact) (m : Obligations.DebtAssumption.Mode) := if m.owesOriginal then a.ref.original else a.ref.incoming

def bond (id deal source debtor creditor unit amount : Nat) : Offset.Claim :=
  {b:=⟨id,deal,source,.agreement,debtor,creditor,.doAct,.money unit,amount⟩,term:=.on ⟨0,0⟩}

def claim (a : Pact) (m : Obligations.DebtAssumption.Mode) (unit n : Nat) :=
  bond a.ref.debt a.ref.contract a.ref.debt (who a m) a.ref.creditor unit n
def reverseClaim (a : Pact) (c : Counter) :=
  bond c.id a.ref.contract c.id c.debtor c.creditor c.item c.quantity

def pair (a b : Offset.Claim) (t : Moment) (n : Nat) : Offset.Pair :=
  ⟨b,a,⟨a.b.key+b.b.key+1,b.b.deal,t,⟨a.b.creditor,b.b.creditor,a.b.key,b.b.key,n,some t⟩⟩,none⟩

def directions (a : Pact) (m : Obligations.DebtAssumption.Mode) (unit n : Nat) (c : Counter) (t : Moment) (q : Nat) :=
  let p := claim a m unit n
  let u := reverseClaim a c
  (Offset.single {} (pair u p t q) t,Offset.single {} (pair p u t q) t)

theorem both_iff (a m unit n c t q)
    (different : a.ref.incoming≠a.ref.original)
    (old : c.creditor=a.ref.original) (toK : c.debtor=a.ref.creditor) :
    (Offset.Direction .listed (pair (reverseClaim a c) (claim a m unit n) t q) ↔ m.owesOriginal=true) ∧
    (Offset.Direction .listed (pair (claim a m unit n) (reverseClaim a c) t q) ↔ m.owesOriginal=true) := by
  cases h : m.owesOriginal <;>
    simp [Offset.Direction,pair,claim,reverseClaim,bond,who,old,toK,different,Ne.symm different,h]

theorem afterExit (a unit n c t q)
    (different : a.ref.incoming≠a.ref.original)
    (old : c.creditor=a.ref.original) (toK : c.debtor=a.ref.creditor) :
    directions a .replacement unit n c t q=(none,none) := by
  have k := both_iff a .replacement unit n c t q different old toK
  have block (d : Offset.Pair) (h : Offset.Direction .listed d ↔ Obligations.DebtAssumption.Mode.replacement.owesOriginal=true) :
      Offset.single {} d t=none := by
    cases e : Offset.single {} d t with
    | none => rfl
    | some z => exact (Bool.false_ne_true (h.mp ((Offset.one_iff ..).mp e).1.2.1)).elim
  exact Prod.ext (block _ k.1) (block _ k.2)

theorem stranger (f : Defence.File) (c : Counter) (n : Nat) (effect : Bool) (t s : Time)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime t s=.ok (r,d)) (liable : d.mode.owesIncoming=true)
    (different : f.agreement.ref.incoming≠f.agreement.ref.original)
    (old : c.creditor=f.agreement.ref.original) :
    f.setoff f.agreement.ref.incoming c n effect t s=.ok ⟨.belongsToAnother,r.account.remaining,c.quantity⟩ := by
  simp [Obligations.DebtAssumption.File.setoff,ok,bind,Except.bind,pure,Except.pure,
    old,different,Ne.symm different,liable]

def review (f : Defence.File) (t s : Time) (c : Counter) (q : Nat) := do
  let (r,d) ← (Roll.useCase f t (f.atTime t s)).toOption
  if d.mode == Obligations.DebtAssumption.Mode.subsidiary || !c.monetary || !f.debt.claim.monetary ||
      c.debtor != f.agreement.ref.creditor || c.creditor != f.agreement.ref.original then none else
    some (d.mode,directions f.agreement d.mode f.debt.claim.item r.account.remaining c ⟨t.day,t.withinDay⟩ q)

theorem parties (f t s c q y) (ok : review f t s c q=some y) : Roll.AtDate f t := by
  cases g : Roll.clear f t with
  | false => simp [review,Roll.useCase,g,Except.toOption] at ok
  | true => exact (Roll.names ..).mp g

theorem deny (f : Defence.File) (t s : Time) (c : Counter) (q : Nat)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime t s=.ok (r,d)) (names : Roll.AtDate f t) (gone : d.mode=.replacement)
    (different : f.agreement.ref.incoming≠f.agreement.ref.original)
    (old : c.creditor=f.agreement.ref.original) (toK : c.debtor=f.agreement.ref.creditor)
    (money : c.monetary=true) (debt : f.debt.claim.monetary=true) :
    review f t s c q=some (.replacement,none,none) ∧
    ∀ effect, f.setoff f.agreement.ref.incoming c q effect t s =
      .ok ⟨.belongsToAnother,r.account.remaining,c.quantity⟩ := by
  constructor
  · simp [review,Roll.useCase,(Roll.names ..).mpr names,ok,gone,old,toK,money,debt,Except.toOption,afterExit _ _ _ _ _ _ different old toK]
  · intro effect
    exact stranger f c q effect t s r d ok (by simp [gone,Obligations.DebtAssumption.Mode.owesIncoming]) different old

end Dogma.Assumption.Defence.Mirror
