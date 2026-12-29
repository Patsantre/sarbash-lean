import Dogma.AssumptionCompetition
import Obligations.DebtAssumptionDefences
set_option autoImplicit false
namespace Dogma.Assumption.Defence
open Obligations.DebtAssumption
abbrev File := Obligations.DebtAssumption.File Key Person Nat
abbrev Objection := Obligations.DebtAssumption.Objection Key Person
abbrev Counter := Obligations.ClaimTransfer.Claim Key Person Nat
abbrev Time := Obligations.Surety.Moment


def reciprocal (a b : Bond) :=
  a.key != b.key && a.debtor==b.creditor && a.creditor==b.debtor

theorem substitution (a b : Bond) (n : Person) (ne : a.key ≠ b.key)
    (held : b.creditor = a.debtor) (toK : b.debtor = a.creditor) (change : n ≠ a.debtor)
    (clean : a.debtor≠a.creditor) (other : n≠a.creditor) (live : 0<a.units) :
    let new := Cession.replace a .debtor n
    Cession.Content a new ∧ Cession.portfolio [a,b] a .debtor n=some [new,b] ∧
    reciprocal a b=true ∧ reciprocal new b=false ∧
    reciprocal new (Cession.replace b .creditor n)=true := by
  have diff : b≠a := fun e => ne (congrArg Bond.key e.symm)
  simp [reciprocal,Cession.Content,Cession.replace,Cession.address,clean,other,live,diff,
    ne,Ne.symm ne,held,toK,change,Ne.symm change,Cession.portfolio]

def Available (f : File) (g : Objection) (d : Decision) (t : Time) :=
  g.contract=f.agreement.ref.contract ∧ g.debt=f.agreement.ref.debt ∧
  g.creditor=f.agreement.ref.creditor ∧ t.before g.arose=false ∧
  d.mode.owesIncoming=true

theorem common (f : File) (g : Objection) (t a : Time)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ne : f.agreement.ref.incoming ≠ f.agreement.ref.original)
    (ok : f.atTime t a=.ok (r,d)) (src : g.basis = .common) :
    f.canInvoke f.agreement.ref.incoming g t a=.ok true ↔ Available f g d t := by
  simp [Obligations.DebtAssumption.File.canInvoke,Available,ok,ne,src,
    bind,Except.bind,pure,Except.pure,Bool.and_eq_true,and_assoc]
  <;> (repeat' split) <;> simp_all [and_assoc]
  intro p q s u; simp_all

theorem cannot (f : File) (k : Person) (c : Counter) (n : Nat) (effect : Bool) (t a : Time)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime t a=.ok (r,d))
    (notOwn : c.creditor ≠ k) :
    ∃ s : SetoffStanding, (s=.notADebtor ∨ s=.belongsToAnother) ∧
      f.setoff k c n effect t a = .ok ⟨s,r.account.remaining,c.quantity⟩ := by
  simp only [Obligations.DebtAssumption.File.setoff,ok,bind,Except.bind,pure,Except.pure]
  split
  · exact ⟨.notADebtor,Or.inl rfl,rfl⟩
  · simp [notOwn]

theorem untouchedUntil (f : File) (who : Person) (c : Counter) (n : Nat) (t a : Time)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime t a=.ok (r,d)) :
    ∃ s, f.setoff who c n false t a = .ok ⟨s,r.account.remaining,c.quantity⟩ := by
  simp [Obligations.DebtAssumption.File.setoff,ok,bind,Except.bind,pure,Except.pure]

end Dogma.Assumption.Defence
