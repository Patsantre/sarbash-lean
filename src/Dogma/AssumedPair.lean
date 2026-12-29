import Dogma.AssumedRoll
import Dogma.AssumptionPleas
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
namespace Dogma.Assumption.Defence.Pair
open Obligations.DebtAssumption

def between (a b : Bond) :=
  reciprocal a b && a.debtor != a.creditor && b.debtor != b.creditor &&
    decide (0 < a.units) && decide (0 < b.units)

theorem afterBoth (a b : Bond) (p : Person) (linked : between a b = true) :
    between (Cession.replace a .debtor p) (Cession.replace b .creditor p) = true ↔
      p ≠ a.creditor := by
  simp [between,reciprocal,and_assoc] at linked
  obtain ⟨k,_,r,_,_,x,y⟩ := linked
  simp [between,reciprocal,Cession.replace,k,r,x,y,ne_comm]

def attached (r : Ref Key Person) (a : Bond) :=
  r.debt == a.key && r.contract == a.deal && r.original == a.debtor &&
    r.creditor == a.creditor && r.incoming != a.creditor && r.incoming != a.debtor



def hypothetical (f : File) (a b : Bond) (c s : Time) : Option (Bool × Bool) := do
  let r := f.agreement.ref
  let .ok d := f.agreement.decide f.facts c s | none
  guard (attached r a && between a b && d.mode.owesIncoming)
  let new := Cession.replace a .debtor r.incoming
  return (between new b,between new (Cession.replace b .creditor r.incoming))

theorem shift (f a b c s z) (h : hypothetical f a b c s = some z) :
    z = (false,true) := by
  unfold hypothetical at h
  cases w : f.agreement.decide f.facts c s <;> simp [w,guard] at h
  rename_i d
  obtain ⟨⟨a0,m,_⟩,rfl⟩ := h
  simp [attached,and_assoc] at a0
  have h₁ : f.agreement.ref.incoming ≠ a.creditor := a0.2.2.2.2.1
  have h₂ : f.agreement.ref.incoming ≠ a.debtor := a0.2.2.2.2.2
  have k := (afterBoth _ _ _ m).mpr h₁
  have r : a.debtor = b.creditor := by
    simp [between,reciprocal,and_assoc] at m
    exact m.2.1
  rw [k]
  simp [between,reciprocal,Cession.replace,← r,h₂]



def matching (f : File) (a b : Bond) (balance : Nat) :=
  attached f.agreement.ref a && between a b &&
  a.units==balance && f.debt.claim.monetary && a.object==(.money f.debt.claim.item) &&
  b.object==a.object && a.conduct==Dogma.Mode.doAct && b.conduct==Dogma.Mode.doAct

def status (f : File) (a b : Bond) (c s : Time) : Option Obligations.DebtAssumption.Mode := do
  let .ok (x,d) := f.atTime c s | none
  guard (Roll.clear f c && matching f a b x.account.remaining)
  return d.mode

def check (f : File) (a b : Bond) (c s : Time) : Option (Bool × Bool) :=
  if status f a b c s = some .replacement then hypothetical f a b c s else none

theorem confirmed (f a b c s mode) : status f a b c s=some mode ↔
    ∃ x d, f.atTime c s=.ok (x,d) ∧ Roll.AtDate f c ∧ matching f a b x.account.remaining=true ∧ d.mode=mode := by
  cases e : f.atTime c s with
  | error _ => simp [status,e]
  | ok p => cases p; simp [status,e,guard,Roll.names,and_assoc]

theorem loss (f a b c s z) (h : check f a b c s=some z) :
    ∃ x d, f.atTime c s=.ok (x,d) ∧ x.account.remaining=a.units ∧ 0<a.units ∧
      d.mode.owesOriginal=false ∧ d.mode.owesIncoming=true ∧
      ∀ k n e, f.setoff f.agreement.ref.original k n e c s =
        .ok ⟨.notADebtor,a.units,k.quantity⟩ := by
  unfold check at h
  split at h
  case inr => contradiction
  rename_i yes
  obtain ⟨x,d,v,_,m,q⟩ := (confirmed ..).mp yes
  simp only [matching,between,attached,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at m
  obtain ⟨⟨⟨⟨⟨⟨⟨p,u⟩,t⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := m
  refine ⟨x,d,v,?_,?_,by rw [q];rfl,by rw [q];rfl,?_⟩
  · exact t.symm
  · exact u.1.2
  · intro k n e
    have r : f.agreement.ref.original ≠ f.agreement.ref.incoming := by rw [p.1.1.1.2]; exact p.2.symm
    have tv : x.account.remaining=a.units := t.symm
    simp [File.setoff,v,bind,Except.bind,q,Obligations.DebtAssumption.Mode.owesOriginal,r,pure,Except.pure,tv]

theorem distinguish (f a b c s z) (h : check f a b c s=some z) : z=(false,true) := by
  unfold check at h
  split at h
  · exact shift _ _ _ _ _ _ h
  · contradiction

def debt : Bond := ⟨21,17,8,.agreement,6,1,.doAct,.money 8,100⟩
def back : Bond := ⟨22,18,3,.agreement,1,6,.doAct,.money 8,80⟩
def bad :=
  let f := Tests.file .release
  let a := {f.agreement with ref:={f.agreement.ref with incoming:=1}}
  {f with agreement:=a,facts:=Trials.gathered a 2}

theorem parties :
    reciprocal (Cession.replace debt .debtor 1) (Cession.replace back .creditor 1) = true ∧
    between (Cession.replace debt .debtor 1) (Cession.replace back .creditor 1) = false ∧
    bad.agreement.decide bad.facts ⟨4,0⟩ ⟨4,0⟩ = .error .parties ∧
    check bad debt back ⟨4,0⟩ ⟨4,0⟩ = none ∧
    check (Tests.file .release) debt back ⟨4,0⟩ ⟨4,0⟩ = some (false,true) ∧
    check (Tests.file .release) {debt with key:=99} back ⟨4,0⟩ ⟨4,0⟩ = none := by
  repeat' first | apply And.intro | rfl
def atFour (f : File) (a := debt) := check f a back ⟨4,0⟩ ⟨4,0⟩
def posted (n : Nat) :=
  {Tests.file .release with journal:=[⟨21,11,⟨3,1⟩,.external ⟨7,1,8,n,.principal⟩⟩]}
def old (m : Clause) :=
  (Tests.file m).setoff 6 ⟨22,1,6,8,80,true,.ordinary⟩ 30 true ⟨4,0⟩ ⟨4,0⟩

theorem actual :
    atFour {Tests.file .release with debt:={(Tests.file .release).debt with contract:=18}}=none ∧
    atFour (Tests.file .ordinary)=none ∧
    status (Tests.file .ordinary) debt back ⟨4,0⟩ ⟨4,0⟩=some .solidary ∧
    old .ordinary=.ok ⟨.ownClaim,70,50⟩ ∧ old .release=.ok ⟨.notADebtor,100,80⟩ ∧
    atFour (posted 100)=none ∧ atFour (posted 100) {debt with units:=0}=none ∧
    atFour (posted 40)=none ∧ atFour (posted 40) {debt with units:=60}=some (false,true) ∧
    atFour (Tests.file .release) {debt with object:=.money 9}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Pair
