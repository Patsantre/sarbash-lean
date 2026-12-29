import Dogma.InterestLedger



set_option autoImplicit false
namespace Dogma.Interest.Bonds

structure Period where
  model : Model
  file : File
  window : Window
  rate : Rate
  divisor : Nat
  last : Nat
  feeId : Key
  deriving DecidableEq, Repr

structure Pair where
  capital : Bond
  charge : Bond
  reason : Title
  deriving Repr, DecidableEq



def Fresh (p : Period) :=
  p.file.c.bond.basis ≠ .derived p.file.c.bond.key ∧
  p.file.c.bond.basis ≠ .derived p.feeId ∧
  ∀ e ∈ p.file.events, e.what.forKey ≠ p.feeId

def fresh (p : Period) :=
  p.file.c.bond.basis != .derived p.file.c.bond.key &&
  p.file.c.bond.basis != .derived p.feeId &&
  p.file.events.all (fun e => e.what.forKey != p.feeId)

theorem fresh_iff (p : Period) : fresh p = true ↔ Fresh p := by
  simp [fresh,Fresh,List.all_eq_true,and_assoc]

def ready (p : Period) :=
  p.file.split == Amount.Debt.mk 0 0 p.file.c.bond.units 0 0 0 &&
  p.feeId != p.file.c.bond.key &&
  p.window.untilDay == p.last+1 && fresh p && p.file.events.all (fun e => decide (e.time.day ≤ p.last))

def Cut (p : Period) :=
  p.file.split = Amount.Debt.mk 0 0 p.file.c.bond.units 0 0 0 ∧
  p.feeId ≠ p.file.c.bond.key ∧ p.window.untilDay = p.last+1 ∧ Fresh p ∧
  ∀ e ∈ p.file.events, e.time.day ≤ p.last

theorem ready_iff (p) : ready p = true ↔ Cut p := by
  simp [ready,Cut,fresh_iff,List.all_eq_true,and_assoc]

def two (p : Period) (principal feeAmount : Nat) : Pair :=
  let a := p.file.c.bond
  ⟨{a with units:=principal},
    {a with key:=p.feeId,source:=a.key,basis:=.derived a.key,units:=feeAmount},
    title p.model.scope p.file.c⟩

def issue (p : Period) (curve : Schedule) : Option Pair := do
  let principal ← outstanding p.model.order p.file p.last
  let num ← fee p.model p.file p.window p.rate curve
  let amount ← (Scale.mk num p.divisor).exact 1
  if ready p && decide (0 < principal) && decide (0 < amount) then
    some (two p principal amount)
  else none

def Due (p : Period) (curve : Schedule) (z : Pair) :=
  ∃ principal num amount,
    outstanding p.model.order p.file p.last = some principal ∧
    Payable p.model p.file p.window p.rate curve num ∧
    0 < p.divisor ∧ amount*p.divisor = num ∧ Cut p ∧
    0 < principal ∧ 0 < amount ∧ two p principal amount = z

theorem issue_iff (p curve z) : issue p curve = some z ↔ Due p curve z := by
  simp only [issue,Due,bind,Option.bind_eq_some,Scale.exact_iff,Nat.one_mul,←fee_iff]
  constructor
  · rintro ⟨a,h,b,k,c,⟨d,e⟩,w⟩
    split at w
    · rename_i yes
      simp only [Bool.and_eq_true,decide_eq_true_eq,ready_iff] at yes
      exact ⟨a,b,c,h,k,d,e,yes.1.1,yes.1.2,yes.2,Option.some.inj w⟩
    · cases w
  · rintro ⟨a,b,c,h,k,d,e,g,q,r,rfl⟩
    exact ⟨a,h,b,k,c,⟨d,e⟩,by simp [ready_iff,g,q,r]⟩

theorem claims (p curve z) (h : issue p curve=some z) :
    z.capital.key ≠ z.charge.key ∧ z.capital.deal = z.charge.deal ∧
    z.charge.source = z.capital.key ∧ z.charge.basis = .derived z.capital.key ∧
    liable z.reason = true ∧
    ∃ k d x, k ≠ d ∧ 0 < z.capital.units ∧ 0 < z.charge.units ∧
      Owes z.capital d k .doAct (.money x) z.capital.units ∧
      Owes z.charge d k .doAct (.money x) z.charge.units := by
  obtain ⟨m,n,r,_,pay,_,_,cut,a,b,rfl⟩ := (issue_iff ..).mp h
  obtain ⟨positive,_,_,different,_⟩ := pay
  obtain ⟨x,money⟩ := positive.2.1
  have g := (title_iff ..).mpr positive
  exact ⟨Ne.symm cut.2.1,rfl,rfl,rfl,g,p.file.c.bond.creditor,p.file.c.bond.debtor,x,
    Ne.symm different,a,b,⟨rfl,rfl,positive.1,money,rfl⟩,⟨rfl,rfl,positive.1,money,rfl⟩⟩

theorem distinct_entry (p curve z) (h : issue p curve=some z) (e : Item Delivery) :
    ¬ (z.capital.direct e = true ∧ z.charge.direct e = true) := by
  rintro ⟨a,b⟩
  exact (claims _ _ _ h).1 (((direct_iff ..).mp a).2.1.symm.trans ((direct_iff ..).mp b).2.1)

theorem newCharge (p curve z) (h : issue p curve=some z) :
    z.capital.basis ≠ z.charge.basis ∧
    z.capital.basis ≠ .derived z.charge.key ∧
    ∀ e ∈ p.file.events, e.what.forKey ≠ z.charge.key ∧ z.charge.direct e=false := by
  obtain ⟨m,n,r,_,_,_,_,cut,_,_,rfl⟩ := (issue_iff ..).mp h
  obtain ⟨notSelf,notFee,free⟩ := cut.2.2.2.1
  refine ⟨notSelf,notFee,fun e g => ⟨free _ g,?_⟩⟩
  exact Bool.eq_false_iff.mpr (fun ok => free _ g ((direct_iff ..).mp ok).2.1)

end Dogma.Interest.Bonds
