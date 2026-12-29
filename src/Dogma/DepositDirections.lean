import Dogma.DepositOrdered



set_option autoImplicit false
namespace Dogma.Deposit.Directions

def available (f : File) (d : Contribution) (xs : Tape) (t : Moment) (k : Payee) :=
  check f d xs t == some .held && (k == .buyer || permits f (part xs t))

theorem available_iff (f d xs t k) :
    available f d xs t k=true ↔
    Accounted f d xs t .held ∧ (k=.buyer ∨ permits f (part xs t)=true) := by
  simp [available,check_iff]

theorem creditor (f d xs t) (u : compulsory f=false) :
    available f d xs t .seller=true ↔
    Effective f d t ∧ Valid f d (part xs t) ∧ payments (part xs t)=[] ∧
     ∃ e ∈ xs, e.time.through t=true ∧ e.what.move=.clear := by
  simp [available_iff,after_clear _ _ u,Accounted,Report,part_iff,and_assoc]

theorem debtor (f d xs t) :
    available f d xs t .buyer=true ↔
      (∃ p, check f d xs t=some p ∧ demand p=true) := by
  simp [available_iff,can_ask,Accounted,Report]

def amount (r : Reading) (k : Payee) (n : Nat) :=
  if follows r (.out k) == .given k then some n else none

def prospect (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (r : Reading) (y : Yield) (k : Payee) :=
  if available f d xs t k && fits d .text .held y then
    some (Payee.who f k,f.debt.object,f.debt.units,amount r k y.total)
  else none

theorem amount_iff (r k n q) :
    amount r k n=q ↔ ((k=.buyer ∨ r=.author) ∧ q=some n ∨
      k=.seller ∧ r=.text ∧ q=none) := by
  cases k <;> cases r <;> simp [amount,follows] <;> exact eq_comm

theorem prospect_iff (f d xs t r y k a o n q) :
    prospect f d xs t r y k=some (a,o,n,q) ↔
    Accounted f d xs t .held ∧ (k=.buyer ∨ permits f (part xs t)=true) ∧
    y.account=d.receipt.uid ∧ y.paidBuyer=0 ∧ y.paidSeller=0 ∧
    Payee.who f k=a ∧ f.debt.object=o ∧ f.debt.units=n ∧
      ((k=.buyer ∨ r=.author) ∧ q=some y.total ∨ k=.seller ∧ r=.text ∧ q=none) := by
  have j : fits d .text .held y=true ↔ y.account=d.receipt.uid ∧
      y.paidBuyer=0 ∧ y.paidSeller=0 := by
    simp [fits,follows,and_assoc]
    omega
  simp [prospect,available_iff,j,amount_iff,and_assoc]

theorem sameClaim (f d xs t r y o n u) :
    prospect f d xs t r y .buyer=some (f.debt.debtor,o,n,some u) ↔
    claim f d xs t y=some (o,n,u) := by
  simp [prospect_iff,capital_and_gain,Payee.who] <;> exact fun _ _ _ _ _ _ => eq_comm



def remaining (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (r : Reading) (y : Yield) := do
  let ph ← check f d xs t
  match ph with
  | .held => none
  | .out k =>
    if fits d r (.out k) y && follows r (.out k) == Entitlement.given k then
      some (k,y.total-(y.paidBuyer+y.paidSeller))
    else none

theorem remaining_iff (f d xs t r y k n) :
    remaining f d xs t r y=some (k,n) ↔ Accounted f d xs t (.out k) ∧
    fits d r (.out k) y=true ∧ (k=.buyer ∨ r=.author) ∧
      y.paidBuyer+y.paidSeller+n=y.total := by
  rw [←check_iff]
  cases h : check f d xs t with
  | none => simp [remaining,h]
  | some ph =>
    cases ph with
    | held => simp [remaining,h]
    | out w =>
      by_cases j : w=k
      · subst w
        by_cases g : fits d r (.out k) y=true
        · have le := ((fits_iff ..).mp g).2.1
          have u : y.total-(y.paidBuyer+y.paidSeller)=n ↔
              y.paidBuyer+y.paidSeller+n=y.total := by omega
          simp [remaining,h,g,follows_iff,u]
        · simp [remaining,h,g]
      · simp [remaining,h,j]

theorem single (f d xs t r y k n a m)
    (h : remaining f d xs t r y=some (k,n))
    (w : remaining f d xs t r y=some (a,m)) :
    k=a ∧ n=m ∧ (y.paidBuyer=0 ∨ y.paidSeller=0) ∧
      y.paidBuyer+y.paidSeller+n=y.total ∧
      (settled f (.out k)=0 ↔ k=.buyer) := by
  have p := (remaining_iff ..).mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans w))
  exact ⟨rfl,rfl,(unique_gain _ _ _ _ p.2.1).1,p.2.2.2,
    by simpa using reversed_iff _ _ _ _ _ p.1⟩
end Dogma.Deposit.Directions
