import Dogma.PluralPosting
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Plural.External
open Active

structure Statement where
  scale : Nat
  cap : Nat
  balance : Nat
  credited : List Line
  uncredited : Nat
  deriving DecidableEq,Repr

def report (x : History) (n : Nat) (ws : List Wire) : Statement :=
  ⟨x.c.scale,n,n-received x ws,post x n ws,gross ws-total (post x n ws)⟩

def account (x : History) (d k : Person) : Option Statement :=
  if valid x then (ticks x.c d k).bind fun n =>
    if certain x n (entries x d k) then some (report x n (entries x d k)) else none
  else none

def Clear (x : History) (d k : Person) (n : Nat) :=
  Valid x ∧ (∃ q,Right x.c d k q ∧ n*q.count=q.total*x.c.scale) ∧
    ∀ before w tail,entries x d k=before++w::tail → received x before<n → ∃ b,allows x w=some b

theorem clear (x d k n) : Clear x d k n ↔
    valid x=true ∧ ticks x.c d k=some n ∧ certain x n (entries x d k)=true := by
  simp only [Clear,checked,measured,resolved]

theorem account_iff (x d k z) : account x d k=some z ↔
    ∃ n,Clear x d k n ∧ report x n (entries x d k)=z := by
  simp only [account,clear]
  cases valid x <;> cases ticks x.c d k <;> simp
  simp only [and_assoc,exists_eq_left']

theorem actual (x d k z) (h : account x d k=some z) :
    Clear x d k z.cap ∧ z.scale=x.c.scale ∧ z.balance=z.cap-received x (entries x d k) ∧
    z.credited=post x z.cap (entries x d k) ∧ z.uncredited=gross (entries x d k)-total z.credited := by
  obtain ⟨n,v,rfl⟩ := (account_iff ..).mp h
  exact ⟨v,rfl,rfl,rfl,rfl⟩

theorem grossLimit (x ws) : received x ws≤gross ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [gross,received,paid]
    split <;> omega

theorem reconciled (x d k z) (h : account x d k=some z) :
    z.balance+total z.credited=z.cap ∧
    total z.credited+z.uncredited=gross (entries x d k) ∧
    total z.credited=min z.cap (received x (entries x d k)) ∧
    (z.balance=0 ↔ z.cap≤received x (entries x d k)) := by
  obtain ⟨_,_,r,b,u⟩ := actual _ _ _ _ h
  have l := grossLimit x (entries x d k)
  have c := sumPaid x z.cap (entries x d k)
  rw [←b] at c
  omega

theorem once (x d k z e) (h : account x d k=some z) : e∈z.credited ↔
    ∃ before tail,entries x d k=before++e.source::tail ∧
    allows x e.source=some true ∧ e.amount=min (z.cap-received x before) e.source.what.units ∧
      0<e.amount := by
  rw [(actual _ _ _ _ h).2.2.2.1]
  exact applied _ _ _ _

theorem payerSide (x d j k) (p : fromAll x.c=true)
    (a : about x.c d k=true) (b : about x.c j k=true) :
    entries x d k=entries x j k ∧ account x d k=account x j k := by
  have e : entries x d k=entries x j k := by unfold entries pool; simp [p]
  exact ⟨e,by simp only [account,e,(samePayers _ _ _ _ p a b).2]⟩

theorem holderSide (x d k j) (p : toAll x.c=true)
    (a : about x.c d k=true) (b : about x.c d j=true) :
    entries x d k=entries x d j ∧ account x d k=account x d j := by
  have e : entries x d k=entries x d j := by unfold entries pool; simp [p]
  exact ⟨e,by simp only [account,e,(sameHolders _ _ _ _ p a b).2]⟩

theorem allTogether (x d k i j) (p : fromAll x.c=true) (h : toAll x.c=true)
    (a : about x.c d k=true) (b : about x.c i j=true) :
    entries x d k=wires x ∧ account x d k=account x i j := by
  have u : about x.c i k=true := (endpoints ..).mpr ⟨((endpoints ..).mp b).1,((endpoints ..).mp a).2⟩
  have allW (ws : List Wire) : ws.filter (fun _ => true)=ws := by
    induction ws <;> simp_all
  exact ⟨by unfold entries pool; simp [p,h,allW],((payerSide _ _ _ _ p a u).2.trans (holderSide _ _ _ _ h u b).2)⟩

theorem released (x d k i j z) (p : fromAll x.c=true) (h : toAll x.c=true)
    (a : about x.c d k=true) (b : about x.c i j=true) (r : account x d k=some z) :
    account x i j=some z ∧ (z.balance=0 ↔ (file x.c).face*x.c.scale≤received x (wires x)) := by
  have e := allTogether x d k i j p h a b
  have n := (allOrEach _ _ _ _ p h a).mp ((clear ..).mp (actual _ _ _ _ r).1).2.1
  exact ⟨e.2.symm.trans r,by simpa only [n,e.1] using (reconciled _ _ _ _ r).2.2.2⟩

end Dogma.Plural.External
