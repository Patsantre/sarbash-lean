import Dogma.PledgeCash
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File



def objectAt (i : Input) (b : Bond) (n : Nat) :=
  let f := i.file.payment
  {i with file:={i.file with payment:={f with primary:=
    {f.primary with b:={b with units:=n}}}}}

def release (i : Input) (b : Bond) (n : Nat) (v : Timing) (s : Size) (t : Moment) : Option Effect :=
  if 0<n ∧ Denial.read (objectAt i b n) v .whole t=some .declinedAll then some .declinedAll
  else if Inheritance.cap i.file<n ∧ Denial.read i v s t=some .declinedOwn then some .declinedOwn
  else none

theorem entire_iff (i b n v s t) :
    release i b n v s t=some .declinedAll ↔ 0<n ∧ ∃ o, i.offer=some o ∧
      Refusal.good {b with units:=n} i.file.payment.i.surety o.request=true ∧
      ∃ d, Identified (objectAt i b n) v o d t := by
  have e := Denial.all_iff (objectAt i b n) v .whole t
  rw [release]
  split
  · rename_i h; exact iff_of_true rfl ⟨h.1,e.mp h.2⟩
  rename_i h
  have impossible : ¬(0<n ∧ ∃ o, i.offer=some o ∧
      Refusal.good {b with units:=n} i.file.payment.i.surety o.request=true ∧
      ∃ d, Identified (objectAt i b n) v o d t) :=
    fun a => h ⟨a.1,e.mpr a.2⟩
  split <;> simp only [impossible] <;> simp

theorem ownLimit_iff (i b n v s t) :
    release i b n v s t=some .declinedOwn ↔ Inheritance.cap i.file<n ∧
      Denial.read i v s t=some .declinedOwn := by
  unfold release
  split
  · rename_i h
    obtain ⟨o,a,q,_⟩ := (Denial.all_iff ..).mp h.2
    refine iff_of_false (by simp) ?_
    rintro ⟨lt,den⟩
    obtain ⟨_,u,d,_,_,_,_,_,g,_⟩ := (Denial.own_iff ..).mp den
    change i.offer=some o at a
    have same : o=u := Option.some.inj (a.symm.trans d)
    subst u
    simp only [Refusal.good,Bool.and_eq_true,beq_iff_eq] at q g
    exact Nat.ne_of_lt lt (g.2.symm.trans q.2)
  split <;> simp [*]

theorem settled (i b v s t) : release i b 0 v s t=none := by
  simp [release,Nat.not_lt_zero]

def reduce (opening : Option Suit) (n : Nat) : Option Suit := do
  let x ← opening
  if n=0 then none else some {x with qty:=min n x.qty}

theorem reduced (i : Input) (t : Moment) (n : Nat) (r : Suit) :
    reduce (Inheritance.own i.file i.data t) n=some r ↔
    0<n ∧ Inheritance.Conditions i.file i.data t ∧ 0<Inheritance.cap i.file ∧
    r=⟨i.file.payment.i.creditor,i.file.payment.i.surety,i.file.payment.i.id,
       i.file.payment.primary.b.key,.money i.data.currency,min n (Inheritance.cap i.file)⟩ := by
  have openState : ∀ o : Option Suit, reduce o n=some r ↔
      0<n ∧ ∃ u, o=some u ∧ r={u with qty:=min n u.qty} := by
    intro o
    cases o <;> cases n <;> simp [reduce,bind,Option.bind,eq_comm]
  rw [openState]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨a,p,rfl⟩ := (Inheritance.own_iff ..).mp h
    exact ⟨a,p,rfl⟩
  rintro ⟨a,p,rfl⟩
  exact ⟨_,(Inheritance.own_iff ..).mpr ⟨a,p,rfl⟩,rfl⟩

end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
