import Dogma.SpecificAuthority
import Dogma.RescuePayment




set_option autoImplicit false
namespace Dogma.Rescue.OpenReward
open Origin Specific

inductive Stage where
  | unconfirmed
  | bound (maker : Person) (object : Key) (amount : Nat)
  | due (b : Bond)
  deriving DecidableEq, Repr

def status (d : File) :=
  match reward d with
  | some b => Stage.due b
  | none => match d.announced with
    | some p => if binding d p then .bound p.what.maker p.what.thing p.what.amount else .unconfirmed
    | none => .unconfirmed

theorem due (d b) : status d = .due b ↔ Earned d b := by
  rw [←reward_iff]
  cases h : reward d
  · cases x : d.announced <;> simp [status,h,x]
    split <;> simp
  · simp [status,h]

theorem stillBound (d p) (a : d.announced=some p) :
    status d = .bound p.what.maker p.what.thing p.what.amount ↔
      Eligible d p ∧ ¬∃ b, Earned d b := by
  cases h : reward d <;> simp [status,h,a,←binding_iff,←reward_iff]

theorem maker (d b) (h : status d = .due b) :
    ∃ p f, d.announced=some p ∧ d.discovered=some f ∧
      b.debtor=p.what.maker ∧ b.creditor=f.finder ∧
      perform [] ⟨p.what.maker,none,.create b⟩=some (.established b) := by
  obtain ⟨p,f,s,t,⟨_,_,_,n⟩,_,_,_,g,rfl⟩ := (due ..).mp h
  exact ⟨p,f,s,t,rfl,rfl,by
    rw [perform,action_iff]
    simp [Permitted,Formation,action,Binds,Ne.symm g,n]⟩

theorem every (d : File) (p : Item Promise) (a : d.announced = some p) (e : Eligible d p)
    (t : Moment) (before : p.time.earlier t=true) (seen : t.through d.cutoff=true)
    (person : Person) (diff : person ≠ p.what.maker) :
    status {d with discovered:=some ⟨person,p.what.thing,t⟩} =
      .due ⟨p.uid,d.deal,p.uid,.unilateral,p.what.maker,person,.doAct,.money 1,p.what.amount⟩ := by
  rw [due]
  exact ⟨p,_,a,rfl,e,rfl,before,seen,diff,rfl⟩

def book (d : File) (b : Bond) (xs : List (Item Delivery)) :=
  Trace.ordered (events d xs) && (events d xs).all (fun e => e.uid != b.key)

def account (d : File) (xs : List (Item Delivery)) : Option (Bond × Account) := do
  let b ← reward d
  let f ← d.discovered
  if book d b xs then some (b,balance b d.cutoff (after d xs f.found)) else none

theorem accounted (d xs b a) : account d xs=some (b,a) ↔
    Earned d b ∧ Trace.Admissible (events d xs) ∧ (∀ e ∈ events d xs,e.uid ≠ b.key) ∧
    ∃ f, d.discovered=some f ∧ Charge d xs b f.found a := by
  have c (b t) : Charge d xs b t a ↔ balance b d.cutoff (after d xs t)=a :=
    (balance_iff ..).symm
  rw [←reward_iff]
  cases u : reward d with
  | none => simp [account,u]
  | some v =>
    cases t : d.discovered with
    | none => simp [account,u,t]
    | some f =>
      simp only [account,u,t,bind,Option.bind,Option.some.injEq,exists_eq_left,c]
      by_cases e : v=b
      · subst v
        simp [book,Trace.ordered_iff,List.all_eq_true,and_assoc]
      split <;> simp [e]

theorem same (d xs u) (h : calculate d xs = some u) :
    account d xs = some (u.bonus,u.paidBonus) := by
  obtain ⟨a,_,_,t,i,f,r,g,_,_,_,c,_⟩ := (fromBoth ..).mp h
  exact (accounted ..).mpr ⟨a,t,fun e m => (i e m).1,f,g,c⟩



def combined (d : File) (xs : List (Item Delivery)) : Option (Nat × Option Nat) :=
  match expenses d with
  | none => (account d xs).map (fun (v : Bond × Account) => (v.2.openAmount,none))
  | some _ => (calculate d xs).map (fun (v : Accounts) => (v.paidBonus.openAmount,some v.paidCare.openAmount))

theorem shared (d xs n c) : combined d xs = some (n,some c) ↔
    ∃ u, calculate d xs = some u ∧ u.paidBonus.openAmount = n ∧ u.paidCare.openAmount = c := by
  cases h : expenses d
  · have e : calculate d xs = none := by
      cases z : calculate d xs
      · rfl
      · obtain ⟨_,u,_⟩ := (fromBoth ..).mp z
        have w := (costs_iff ..).mpr u
        rw [h] at w
        contradiction
    cases j : account d xs <;> simp [combined,h,j,e]
  · cases j : calculate d xs <;> simp [combined,h,j]

theorem alone (d xs n) : combined d xs = some (n,none) ↔
    expenses d=none ∧ ∃ b a, account d xs=some (b,a) ∧ a.openAmount=n := by
  cases h : expenses d
  · cases j : account d xs with
    | none => simp [combined,h,j]
    | some v =>
      cases v
      simp [combined,h,j]
      exact ⟨fun e => ⟨_,_,⟨rfl,rfl⟩,e⟩,by rintro ⟨_,_,⟨rfl,rfl⟩,e⟩;exact e⟩
  · cases j : calculate d xs <;> simp [combined,h,j]

end Dogma.Rescue.OpenReward
