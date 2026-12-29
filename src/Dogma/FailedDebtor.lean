import Dogma.PairReturn
import Dogma.ForeignTender
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Plural.ShareBack
open Passive



structure LossFile where
  debt : Debt
  main : Person
  failed : Person
  remains : Person
  arises : Moment
  finalAt : Moment
  known : Evidence
  expense : Evidence
  events : List Step

structure LossBalance where
  former : Account
  failed : Account
  increment : Nat
  newTotal : Nat
  claim : Account
  deriving Repr, DecidableEq

namespace LossFile

def rows (d : LossFile) (t : Moment) := localSteps d.debt t d.events
def paid (d : LossFile) (t : Moment) (p : Person) (u : Moment) :=
  repaid d.debt.file d.main p d.arises u (d.rows t)
def atFailure (d : LossFile) (t : Moment) (p : Person) :=
  account d.debt d.main p d.arises d.finalAt (d.rows t) d.expense .ordinary

def ready (d : LossFile) (t : Moment) :=
  Foreign.money d.debt.file.object && d.arises.earlier d.finalAt && d.finalAt.through t && d.known==Evidence.yes &&
    d.remains != d.failed && d.remains != d.main &&
    d.paid t d.failed t==d.paid t d.failed d.finalAt

def data (d : LossFile) (x : Account) : Failure := ⟨d.failed,x.credited,true⟩

def payable (d : LossFile) (t : Moment) : Option LossBalance := do
  if !d.ready t then none else
    let x ← d.atFailure t d.remains
    let y ← d.atFailure t d.failed
    if x.extra ≠ 0 ∨ y.extra ≠ 0 then none else
      let zs ← allocation d.debt.file .payers none
      let k ← supplement zs d.main (d.data y)
      let us ← survive zs d.main (d.data y)
      let n ← find us d.remains
      return ⟨x,y,k,n,settle n (d.paid t d.remains t)⟩

theorem calculateBalance (d t w) : payable d t=some w ↔
    d.ready t=true ∧ d.atFailure t d.remains=some w.former ∧
    d.atFailure t d.failed=some w.failed ∧ w.former.extra=0 ∧ w.failed.extra=0 ∧
    (∃ zs, allocation d.debt.file .payers none=some zs ∧
      supplement zs d.main (d.data w.failed)=some w.increment ∧
      ∃ us, survive zs d.main (d.data w.failed)=some us ∧
        find us d.remains=some w.newTotal) ∧
    Balances w.newTotal (d.paid t d.remains t) w.claim := by
  cases w with
  | mk x y i n z =>
    cases g : d.ready t
    · simp [payable,g]
    simp only [payable,g,Bool.not_true, Bool.false_eq_true,if_false,true_and,bind,Option.bind_eq_some,←settle_iff]
    constructor
    · rintro ⟨a,h,b,u,k⟩
      split at k
      · contradiction
      next ok =>
        simp only [bind,Option.bind_eq_some] at k
        obtain ⟨rs,r,l,p,ps,j,m,s,v⟩ := k
        cases v
        exact ⟨h,u,by omega,by omega,⟨_,r,p,_,j,s⟩,rfl⟩
    rintro ⟨h,u,a,b,⟨rs,r,p,ps,j,s⟩,v⟩
    refine ⟨x,h,y,u,?_⟩
    simp [a,b,bind,Option.bind_eq_some]
    exact ⟨rs,r,i,p,ps,j,n,s,rfl,rfl,v⟩

theorem cashOnly (d t w) (h : payable d t=some w) :
    ∃ c, d.debt.file.object=.money c := by
  have a := ((calculateBalance ..).mp h).1
  simp only [ready,Bool.and_eq_true,and_assoc] at a
  exact (Foreign.money_iff _).mp a.1

theorem paidOnce (d t w) (h : payable d t=some w) :
    w.former.credited=d.paid t d.remains d.finalAt ∧
    w.failed.credited=d.paid t d.failed t ∧
    w.claim.openAmount=w.newTotal-d.paid t d.remains t ∧
    w.claim.credited+w.claim.openAmount=w.newTotal ∧
    w.claim.credited+w.claim.extra=d.paid t d.remains t := by
  obtain ⟨r,x,y,a,b,_,c⟩ := (calculateBalance ..).mp h
  have e : d.paid t d.failed t=d.paid t d.failed d.finalAt := by
    simp [ready] at r;exact r.2
  rw [e]
  obtain ⟨_,_,_,_,_,_,m⟩ := (account_iff ..).mp x
  obtain ⟨_,_,_,_,_,_,n⟩ := (account_iff ..).mp y
  simp only [paid,Balances] at m n c ⊢
  omega

end LossFile
end Dogma.Plural.ShareBack
