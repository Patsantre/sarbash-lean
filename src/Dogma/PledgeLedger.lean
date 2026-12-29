import Dogma.PledgePaidRefusal
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File

structure View where
  obligor : Person
  account : Account
  beforeRefusal : Option Suit
  why : Option Effect
  deriving DecidableEq, Repr


def View.claim (z : View) := if z.why.isSome then none else z.beforeRefusal

def answer (i : Input) (v : Timing) (s : Size) (t : Moment) (xs : Payments) (z : Status) : View :=
  let a := book i z t xs
  ⟨z.title.debtor,a,reduce z.beforeRefusal a.outstanding,
    release i z.title a.outstanding v s t⟩

def see (i : Input) (r : Route) (v : Timing) (s : Size) (t : Moment) (xs : Payments) : Option View := do
  let z ← stage i r v s t
  if guarded i r t z xs then some (answer i v s t xs z) else none

theorem seen (i r v s t xs w) :
    see i r v s t xs=some w ↔ ∃ z, stage i r v s t=some z ∧
      Accepted i r t z xs ∧ w=answer i v s t xs z := by
  rw [see]
  simp only [←eligible_iff]
  cases stage i r v s t with
  | none => simp [bind,Option.bind]
  | some z =>
    simp only [bind,Option.bind,Option.some.injEq,exists_eq_left]
    cases g : guarded i r t z xs <;> simp [g] <;> exact eq_comm

theorem amount_iff (i r v s t xs w) (ok : see i r v s t xs=some w) :
    ∃ z a b, stage i r v s t=some z ∧ z.title={i.file.payment.primary.b with debtor:=w.obligor} ∧
       Accepted i r t z xs ∧
       Received i.file.payment.primary.b t xs.prior a ∧ Received z.title t xs.later b ∧
       w.account=amounts i.file.payment.primary.b.units z.collectible a b ∧
       w.why=release i z.title w.account.outstanding v s t := by
  obtain ⟨z,e,ad,rfl⟩ := (seen ..).mp ok
  have title := (originalTerms _ _ _ _ _ _ e).1
  have title2 : z.title={i.file.payment.primary.b with debtor:=z.title.debtor} := by
    exact title.trans (congrArg (fun p => {i.file.payment.primary.b with debtor:=p})
      (congrArg Bond.debtor title.symm))
  obtain ⟨a,b,p,q,h⟩ := (account_iff i z t xs (book i z t xs)).mp rfl
  exact ⟨z,a,b,e,title2,ad,p,q,h,rfl⟩

theorem request_iff (i r v s t xs w) (ok : see i r v s t xs=some w) (u) :
    w.claim=some u ↔ w.why=none ∧ 0<w.account.outstanding ∧
    Inheritance.Conditions i.file i.data t ∧ 0<Inheritance.cap i.file ∧
    u=⟨i.file.payment.i.creditor,i.file.payment.i.surety,i.file.payment.i.id,
       i.file.payment.primary.b.key,.money i.data.currency,
       min w.account.outstanding (Inheritance.cap i.file)⟩ := by
  have eq : w.beforeRefusal=reduce (Inheritance.own i.file i.data t) w.account.outstanding := by
    obtain ⟨z,e,_,rfl⟩ := (seen ..).mp ok
    simp only [answer,(originalTerms _ _ _ _ _ _ e).2]
  rw [View.claim,eq,←reduced i t _ u]
  cases w.why <;> simp

theorem discharged (i r v s t xs w) (ok : see i r v s t xs=some w) (h : w.account.outstanding=0) :
    w.why=none ∧ w.claim=none := by
  obtain ⟨z,a,b,_,_,_,_,_,_,releaseAt⟩ := amount_iff _ _ _ _ _ _ _ ok
  rw [h,settled] at releaseAt
  refine ⟨releaseAt,?_⟩
  cases j : w.claim with
  | none => rfl
  | some u => have pos := ((request_iff _ _ _ _ _ _ _ ok _).mp j).2.1; omega

theorem payable (i r v s t xs w) (ok : see i r v s t xs=some w) (u) (h : w.claim=some u) :
    0<u.qty ∧ u.qty≤w.account.outstanding ∧ u.qty≤Inheritance.cap i.file ∧
    w.why=none ∧ Chronology i ∧ Attached i := by
  obtain ⟨free,bal,_,room,rfl⟩ := (request_iff _ _ _ _ _ _ _ ok _).mp h
  obtain ⟨_,_,⟨_,j,c,_⟩,_⟩ := (seen ..).mp ok
  exact ⟨by dsimp;omega,Nat.min_le_left _ _,Nat.min_le_right _ _,free,c,j⟩

theorem notReceived (i r v s t xs w) (ok : see i r v s t xs=some w) :
    ∀ x ∈ xs.prior++xs.later, x.uid≠i.file.payment.paid.delivery.uid ∧
      ∀ o, i.offer=some o → x.uid≠o.request.offered.uid ∧ x.time.earlier o.request.offered.time=true := by
  obtain ⟨_,_,⟨_,_,_,_,a,_⟩,_⟩ := (seen ..).mp ok
  exact a.2.1

end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
