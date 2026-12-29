import Dogma.ReserveRefundProof




set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain
open Refunds (Case History Resolution seen)

def cutoff (x : Case) (t : Moment) := beforeEnd t (seen x t)
def spent (x : Case) (t : Moment) := draw x.mode x.view x.file (cutoff x t)

theorem spent_bound (x t) :
    spent x t ≤ x.file.funding.sent ∧ spent x t ≤ x.file.due.amount := by
  unfold spent draw
  split <;> omega



def Released (x : Case) (t : Moment) : Prop :=
  (∃ d, x.discharge = some d ∧ d.through t = true) ∨
  (x.file.pact.untilDay.earlier t = true ∧
    occurs x.file.pact x.file.funding x.file.trigger t = false) ∨
  (0 < spent x t ∧ spent x t = x.file.due.amount ∧ laterPart x.file.due = 0)

theorem released_iff (x t) :
    close x.file t (seen x t) (spent x t) = true ↔ Released x t := by
  rw [close_iff]
  unfold Released
  cases h : x.discharge with
  | none => simp [seen,h,Option.filter]
  | some u => cases e : u.through t <;> simp [seen,h,Option.filter,e]



def AppliedElsewhere (x : Case) (t : Moment) (n : Nat) : Prop :=
  let left := x.file.funding.sent - spent x t
  match x.redirect with
  | .none => n = 0
  | .unknown => left = 0 ∧ n = 0
  | .agreed id d b =>
    id ≠ x.file.pact.debt ∧ matchClaim {x.file.pact with debt:=id} d = true ∧
    b.through (atClose x.mode x.file (cutoff x t) (spent x t)) = true ∧
    n = min left d.amount

theorem applied_iff (x t n) :
    other x.file.pact x.redirect (atClose x.mode x.file (cutoff x t) (spent x t))
      (x.file.funding.sent - spent x t) = some n ↔ AppliedElsewhere x t n := by
  cases e : x.redirect with
  | none => simp [AppliedElsewhere,e,other,eq_comm]
  | unknown =>
    by_cases h : x.file.funding.sent - spent x t = 0 <;> simp [AppliedElsewhere,e,other,h,eq_comm]
  | agreed id d b =>
    rw [other_iff]
    simp only [AppliedElsewhere,e]
    exact and_congr_right' (and_congr_right' (and_congr_right' eq_comm))

def Division (x : Case) (t : Moment) (a : Account) : Prop :=
  a.used = spent x t ∧
  ((Released x t ∧ a.closed = true ∧ a.held = 0 ∧ AppliedElsewhere x t a.toOther ∧
    a.used + a.toOther + a.back = x.file.funding.sent) ∨
   (¬ Released x t ∧ a.closed = false ∧ a.toOther = 0 ∧ a.back = 0 ∧
    a.used + a.held = x.file.funding.sent))

theorem division_iff (x t a) :
    allocate x.file.pact (atClose x.mode x.file (cutoff x t) (spent x t))
      (spent x t) (x.file.funding.sent - spent x t)
      (close x.file t (seen x t) (spent x t)) x.redirect = some a ↔ Division x t a := by
  have b := (spent_bound x t).1
  unfold Division
  rw [← released_iff, ← applied_iff]
  cases close x.file t (seen x t) (spent x t) with
  | false =>
    simp [allocate]
    constructor
    · rintro rfl
      simp; omega
    · rcases a with ⟨u,r,h,p,c⟩
      rintro ⟨rfl,rfl,rfl,rfl,w⟩
      simp only at w; simp; omega
  | true =>
    simp [allocate,Option.map_eq_some']
    constructor
    · rintro ⟨k,g,rfl⟩
      have le := other_bound _ _ _ _ _ g
      exact ⟨rfl,rfl,rfl,g,by simp only; omega⟩
    · rcases a with ⟨u,r,h,p,c⟩
      simp only
      rintro ⟨rfl,rfl,rfl,g,w⟩
      exact ⟨r,g,by simp; omega⟩



def Record (x : Case) (xs : History) (t : Moment) (z : Resolution) : Prop :=
  ((∀ d, x.discharge = some d → d.through t = true → x.file.born.through d = true) ∧
    given x.file.pact x.file.funding (cutoff x t) = true ∧
    x.file.due.id = x.file.pact.debt ∧ x.file.due.debtor = x.file.pact.giver ∧
    x.file.due.creditor = x.file.pact.holder ∧
    (matchClaim x.file.pact x.file.due = true ∨ x.redirect = .none) ∧ Division x t z.detail) ∧
  Trace.Admissible (Refunds.atTime xs t) ∧ Refunds.Timely x xs t ∧
  z.fromHolder = x.file.pact.holder ∧ z.forGiver = x.file.pact.giver ∧
  z.paid = Refunds.received x xs t ∧ z.paid + z.remaining = z.detail.back

theorem record_iff (x xs t z) :
    Refunds.decideOn x xs t = some z ↔ Record x xs t z := by
  have split := settlement_iff x.mode x.view x.file t (seen x t) x.redirect z.detail
  dsimp only at split
  rw [Refunds.settles,Refunds.active,split]
  unfold Record
  rw [← division_iff]
  rfl



def principal (z : Resolution) : Option Duty :=
  if 0 < z.detail.back then some ⟨z.fromHolder,z.forGiver,z.detail.back⟩ else none



def unsupported (w : Wire) (z : Resolution) :=
  w.sent - (z.detail.used + z.detail.toOther + z.detail.held + z.paid)

theorem allocation {x xs t z} (h : Refunds.decideOn x xs t = some z) :
    Division x t z.detail ∧ z.paid = Refunds.received x xs t ∧
    z.paid + z.remaining = z.detail.back := by
  obtain ⟨⟨_,_,_,_,_,_,a⟩,_,_,_,_,b,c⟩ := (record_iff ..).mp h
  exact ⟨a,b,c⟩

theorem principal_iff {x xs t z} (h : Refunds.decideOn x xs t = some z) (d : Duty) :
    principal z = some d ↔ Released x t ∧ d.byWhom = x.file.funding.payee ∧
    d.forWhom = x.file.funding.payer ∧ 0 < d.amount ∧
    spent x t + z.detail.toOther + d.amount = x.file.funding.sent := by
  obtain ⟨p,q,_,_⟩ := Refunds.conservation h
  rcases d with ⟨a,b,n⟩
  simp [principal,p,q]
  obtain ⟨⟨u,⟨r,_,_,_,w⟩ | ⟨r,_,_,w,_⟩⟩,_,_⟩ := allocation h
  · simp only [r,true_and]
    constructor
    · rintro ⟨g,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,g,by omega⟩
    · rintro ⟨rfl,rfl,g,e⟩
      exact ⟨by omega,rfl,rfl,by omega⟩
  · simp [r,w]

theorem outstanding {x xs t z} (h : Refunds.decideOn x xs t = some z) :
    unsupported x.file.funding z = z.remaining ∧ z.remaining ≤ z.detail.back ∧
    z.detail.back ≤ x.file.funding.sent := by
  obtain ⟨_,_,_,w⟩ := Refunds.conservation h
  have a := (allocation h).2.2
  unfold unsupported
  omega

theorem unsupported_iff {x xs t z} (h : Refunds.decideOn x xs t = some z) (n : Nat) :
    (0 < n ∧ unsupported x.file.funding z = n) ↔
    Released x t ∧ 0 < n ∧
    spent x t + z.detail.toOther + Refunds.received x xs t + n = x.file.funding.sent := by
  rw [(outstanding h).1]
  obtain ⟨⟨u,⟨r,_,_,_,w⟩ | ⟨r,_,_,w,_⟩⟩,p,q⟩ := allocation h
  · simp only [r,true_and]
    omega
  · have z0 : z.remaining = 0 := by omega
    simp [r,z0]
    omega





theorem no_basis_iff {x xs t z} (h : Refunds.decideOn x xs t = some z) :
    0 < unsupported x.file.funding z ↔ ∀ a, Division x t a →
      a.held = 0 ∧ a.used + a.toOther + Refunds.received x xs t < x.file.funding.sent := by
  obtain ⟨d,p,q⟩ := allocation h
  rw [(outstanding h).1, ← p]
  have k := (Refunds.conservation h).2.2.2
  constructor
  · intro pos a g
    have eq : a = z.detail := Option.some.inj
      (((division_iff ..).mpr g).symm.trans ((division_iff ..).mpr d))
    subst a
    rcases d.2 with ⟨_,_,w,_⟩ | ⟨_,_,_,w,_⟩
    · exact ⟨w,by omega⟩
    · omega
  · intro all
    obtain ⟨e,m⟩ := all _ d
    omega




inductive Attribution where
  | author
  | extension
  deriving Repr, DecidableEq

def explicitCase (x : Case) (t : Moment) :=
  x.file.pact.untilDay.earlier (cutoff x t) &&
    !occurs x.file.pact x.file.funding x.file.trigger (cutoff x t) && x.redirect == Redirect.none

def ifWithheld (x : Case) (t : Moment) (z : Resolution) : Option (Attribution × Nat) :=
  let n := unsupported x.file.funding z
  if 0 < n then some (if explicitCase x t then .author else .extension,n) else none

theorem enrichment_iff {x xs t z} (h : Refunds.decideOn x xs t = some z)
    (voice : Attribution) (n : Nat) :
    ifWithheld x t z = some (voice,n) ↔
    (Released x t ∧ 0 < n ∧
      spent x t + z.detail.toOther + Refunds.received x xs t + n = x.file.funding.sent) ∧
    (voice = .author ↔ x.file.pact.untilDay.earlier (cutoff x t) = true ∧
      occurs x.file.pact x.file.funding x.file.trigger (cutoff x t) = false ∧ x.redirect = .none) := by
  rw [← unsupported_iff h]
  have e : explicitCase x t = true ↔
      x.file.pact.untilDay.earlier (cutoff x t) = true ∧
      occurs x.file.pact x.file.funding x.file.trigger (cutoff x t) = false ∧ x.redirect = .none := by
    simp [explicitCase,and_assoc]
  rw [← e]
  cases voice <;> cases k : explicitCase x t <;> simp [ifWithheld,k] <;> omega




theorem first_debt_iff (x : Case) (t : Moment) (d : Duty) (rule : x.redirect = .none) :
    (Refunds.decideOn x [] t).bind principal = some d ↔
    (∀ u, x.discharge = some u → u.through t = true → x.file.born.through u = true) ∧
    given x.file.pact x.file.funding (cutoff x t) = true ∧ related x.file = true ∧
    Released x t ∧ d.byWhom = x.file.funding.payee ∧
    d.forWhom = x.file.funding.payer ∧ 0 < d.amount ∧
    spent x t + d.amount = x.file.funding.sent := by
  rw [Option.bind_eq_some]
  constructor
  · rintro ⟨z,h,e⟩
    obtain ⟨⟨a,g,i,p,q,_,_,w⟩,_⟩ := (record_iff ..).mp h
    obtain ⟨r,b,c,v,k⟩ := (principal_iff h d).mp e
    rcases w with ⟨_,_,_,u,_⟩ | ⟨nr,_⟩
    · simp [AppliedElsewhere,rule] at u
      exact ⟨a,g,by simp [related,i,p,q],r,b,c,v,by omega⟩
    · exact (nr r).elim
  · rintro ⟨a,g,j,r,b,c,v,k⟩
    simp [related,and_assoc] at j
    let z : Resolution :=
      ⟨⟨spent x t,0,0,d.amount,true⟩,x.file.pact.holder,x.file.pact.giver,0,d.amount⟩
    have valid : Refunds.decideOn x [] t = some z := by
      apply (record_iff ..).mpr
      refine ⟨⟨a,g,j.1,j.2.1,j.2.2,.inr rule,⟨rfl,.inl ⟨r,rfl,rfl,?_,?_⟩⟩⟩,
        (Trace.ordered_iff ..).mp rfl,?_,rfl,rfl,rfl,Nat.zero_add _⟩
      · simp [AppliedElsewhere,rule,z]
      · simpa [z] using k
      · simp [Refunds.Timely]
    exact ⟨z,valid,(principal_iff valid d).mpr ⟨r,b,c,v,by simpa [z] using k⟩⟩

end Dogma.Reserve.PaymentBargain
