import Dogma.ContinuationThingBridge




set_option autoImplicit false
namespace Dogma.ContinuationThing
open Personal Personal.Promise
open Personal.Transfer.Collateral.Damage
open Current

structure Valuation where
  price : Option Nat
  unpaidLoss : Option Nat
  deriving DecidableEq, Repr

namespace History

def source (h : History) : Personal.File :=
  ⟨h.original,h.i.data.born,h.i.data.defaultAt⟩

def cover (h : History) : Cover :=
  ⟨h.deed,h.i.data.words,h.i.data.catalogue,h.i.data.deals,h.i.data.signed,
    h.i.file.payment.alreadySpent⟩

def losses (h : History) (n : Nat) : DebtBalance :=
  ⟨h.source,h.original,h.i.data.currency,n,.damages⟩

def sum (h : History) (n : Nat) :=
  match h.deed.totalPaymentLimit with
  | none => n
  | some cap => min n (cap - h.i.file.payment.alreadySpent)

def suit (h : History) (obj : Object) (qty : Nat) : Suit :=
  ⟨h.original.creditor,h.deed.surety,h.deed.id,h.original.key,obj,qty⟩

end History


def Due (h : History) :=
  ∃ u, h.i.data.defaultAt = some u ∧ h.i.data.born.through u = true ∧ u.through h.cut = true



def request (h : History) (z : Result) (v : Valuation) :=
  match h.form with
  | .ordinary =>
    Natural.ordinary h.cover h.source h.cut z.left h.i.data.currency v.unpaidLoss
  | .material a => .known (Natural.deliver h.cover h.source h.cut z.left a)

def claim (h : History) (v : Valuation) := (preserved h).map fun z => request h z v

def Demand (h : History) (z : Result) (v : Valuation) (r : Suit) :=
  Due h ∧
  match h.form with
  | .ordinary => ∃ n, v.unpaidLoss = some n ∧ 0 < n ∧
      r = h.suit (.money h.i.data.currency) (h.sum n)
  | .material _ => r = h.suit h.original.object z.left

def Missing (h : History) (v : Valuation) :=
  Due h ∧ h.form = .ordinary ∧ v.unpaidLoss = none

def Answer (h : History) (z : Result) (v : Valuation) : Natural.Amount → Prop
  | .unknown => Missing h v
  | .known none => ¬ Missing h v ∧ ¬ ∃ r, Demand h z v r
  | .known (some r) => Demand h z v r

variable {h : History} {p : Party} {z : Result}

theorem authority_iff (f : Facts h p) : Natural.Authorized h.cover h.source h.cut ↔ Due h := by
  have ⟨_,⟨valid,who,cred,sc,_,inc⟩,_,time⟩ := f.ready
  have ⟨sig,eff,start,_,evt,since,_,_,alive,_⟩ := time
  have signed : h.i.data.signed.through h.cut = true := by
    simp only [Moment.through_iff] at sig start evt since ⊢
    omega
  have day : h.i.facts.starts.day ≤ h.cut.day := by
    simp only [Moment.through_iff] at start evt since
    omega
  constructor
  · exact fun a => a.2.2.2.1
  · intro due
    exact ⟨valid,inc,signed,due,eff ▸ day,alive _ day (Nat.le_refl _),who,cred,sc⟩

theorem losses_iff (f : Facts h p) (usual : h.form = .ordinary) (n) :
    Within h.cover (h.losses n) h.cut ↔ Due h := by
  have backed := f.support
  rw [Supports,usual] at backed
  have limit : h.deed.covers .damages = true := backed.1
  rw [←authority_iff f]
  have basis : Basis (h.losses n) := by intro eq; contradiction
  simp only [Within,Natural.Authorized,basis]
  simp only [History.losses,History.cover,History.source,
    limit,true_and]

theorem amount_eq (h : History) (n : Nat) :
    amount (prepare h.cover (h.losses n) h.cut) n = h.sum n := by
  cases l : h.deed.totalPaymentLimit <;>
    simp [amount,prepare,History.cover,History.sum,l]

theorem cash_iff (f : Facts h p) (usual : h.form = .ordinary) (n r) :
    recover h.cover (h.losses n) h.cut = some r ↔
      Due h ∧ 0 < n ∧ r = h.suit (.money h.i.data.currency) (h.sum n) := by
  have cover := f.support
  rw [Supports,usual] at cover
  have pos : 0 < h.sum n ↔ 0 < n := by
    cases l : h.deed.totalPaymentLimit with
    | none => simp [History.sum,l]
    | some cap =>
      have room := cover.2 cap l
      simp only [History.sum,l]
      omega
  have cred : h.original.creditor = h.deed.creditor := f.ready.2.1.2.2.1
  rw [recover_iff,losses_iff f usual]
  change Due h ∧ 0 < amount (prepare h.cover (h.losses n) h.cut) n ∧
    r = ⟨h.deed.creditor,h.deed.surety,h.deed.id,h.original.key,.money h.i.data.currency,
      amount (prepare h.cover (h.losses n) h.cut) n⟩ ↔ _
  rw [amount_eq,pos,History.suit,cred]

theorem unpriced_iff (f : Facts h p) (usual : h.form = .ordinary) :
    Natural.unpriced h.cover h.source h.cut h.i.data.currency = .unknown ↔ Due h := by
  change (if (recover h.cover (h.losses 1) h.cut).isSome then Natural.Amount.unknown
    else .known none) = .unknown ↔ _
  cases a : recover h.cover (h.losses 1) h.cut with
  | none =>
    have no : ¬ Due h := by
      intro d
      have yes := (cash_iff f usual 1 _).mpr ⟨d,by decide,rfl⟩
      rw [a] at yes
      contradiction
    simp [no]
  | some r => simp [((cash_iff f usual 1 r).mp a).1]

theorem request_iff (ok : Permitted h z) (pos : 0 < z.left) (v r) :
    request h z v = .known (some r) ↔ Demand h z v r := by
  have f := ok.2.1
  cases a : h.form with
  | ordinary =>
    have ⟨k,thing⟩ := f.shape.1
    have obj : h.source.debt.object = .thing k := thing
    cases l : v.unpaidLoss with
    | none => simp [request,a,Natural.ordinary,obj,l,Natural.unpriced,Demand]; split <;> simp
    | some n =>
      simp only [request,a,Natural.ordinary,obj,l,Natural.Amount.known.injEq,Demand,
        Option.some.injEq,exists_eq_left']
      exact cash_iff f a n r
  | material clause =>
    have backed := f.support
    rw [Supports,a] at backed
    obtain ⟨_,agreed,possible,lim,_⟩ := backed
    have cred : h.original.creditor = h.deed.creditor := f.ready.2.1.2.2.1
    simp only [request,a,Natural.Amount.known.injEq,Natural.deliver_iff,authority_iff f,
      agreed,possible,Demand,pos,true_and]
    simp only [History.suit,History.source,History.cover,lim,cred,true_and]

theorem missing_iff (ok : Permitted h z) (v) :
    request h z v = .unknown ↔ Missing h v := by
  cases a : h.form with
  | ordinary =>
    have ⟨k,thing⟩ := ok.2.1.shape.1
    have obj : h.source.debt.object = .thing k := thing
    cases l : v.unpaidLoss <;>
      simp [request,a,Natural.ordinary,obj,l,Missing,unpriced_iff ok.2.1 a]
  | material => simp [request,a,Missing]

theorem answer_iff (ok : Permitted h z) (pos : 0 < z.left) (v a) :
    request h z v = a ↔ Answer h z v a := by
  cases a with
  | unknown => exact missing_iff ok v
  | known s =>
    cases s with
    | some r => exact request_iff ok pos v r
    | none =>
      simp only [Answer,←missing_iff ok,←request_iff ok pos]
      cases request h z v with
      | unknown => simp
      | known u => cases u <;> simp

theorem claim_iff (h v a) : claim h v = some a ↔
    ∃ z, Permitted h z ∧ 0 < z.left ∧ Answer h z v a := by
  cases e : preserved h with
  | none =>
    refine iff_of_false (by simp [claim,e]) ?_
    rintro ⟨z,p,q,_⟩
    have yes := (preserved_iff ..).mpr ⟨p,q⟩
    rw [e] at yes
    contradiction
  | some z =>
    have ⟨p,q⟩ := (preserved_iff ..).mp e
    simp only [claim,e,Option.map,Option.some.injEq,answer_iff p q]
    constructor
    · exact fun a' => ⟨z,p,q,a'⟩
    · rintro ⟨w,allowed,_,ans⟩
      exact unique allowed p ▸ ans

theorem priceIrrelevant (h : History) (v : Valuation) (price) :
    claim h {v with price := price} = claim h v := by
  unfold claim
  cases e : h.form <;> simp [request,e]

theorem materialIrrelevant (h : History) (a : Natural.Terms) (form : h.form = .material a)
    (u v : Valuation) : claim h v = claim h u := by
  unfold claim
  simp [request,form]



theorem dutyKind {v : Valuation} {r : Suit}
    (kept : preserved h = some z) (sued : claim h v = some (.known (some r))) :
    r.k = z.original.creditor ∧ r.p = z.surety ∧ r.instrument = z.instrument ∧
    r.principal = z.original.key ∧
    (r.asset = .money h.i.data.currency ↔ z.kind = .ordinary) ∧
    (r.asset = z.current.object ↔ z.kind = .inKind) ∧
    (z.kind = .ordinary → ∃ n, v.unpaidLoss = some n ∧ 0 < n ∧ r.qty = h.sum n) ∧
    (z.kind = .inKind → r.qty = z.left) := by
  have ⟨allowed,pos⟩ := (preserved_iff ..).mp kept
  simp only [claim,kept,Option.map,Option.some.injEq] at sued
  have demand := ((request_iff allowed pos ..).mp sued).2
  obtain ⟨_,f,orig,id,who,k,_⟩ := allowed
  obtain ⟨j,thing⟩ := f.shape.1
  rw [Result.current,orig,id,who,k]
  cases a : h.form with
  | ordinary =>
    rw [a] at demand
    obtain ⟨n,loss,positive,rfl⟩ := demand
    simp [History.suit,PromiseForm.kind,thing,loss,positive]
  | material clause =>
    rw [a] at demand
    change r = h.suit h.original.object z.left at demand
    rw [demand]
    simp [History.suit,PromiseForm.kind,thing]

end Dogma.ContinuationThing
