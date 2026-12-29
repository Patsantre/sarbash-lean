import Dogma.RefundLetter
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration.Direct.Crossing
open Mercy.Notice Ledger



inductive Early where
  | leaveOpen
  | applies
  | noChange
  deriving Repr, DecidableEq

def afterCash (j : Journal) (u : Moment) :=
  (payments j.xs).all fun e => e.time.earlier u

def disposition (j : Journal) (t : Moment) (v : Early) (f : Forgiveness.Finding) (z : Sheet) :
    Option Sheet :=
  match f with
  | .pending _ => none
  | .discharged u =>
    if afterCash j u then some z
    else match v with
      | .leaveOpen => none
      | .applies => some z
      | .noChange => some (base j t)
  | _ => some z

def Chosen (j : Journal) (t : Moment) (v : Early) (f : Forgiveness.Finding) (z a : Sheet) : Prop :=
  match f with
  | .pending _ => False
  | .discharged u =>
    let post := ∀ e ∈ payments j.xs, e.time.earlier u=true
    ((post ∨ v=.applies) ∧ z=a) ∨ (¬ post ∧ v=.noChange ∧ Cash j t a)
  | _ => z=a

theorem disposition_iff (j t v f z a) : disposition j t v f z=some a ↔ Chosen j t v f z a := by
  cases f with
  | discharged u =>
    have eq := List.all_eq_true (l:=payments j.xs) (p:=fun e => e.time.earlier u)
    have iff : afterCash j u=true ↔ ∀ e ∈ payments j.xs, e.time.earlier u=true := eq
    cases v <;> by_cases p : afterCash j u=true <;> simp [disposition,Chosen,← iff,p,← cash_iff]
  | _ => simp [disposition,Chosen]




def supportedEntry (j : Journal) (t : Moment) (v : Early) (m : Forgiveness.File) :=
  match v, readAt .throughEnd j.f.debt m t with
  | .applies, some (.discharged _) => aliveAtEntry j.f m true
  | _, _ => true

theorem supportedEntry_iff (j t v m) : supportedEntry j t v m = true ↔
    (v = .applies → ∀ u, readAt .throughEnd j.f.debt m t = some (.discharged u) →
      j.f.date.earlier u = true) := by
  cases v <;> cases r : readAt .throughEnd j.f.debt m t with
  | none => simp [supportedEntry,r]
  | some a =>
    cases a <;> simp [supportedEntry,r]
    all_goals
      have eq := ((discharge ..).mp r).2.1
      simp [aliveAtEntry,eq,Option.any]



def balance (j : Journal) (t : Moment) (v : Early) (s : Service) : Option Sheet :=
  match s with
  | .unknown => none
  | .noLetter => calculate j t .noLetter
  | .notDelivered m k =>
    if m.delivery.isNone then
      (posted j t m k).bind (fun r => disposition j t v r.1 r.2)
    else none
  | .delivered m k =>
    if m.delivery.isSome && supportedEntry j t v m then
      (posted j t m k).bind (fun r => disposition j t v r.1 r.2)
    else none

def Recorded (j t v m k a) :=
  ∃ f z, Proved j t m k f z ∧ Chosen j t v f z a

def Supported (j : Journal) (t : Moment) (v : Early) (s : Service) (a : Sheet) : Prop :=
  match s with
  | .unknown => False
  | .noLetter => Accounted j.f j.d j.xs t (.out .buyer) ∧ Regular j t ∧ Cash j t a
  | .notDelivered m k => m.delivery=none ∧ Recorded j t v m k a
  | .delivered m k => (∃ u, m.delivery=some u) ∧ (v = .applies → ∀ u, readAt .throughEnd j.f.debt m t = some (.discharged u) → j.f.date.earlier u = true) ∧ Recorded j t v m k a

theorem balance_iff (j t v s a) : balance j t v s=some a ↔ Supported j t v s a := by
  have both (m k) : ((posted j t m k).bind fun r => disposition j t v r.1 r.2)=some a ↔
      Recorded j t v m k a := by
    rw [Option.bind_eq_some]
    constructor
    · rintro ⟨⟨f,z⟩,p,b⟩
      exact ⟨f,z,(posted_iff ..).mp p,(disposition_iff ..).mp b⟩
    · rintro ⟨f,z,p,b⟩
      exact ⟨⟨f,z⟩,(posted_iff ..).mpr p,(disposition_iff ..).mpr b⟩
  cases s with
  | noLetter => exact plain_iff j t .noLetter a rfl
  | unknown => simp [balance,Supported]
  | notDelivered m k => cases e : m.delivery <;> simp [balance,Supported,e,both]
  | delivered m k => cases e : m.delivery <;> cases g : supportedEntry j t v m <;>
    simp [balance,Supported,e,both,←supportedEntry_iff,g]

theorem notReceived {j t v m k a} (h : balance j t v (.notDelivered m k)=some a) :
    calculate j t .noLetter=some a ∧ a.forgiven=0 ∧
    a.stillDue = j.f.debt.units - volume j.f.debt t j.paid := by
  obtain ⟨u,f,z,p,w⟩ := (balance_iff ..).mp h
  obtain ⟨rfl,_,c⟩ := noDelivery p u
  change z=a at w
  subst a
  have b := (consequences (j:=j) (t:=t) (s:=.noLetter) rfl c).2.2
  exact ⟨c,b.1,b.2.1⟩

def ask (j : Journal) (t : Moment) (v : Early) (s : Service) := do
  let z ← balance j t v s
  if (strict j.f j.d j.xs t j.sale j.obstacle).any Balance.canDemand &&
      decide (0<z.stillDue) then some z.stillDue else none

theorem ask_iff (j t v s n) :
    ask j t v s=some n ↔
      (strict j.f j.d j.xs t j.sale j.obstacle).any Balance.canDemand=true ∧
      0<n ∧ ∃ z, Supported j t v s z ∧ z.stillDue=n := by
  simp only [← balance_iff,ask]
  cases balance j t v s with
  | none => simp
  | some z =>
    simp
    constructor
    · rintro ⟨⟨u,b⟩,rfl⟩; exact ⟨u,b,rfl⟩
    · rintro ⟨u,b,rfl⟩; exact ⟨⟨u,b⟩,rfl⟩

end Dogma.Deposit.Returned.Registration.Direct.Crossing
