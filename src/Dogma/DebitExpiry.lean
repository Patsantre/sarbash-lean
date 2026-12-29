import Dogma.SecondaryTriangle




set_option autoImplicit false

namespace Dogma.DebitExpiry
open Secondary Secondary.Means Secondary.Means.Instant
open Secondary.Means.Instant.Presentation Offset


def prior (c : Choice) : Choice := ⟨c.path, true⟩


def failed (a : Docket) (d : Presentation.Demand) (i : Tried.File) (x : Result) :=
  Tried.independent a d i && i.reason == .noFunds &&
  emptyAttempt a.facts.principal.b i.before i.instruction.time
    x.booked.principalLeft i.instruction

def Failed (a : Docket) (d : Presentation.Demand) (i : Tried.File) (x : Result) :=
  Tried.independent a d i = true ∧ i.reason = .noFunds ∧
    emptyAttempt a.facts.principal.b i.before i.instruction.time
      x.booked.principalLeft i.instruction = true

theorem failed_iff (a d i x) : failed a d i x = true ↔ Failed a d i x := by
  simp [failed, Failed, and_assoc]



def related (a : Docket) (d : Presentation.Demand) (i : Tried.File) :=
  decide (d.what.amount ≤ i.instruction.presented) &&
    a.bank.order.account == i.before.order.account &&
    (currentBank a.bank d.time && correct a.facts.principal.b a.bank)

def Related (a : Docket) (d : Presentation.Demand) (i : Tried.File) :=
  d.what.amount ≤ i.instruction.presented ∧ a.bank.order.account = i.before.order.account ∧
    DueFrom a.facts.principal.b a.bank d.time

theorem related_iff (a d i) : related a d i = true ↔ Related a d i := by
  simp [related, Related, ← bank_iff, and_assoc]

def explain (v : View) (a : Docket) (d : Presentation.Demand) (i : Tried.File) (c : Choice) :
    Option Tried.Reading := do
  let x ← Add.here v (Tried.earlier a i) i.instruction.time (prior c)
  guard (failed a d i x && related a d i)
  let y ← Add.here v a d.time c
  let e ← examine v a d
  return ⟨x, y, e⟩

theorem explain_iff (v a d i c r) :
    explain v a d i c = some r ↔
    Add.here v (Tried.earlier a i) i.instruction.time (prior c) = some r.first ∧
    Failed a d i r.first ∧ Related a d i ∧
    Add.here v a d.time c = some r.second ∧ examine v a d = some r.aggregate := by
  cases r
  simp only [explain, Option.bind_eq_some, guard, Bool.and_eq_true, failed_iff,
    related_iff, Option.some.injEq, Tried.Reading.mk.injEq]
  simp [failed_iff, related_iff, and_assoc]
  constructor
  · rintro ⟨_,h,g,k,_,j,_,u,rfl,rfl,rfl⟩
    exact ⟨h,g,k,j,u⟩
  · rintro ⟨h,g,k,j,u⟩
    exact ⟨_,h,g,k,_,j,_,u,rfl,rfl,rfl⟩



def Slice (v : View) (a : Docket) (t : Moment) (c : Choice) (r : Result) :=
  Known a c ∧ c.path.owns = true ∧ ∃ n s, HearingAt a t n ∧
    Trace.Admissible (Register.through a.entries t) ∧
    Quota.Follows v.quota v.law a c.path {} (Register.through a.entries t) s ∧
    report v a t n c s = r

theorem slice_iff (v a t c r) : Add.here v a t c = some r ↔ Slice v a t c r := by
  rw [Tried.record]
  constructor
  · rintro ⟨_,h,g⟩
    obtain ⟨f,o,n,s,u,j,e⟩ := (found_iff _ _ _ _ h _ _).mp g
    exact ⟨f,o,n,s,u,((Quota.account_iff ..).mp j).1,((Quota.account_iff ..).mp j).2,e⟩
  · rintro ⟨f,o,n,s,u,ok,q,e⟩
    have h := (consult_iff v a t _).mpr ⟨n,u,rfl⟩
    exact ⟨_,h,(found_iff _ _ _ _ h _ _).mpr
      ⟨f,o,n,s,u,(Quota.account_iff ..).mpr ⟨ok,q⟩,e⟩⟩



theorem old_iff (v a d i c r) :
    Tried.explain v a d i c = some r ↔
    explain v a d i c = some r ∧ a.bank.order.permit = .yes := by
  rw [Tried.exactFile, explain_iff]
  have eq (k : Add.here v a d.time c = some r.second)
      (p : a.bank.order.permit = .yes) : prior c = c := by
    have access := ((Add.oneReading ..).mp k).1.2
    rw [p] at access
    change c.accessNow = true at access
    cases c
    simp_all only [prior]
  constructor
  · rintro ⟨x,⟨j,b,e,n,l,t,p⟩,y,u⟩
    exact ⟨⟨by rw [eq y p]; exact x,⟨j,b,e⟩,⟨n,l,t⟩,y,u⟩,p⟩
  · rintro ⟨⟨x,⟨j,b,e⟩,⟨n,l,t⟩,y,u⟩,p⟩
    rw [eq y p] at x
    exact ⟨x,⟨j,b,e,n,l,t,p⟩,y,u⟩

theorem chronology {v a d i c r} (h : explain v a d i c = some r) :
    a.history.request.time.earlier i.instruction.time = true ∧
    i.instruction.time.earlier d.time = true ∧ i.before.order.permit = .yes ∧
    i.instruction.accepted = true ∧ i.instruction.transferred = 0 ∧
    i.before.funds.amount = 0 ∧ d.what.amount ≤ i.instruction.presented ∧
    i.instruction.presented ≤ r.first.booked.principalLeft ∧ r.first.canDebit = 0 := by
  obtain ⟨x,⟨k,_,m⟩,⟨p,_⟩,_⟩ := (explain_iff ..).mp h
  simp only [Tried.independent, Bool.and_eq_true] at k
  obtain ⟨_,yes,_,_,_,_,_,_,_,ok,_,u,no,z⟩ := (empty_iff ..).mp m
  obtain ⟨_,_,_,_,_,_,_,w⟩ := (slice_iff ..).mp x
  refine ⟨k.1.1.1.1.1.1,k.1.1.1.1.1.2,yes,ok,no,z,p,u,?_⟩
  rw [←w] at m ⊢
  exact (noDebit _ _ _ _ _ m c.path.owns true).1

end Dogma.DebitExpiry
