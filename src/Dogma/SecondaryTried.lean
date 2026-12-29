import Dogma.SecondDemand
import Dogma.MeansAdditional




set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation.Tried
open Offset

inductive Reason where
  | noFunds | form | technical | unidentified
  deriving Repr, DecidableEq
structure File where
  uid : Key
  before : Bank
  instruction : Instruction
  reason : Reason
  deriving Repr, DecidableEq

def earlier (a : Docket) (i : File) := {a with bank:=i.before}

def independent (a : Docket) (d : Demand) (i : File) :=
  let h := visibleHistory a.history d.time
  let t := i.instruction.time
  h.request.time.earlier t && t.earlier d.time && d.uid != i.uid && fresh h i.uid &&
    h.answer.all (fun r => r.time != t && r.what.received != some t) &&
    !(a.papers i.uid).any (fun p => p.time.through d.time) &&
    (Register.through a.entries d.time).all fun e =>
      e.uid != i.uid && e.time != t &&
      match e.what with
      | .payment _ => true
      | .delivery j _ => i.uid != j

def supported (a : Docket) (d : Demand) (i : File) (x : Result) :=
  independent a d i && i.reason==.noFunds &&
    emptyAttempt a.facts.principal.b i.before i.instruction.time x.booked.principalLeft i.instruction &&
    decide (d.what.amount≤i.instruction.presented) && a.bank.order.account==i.before.order.account &&
    currentBank a.bank d.time && correct a.facts.principal.b a.bank && a.bank.order.permit==.yes

def Proven (a : Docket) (d : Demand) (i : File) (x : Result) :=
  independent a d i=true ∧ i.reason=.noFunds ∧
    emptyAttempt a.facts.principal.b i.before i.instruction.time x.booked.principalLeft i.instruction=true ∧
    d.what.amount≤i.instruction.presented ∧ a.bank.order.account=i.before.order.account ∧
    DueFrom a.facts.principal.b a.bank d.time ∧ a.bank.order.permit=.yes

theorem support (a d i x) : supported a d i x=true ↔ Proven a d i x := by
  simp [supported,Proven,←bank_iff,and_assoc]

structure Reading where
  first : Result
  second : Result
  aggregate : Evidence
  deriving Repr, DecidableEq

def explain (v : View) (a : Docket) (d : Demand) (i : File) (c : Choice) : Option Reading := do
  let x ← Add.here v (earlier a i) i.instruction.time c
  if !supported a d i x then none else
  let y ← Add.here v a d.time c
  let e ← examine v a d
  some ⟨x,y,e⟩

theorem exactFile (v a d i c r) :
    explain v a d i c=some r ↔
    Add.here v (earlier a i) i.instruction.time c=some r.first ∧ Proven a d i r.first ∧
    Add.here v a d.time c=some r.second ∧ examine v a d=some r.aggregate := by
  cases r
  simp only [explain,bind,Option.bind_eq_some,Option.some.injEq,Reading.mk.injEq]
  constructor
  · rintro ⟨x,h,g⟩
    cases m : supported a d i x <;> simp [m] at g
    obtain ⟨_,u,_,w,rfl,rfl,rfl⟩ := g
    exact ⟨h,(support ..).mp m,u,w⟩
  rintro ⟨h,m,u,w⟩
  exact ⟨_,h,by simp [(support ..).mpr m,u,w]⟩

theorem record (v a t c r) :
    Add.here v a t c=some r ↔ ∃ rows,consult v a t=some rows ∧ (c,.found r)∈rows := by
  rw [Add.oneReading]
  constructor
  · rintro ⟨k,n,m,g⟩
    have q := (consult_iff v a t _).mpr ⟨n,m,rfl⟩
    exact ⟨_,q,(opinion_iff _ _ _ _ q ..).mpr ⟨k,_,m,g⟩⟩
  rintro ⟨_,j,k⟩
  exact (opinion_iff _ _ _ _ j ..).mp k

theorem chronology {v a d i c r} (h : explain v a d i c=some r) :
    a.history.request.time.earlier i.instruction.time=true ∧ i.instruction.time.earlier d.time=true ∧
    i.instruction.accepted=true ∧ i.instruction.transferred=0 ∧
    d.what.amount≤i.instruction.presented ∧ i.instruction.presented≤r.first.booked.principalLeft ∧
    r.first.canDebit=0 := by
  obtain ⟨x,⟨k,_,m,p,_⟩,_⟩ := (exactFile ..).mp h
  simp only [independent,Bool.and_eq_true] at k
  obtain ⟨_,_,_,_,_,_,_,_,_,ok,_,u,no,_⟩ := (empty_iff ..).mp m
  obtain ⟨_,j,y⟩ := (record ..).mp x
  obtain ⟨_,_,_,s,_,_,w⟩ := (found_iff _ _ _ _ j _ _).mp y
  refine ⟨k.1.1.1.1.1.1,k.1.1.1.1.1.2,ok,no,p,u,?_⟩
  rw [←w] at m ⊢
  exact (noDebit _ _ _ _ _ m c.path.owns c.accessNow).1

theorem authorized {v a d i c r} (h : explain v a d i c=some r) :
    (∃ n,r.second.maySeek.allows n=true ∧ d.what.amount≤n) ↔
    ∃ n,Permitted v a d.time c n ∧ d.what.amount≤n := by
  obtain ⟨_,_,k,_⟩ := (exactFile ..).mp h
  obtain ⟨rows,j,y⟩ := (record ..).mp k
  have eq : ∀ b,(c,.found b)∈rows → b=r.second := by
    intro b m
    exact Option.some.inj (((record ..).mpr ⟨rows,j,m⟩).symm.trans k)
  constructor
  · rintro ⟨n,g,q⟩
    exact ⟨n,(correspondence _ _ _ _ j c n).mp ⟨_,y,g⟩,q⟩
  rintro ⟨n,g,q⟩
  obtain ⟨b,m,u⟩ := (correspondence _ _ _ _ j c n).mpr g
  exact ⟨n,(eq b m) ▸ u,q⟩

theorem stillBlocked {v a d i c r} (h : explain v a d i c=some r)
    (k : min r.second.refusedOrLate r.second.booked.principalLeft ≤
      max r.second.canOffset r.second.canDebit) (n) (m : r.second.maySeek.allows n=true) :
    n=0 := by
  obtain ⟨_,_,p,_⟩ := (exactFile ..).mp h
  obtain ⟨_,j,u⟩ := (record ..).mp p
  exact barrier _ _ _ _ j _ _ u k n m

theorem plausible {v a d i c r} (h : explain v a d i c=some r)
    (k : ∃ n,r.second.maySeek.allows n=true ∧ d.what.amount≤n) :
    r.aggregate.allows true=true := by
  obtain ⟨n,g,m⟩ := (authorized h).mp k
  exact (canSeek _ _ _ _ ((exactFile ..).mp h).2.2.2).mpr ⟨_,n,g,m⟩

end Dogma.Secondary.Means.Instant.Presentation.Tried
