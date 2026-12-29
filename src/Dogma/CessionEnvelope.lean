import Dogma.CessionBalanceLedger
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Cession.Bank.Remainder.Routes
open Mail



inductive Scope where | named | whole
  deriving DecidableEq, Repr

structure Ticket where
  share : Share
  who : Person
  deriving Repr

def check (f : File) : Scope → Bool
  | .named => posted f.rights f.order f.payment f.now
  | .whole => Whole.wholePosting f.rights f.order f.payment f.now

def enter (f : File) (q : Scope) : Option Ticket := do
  let s ← place f.rights f.now
  let p ← owner f.rights f.payment.number
  if check f q then return ⟨s,p⟩ else none

def wire (f : File) (p : Person) : Item Delivery :=
  ⟨f.payment.id,f.rights.m.deal,f.payment.booked,
    ⟨f.rights.m.key,f.payment.fromParty,p,.money f.payment.unit,f.payment.amount⟩⟩

theorem enter_iff (f q r) : enter f q=some r ↔ place f.rights f.now=some r.share ∧
    owner f.rights f.payment.number=some r.who ∧ check f q=true := by
  cases r
  cases h : place f.rights f.now <;> cases j : owner f.rights f.payment.number <;>
    cases k : check f q <;> simp [enter,h,j,k]

theorem named_iff (f r) : enter f .named=some r ↔
    place f.rights f.now=some r.share ∧
    credit f.rights f.order f.payment f.now=some (wire f r.who) := by
  rw [enter_iff,credited_iff]
  simp [wire,check,and_comm]

theorem whole_iff (f r) : enter f .whole=some r ↔
    ∃ z, entire f=some z ∧ z.before=r.share ∧ z.recipient=r.who := by
  rw [enter_iff]
  simp only [entire,Whole.review_iff,check]
  constructor
  · rintro ⟨h,j,k⟩
    exact ⟨_,⟨_,_,h,k,j,rfl⟩,rfl,rfl⟩
  rintro ⟨_,⟨s,p,h,k,j,rfl⟩,u,v⟩
  change s=r.share at u
  change p=r.who at v
  exact ⟨u ▸ h,v ▸ j,k⟩

def caps (f : File) (r : Ticket) (k : Box) : Scope → Whole.Rooms
  | .named => ⟨0,discharge k (ledger f.rights r.share) (wire f r.who)⟩
  | .whole => if f.payment.number=f.rights.current then ⟨0,r.share.acquired.b.units⟩
    else if seen k f.payment.booked f.rights.m then ⟨r.share.prior.b.units,0⟩
    else ⟨r.share.prior.b.units,r.share.acquired.b.units⟩

def bounds (f : File) (r : Ticket) (q : Scope) (k : Box) :=
  Whole.range (caps f r k q) f.payment.amount

theorem namedCaps (f r k u v) : Whole.represents (bounds f r .named k) u v ↔
    u=0 ∧ v=(entry k (ledger f.rights r.share) (wire f r.who)).credited := by
  rw [bounds,Whole.exact]
  have n : discharge k (ledger f.rights r.share) (wire f r.who) ≤ f.payment.amount := by
    unfold discharge
    split <;> simp [wire] <;> omega
  simp only [caps,Whole.admissible,entry]
  omega

theorem depends (f r q b k) (h : seen b f.payment.booked f.rights.m =
    seen k f.payment.booked f.rights.m) : bounds f r q b = bounds f r q k := by
  cases q
  · have e : target b f.payment.booked f.rights.m.old [f.rights.m] =
        target k f.payment.booked f.rights.m.old [f.rights.m] := by
      simp [target,last,h]
    simp only [bounds,caps,discharge,addressee,ledger,wire,e]
  · simp only [bounds,caps,h]

def choices (f : File) (r : Ticket) (q : Scope) :=
  [bounds f r q (sample f.box f.payment.booked none),
   bounds f r q (sample f.box f.payment.booked (some f.rights.m))]

theorem choices_iff (f r q z) : z ∈ choices f r q ↔
    ∃ k, Permitted f.box k f.payment.booked ∧ bounds f r q k=z := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl) <;> exact ⟨_,trialAllowed _ _ _,rfl⟩
  rintro ⟨k,p,rfl⟩
  cases h : seen k f.payment.booked f.rights.m
  · left; apply depends
    rw [h,eq_comm,Bool.eq_false_iff,Ne,inSample]
    rintro (a|⟨a,_⟩)
    · rw [(p _).1 a] at h; contradiction
    contradiction
  · right; apply depends
    rw [h,eq_comm,inSample]
    exact Or.inr ⟨rfl,(p _).2 h⟩

theorem support (f r q b) (u : b ∈ choices f r q) (a c) :
    Whole.represents b a c →
    ∃ k, Permitted f.box k f.payment.booked ∧ Whole.admissible (caps f r k q) f.payment.amount a c := by
  obtain ⟨k,p,rfl⟩ := (choices_iff ..).mp u
  exact fun h => ⟨k,p,(Whole.exact ..).mp h⟩

end Dogma.Cession.Bank.Remainder.Routes
