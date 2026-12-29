import Dogma.AgencyVenue
import Dogma.AgencyOnce



set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Agency.Advance.Later
open Early Early.Tender Ledger

def project (v f xs) (x : File) :=
  {x with prior:=payments v f xs,proposed:=asCreditor x.context.claim x.proposed}

def valid (f : Recipient.File) (xs : List Leg) (x : File) :=
  f.bond==x.context.claim && x.prior==rows xs && accepted f xs &&
    Trace.ordered (x.prior++[x.proposed]) && address f x.proposed

def Before (f : Recipient.File) (xs : List Leg) (x : File) :=
  f.bond=x.context.claim ∧ x.prior=rows xs ∧ Trace.Admissible (rows xs) ∧
    (∀ a∈xs,Chain f a) ∧ Trace.Admissible (x.prior++[x.proposed]) ∧ Addressed f x.proposed

theorem valid_iff (f xs x) : valid f xs x=true ↔ Before f xs x := by
  simp only [valid,Before,Bool.and_eq_true,beq_iff_eq,history,
    Trace.ordered_iff,address_iff,and_assoc]

theorem before (v f xs x) (h : Before f xs x) :
    (rest (project v f xs x)).units=x.context.claim.units-sum v f x.proposed.time xs ∧
    Counted v f x.proposed.time xs (sum v f x.proposed.time xs) ∧
    ∀ k,count k (allRows (fun a => a.first::a.later) xs)≤1 := by
  have b := (history ..).mpr ⟨h.2.2.1,h.2.2.2.1⟩
  have u := whole v f xs x.proposed.time b
  conv at u => lhs;arg 1;rw [h.1]
  exact ⟨congrArg (Nat.sub x.context.claim.units) u,
    (exactSum _ _ _ _ _ h.2.2.2.1).mp rfl,noReuse _ _ b⟩

def enter (v f xs x) :=
  if valid f xs x && mayTake (project v f xs x) then some (project v f xs x) else none

theorem entered (v f xs x y) : enter v f xs x=some y ↔
    Before f xs x ∧ mayTake (project v f xs x)=true ∧ project v f xs x=y := by
  unfold enter
  split <;> rename_i h <;> simp only [Bool.and_eq_true,valid_iff] at h
  · simp [h.1,h.2]
  · exact ⟨(fun j => by cases j),fun k => (h ⟨k.1,k.2.1⟩).elim⟩

def insist (v f xs x s l) := (enter v f xs x).map (required s l)

theorem necessary (v f xs x s l) : insist v f xs x s l=some true ↔
    Before f xs x ∧ mayTake (project v f xs x)=true ∧
    x.rulesKnown=true ∧ right s l x.context=.yes ∧
    Instalments.Due x.terms.part (rest (project v f xs x)) (project v f xs x).proposed := by
  simp only [insist,Option.map_eq_some',entered,conjunction]
  constructor
  · rintro ⟨_,⟨a,b,rfl⟩,_,u⟩
    exact ⟨a,b,u⟩
  · rintro ⟨a,b,u⟩
    exact ⟨_,⟨a,b,rfl⟩,b,u⟩

def hear (v f xs x d e space harmless) :=
  if linked x d e then
    (enter v f xs x).bind fun y => (actual y e.what.choice).map fun n =>
      (n,consider y e.what.choice space harmless)
  else none

theorem outcome (v f xs x d e space harmless n flag) :
    hear v f xs x d e space harmless=some (n,flag) ↔
      Before f xs x ∧ mayTake (project v f xs x)=true ∧ linked x d e=true ∧
      n+(if e.what.choice=.accepted then x.proposed.what.units else 0)=
        x.context.claim.units-sum v f x.proposed.time xs ∧
      flag=consider (project v f xs x) e.what.choice space harmless := by
  by_cases h : linked x d e=true
  · simp only [hear,h,if_true,Option.bind_eq_some,Option.map_eq_some',entered,payment,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨k,b,rfl⟩,_,⟨_,m⟩,rfl,rfl⟩
      exact ⟨k,b,True.intro,m.trans (before v f xs x k).1,rfl⟩
    · rintro ⟨k,b,_,m,rfl⟩
      exact ⟨_,⟨k,b,rfl⟩,_,⟨b,m.trans (before v f xs x k).1.symm⟩,rfl,rfl⟩
  · simp [hear,h]

theorem attention (v f xs x d e space harmless n) :
    hear v f xs x d e space harmless=some (n,true) ↔
    Before f xs x ∧ mayTake (project v f xs x)=true ∧ linked x d e=true ∧
    e.what.choice=.refused ∧ space=true ∧ harmless=.yes ∧
    n=x.context.claim.units-sum v f x.proposed.time xs ∧
    (x.proposed.what.units=n ∨ x.terms.part.inconvenience=false) := by
  rw [outcome]
  constructor
  · rintro ⟨b,a,l,u,g⟩
    obtain ⟨_,w,z,q,r⟩ := (reviewable ..).mp g.symm
    have k : n=x.context.claim.units-sum v f x.proposed.time xs := by simpa [w] using u
    rw [(before v f xs x b).1,←k] at r
    exact ⟨b,a,l,w,z,q,k,r⟩
  · rintro ⟨b,a,l,w,z,q,k,r⟩
    refine ⟨b,a,l,by simp [w,k],Eq.symm ((reviewable ..).mpr ⟨a,w,z,q,?_⟩)⟩
    rw [(before v f xs x b).1,←k]
    exact r

def atVenue (w k p c x v f xs d e space harmless) :=
  (placed w k p c x).bind fun y => hear v f xs y d e space harmless

theorem received (w k p c x v f xs d e space harmless n flag)
    (h : atVenue w k p c x v f xs d e space harmless=some (n,flag)) :
    Venue.Legal w k p c x.whereAt ∧ e.what.proposal=x.proposed ∧
    n+(if e.what.choice=.accepted then x.proposed.what.units else 0)=
      x.context.claim.units-sum v f x.proposed.time xs := by
  obtain ⟨y,u,r⟩ := (Option.bind_eq_some ..).mp h
  obtain ⟨_,_,z,b⟩ := atPoint _ _ _ _ _ _ u
  obtain ⟨_,_,i,a,_⟩ := (outcome ..).mp r
  simp only [linked,Bool.and_eq_true,beq_iff_eq,and_assoc] at i
  exact ⟨((agrees ..).mp u).2.1,i.2.2.2.2.1.trans z,by simpa [z,b] using a⟩

end Dogma.Agency.Advance.Later
