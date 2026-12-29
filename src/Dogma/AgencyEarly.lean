import Dogma.AgencyPrior
import Dogma.EarlyReply
import Dogma.PlaceRules
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Agency.Advance
open Early Early.Tender

def project (x : File) :=
  {x with prior:=x.prior.map (asCreditor x.context.claim),
          proposed:=asCreditor x.context.claim x.proposed}

def scope (v : Recipient.Reading) (f : Recipient.File) (x : File) :=
  f.bond==x.context.claim && History.closed v f x.prior && address f x.proposed

def Known (v : Recipient.Reading) (f : Recipient.File) (x : File) :=
  f.bond=x.context.claim ∧ History.closed v f x.prior=true ∧ Addressed f x.proposed

theorem proper (v f x) : scope v f x=true ↔ Known v f x := by
  simp [scope,Known,address_iff,and_assoc]

theorem before (v f x) (k : Known v f x) :
    (rest (project x)).units=x.context.claim.units-History.total x.proposed.time x.prior ∧
    Trace.ordered ((project x).prior++[(project x).proposed])=
      Trace.ordered (x.prior++[x.proposed]) := by
  have u := (History.credited v f _ x.proposed.time k.2.1).1
  have o := History.chronology f (x.prior++[x.proposed])
  simp only [History.delivered,List.map_append,List.map,k.1] at u o
  exact ⟨congrArg (Nat.sub x.context.claim.units) u,o⟩

def enter (v f x) :=
  if scope v f x && mayTake (project x) then some (project x) else none

theorem entered (v f x y) : enter v f x=some y ↔
    Known v f x ∧ mayTake (project x)=true ∧ project x=y := by
  unfold enter
  split <;> rename_i h <;> simp only [Bool.and_eq_true,proper] at h
  · simp [h.1,h.2]
  · exact ⟨(fun j => by cases j),fun k => (h ⟨k.1,k.2.1⟩).elim⟩

def insist (v f x s l) := (enter v f x).map (required s l)

theorem necessary (v f x s l) : insist v f x s l=some true ↔
    Known v f x ∧ mayTake (project x)=true ∧ x.rulesKnown=true ∧ right s l x.context=.yes ∧
    Instalments.Due x.terms.part (rest (project x)) (project x).proposed := by
  simp only [insist,Option.map_eq_some',entered,conjunction]
  constructor
  · rintro ⟨_,⟨a,b,rfl⟩,_,u⟩
    exact ⟨a,b,u⟩
  · rintro ⟨a,b,u⟩
    exact ⟨_,⟨a,b,rfl⟩,b,u⟩



def hear (v f x d e space harmless) :=
  if linked x d e then
    (enter v f x).bind fun y => (actual y e.what.choice).map fun n =>
      (n,consider y e.what.choice space harmless)
  else none

theorem outcome (v f x d e space harmless n flag) :
    hear v f x d e space harmless=some (n,flag) ↔
      Known v f x ∧ mayTake (project x)=true ∧ linked x d e=true ∧
      n+(if e.what.choice=.accepted then x.proposed.what.units else 0)=
        x.context.claim.units-History.total x.proposed.time x.prior ∧
      flag=consider (project x) e.what.choice space harmless := by
  by_cases h : linked x d e=true
  · simp only [hear,h,if_true,Option.bind_eq_some,Option.map_eq_some',entered,payment,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨k,b,rfl⟩,_,⟨_,m⟩,rfl,rfl⟩
      exact ⟨k,b,True.intro,m.trans (before v f x k).1,rfl⟩
    · rintro ⟨k,b,_,m,rfl⟩
      exact ⟨_,⟨k,b,rfl⟩,_,⟨b,m.trans (before v f x k).1.symm⟩,rfl,rfl⟩
  · simp [hear,h]

theorem attention (v f x d e space harmless n)
    (h : hear v f x d e space harmless=some (n,true)) :
    e.what.proposal=x.proposed ∧ e.what.choice=.refused ∧ space=true ∧ harmless=.yes ∧
    n=x.context.claim.units-History.total x.proposed.time x.prior := by
  obtain ⟨_,_,u,k,z⟩ := (outcome ..).mp h
  obtain ⟨_,r,p,q,_⟩ := (reviewable ..).mp z.symm
  simp only [linked,Bool.and_eq_true,beq_iff_eq,and_assoc] at u
  exact ⟨u.2.2.2.2.1,r,p,q,by simpa [r] using k⟩

end Dogma.Agency.Advance
