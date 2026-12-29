import Dogma.ActiveExamples
import Dogma.JointOrigins


set_option autoImplicit false
namespace Dogma.Plural.JointDuty.Statutory

structure Office where
  company : Person
  person : Person
  since : Moment
  untilAt : Option Moment
  deriving Repr, DecidableEq

structure Cause where
  caseFile : File
  conduct : Management
  office : Office
  duties : Bool
  act : Moment
  damage : Moment
  known : Moment
  deriving Repr, DecidableEq

def attached (f : File) (t : Moment) (x : Cause) :=
  x.caseFile==f && x.office.company==x.conduct.company && x.office.person==x.conduct.agent &&
    x.duties && x.office.since.through x.act &&
    x.office.untilAt.all (x.act.earlier ·) &&
    x.act.through x.damage && x.damage.through x.known && x.known.through t

def persons (f : File) (t : Moment) (xs : List Cause) :=
  director f .payers ((xs.filter (attached f t)).map Cause.conduct)

theorem linked (f t xs) :
    persons f t xs=true ↔ f.basis=.corporate ∧ f.group.payers.ids.length=2 ∧
    ∀ p∈f.group.payers.ids, ∃ x∈xs, x.caseFile=f ∧
      x.office.company=x.conduct.company ∧ x.office.person=x.conduct.agent ∧ x.duties=true ∧
      x.office.since.through x.act=true ∧
      (∀ u, x.office.untilAt=some u → x.act.earlier u=true) ∧
      x.act.through x.damage=true ∧ x.damage.through x.known=true ∧ x.known.through t=true ∧
      x.conduct.agent=p ∧ f.group.holders.ids=[x.conduct.company] ∧ x.conduct.loss=f.key ∧
      (x.conduct.badFaith=true ∨ x.conduct.unreasonable=true) ∧ x.conduct.causal=true := by
  have ends (x : Cause) : x.office.untilAt.all (x.act.earlier ·)=true ↔
      ∀ u, x.office.untilAt=some u → x.act.earlier u=true := by
    cases x.office.untilAt <;> simp [Option.all]
  rw [persons,director_iff]
  simp [List.mem_filter,attached,ends,and_assoc]
  intro _ _
  constructor
  · intro h p i
    obtain ⟨_,⟨x,j,fa,co,pe,d,u,v,k,w,e,rfl⟩,hg⟩ := h p i
    exact ⟨x,j,fa,co,pe,d,u,v,k,w,e,hg⟩
  · intro h p i
    obtain ⟨x,j,fa,co,pe,d,u,v,k,w,e,hg⟩ := h p i
    exact ⟨x.conduct,⟨x,j,fa,co,pe,d,u,v,k,w,e,rfl⟩,hg⟩

def damages (f : File) (t : Moment) (xs : List Cause) : Passive.Debt :=
  ⟨f,{statutory:=persons f t xs}⟩

theorem directors (f t xs) :
    Passive.ready (damages f t xs)=true ↔
      Frame f ∧ (∃ p∈f.group.payers.ids, ∃ q∈f.group.payers.ids,p≠q) ∧
      persons f t xs=true ∧ f.group.holders.others=[] := by
  simp [Passive.ready_iff,Passive.Ready,damages,Supported]

inductive Right where | quality | other (item : Key)
  deriving Repr, DecidableEq
structure Rental where
  deal : Deal
  thing : Key
  owner : Person
  user : Person
  financed : Bool
  deriving Repr, DecidableEq
structure Purchase where
  forLease : Deal
  thing : Key
  buyer : Person
  seller : Person
  sale : Deal
  deriving Repr, DecidableEq
structure Remedy where
  file : File
  fromSale : Purchase
  origin : Right
  buyerRight : Evidence
  deriving Repr, DecidableEq

def coincide (f : File) (a : Rental) (s : Purchase) (r : Remedy) :=
  r.file==f && r.fromSale==s && r.buyerRight==.yes &&
  a.deal==s.forLease && a.thing==s.thing && a.owner==s.buyer && a.financed &&
  s.sale==f.deal && f.group.payers.ids==[s.seller] && a.owner != a.user &&
  f.group.holders.ids.length==2 && f.group.holders.member a.owner &&
  f.group.holders.member a.user

def title (f : File) (a : Rental) (s : Purchase) (r : Remedy) : Active.Debt :=
  {file:=f,holders:={statutory:=coincide f a s r}}

theorem sameSale (f a s r) :
    coincide f a s r=true ↔ r.file=f ∧ r.fromSale=s ∧ r.buyerRight=.yes ∧
    a.deal=s.forLease ∧ a.thing=s.thing ∧ a.owner=s.buyer ∧ a.financed=true ∧
    s.sale=f.deal ∧ f.group.payers.ids=[s.seller] ∧ a.owner≠a.user ∧
    f.group.holders.ids.length=2 ∧ a.owner∈f.group.holders.ids ∧ a.user∈f.group.holders.ids := by
  simp [coincide,Parties.member_iff,and_assoc]

theorem inLease (f a s r) :
    Active.active (title f a s r)=true ↔
      Frame f ∧ (∃ p∈f.group.holders.ids, ∃ q∈f.group.holders.ids,p≠q) ∧
      coincide f a s r=true := by
  simp [Active.active,determined_iff,title,Active.reasonsFor,Active.wholeThing,Supported,File.side]

def exampleQuality (f : File) (a : Rental) (s : Purchase) (r : Remedy) : Lease :=
  ⟨a.financed,a.owner,a.user,s.seller,s.sale,if r.origin=.quality then some f.key else none⟩

theorem quality (f a s r) (ok : coincide f a s r=true) :
    buyer f .holders (exampleQuality f a s r)=true ↔ r.origin=.quality := by
  obtain ⟨_,_,_,_,_,_,i,j,k,l,m,n,p⟩ := (sameSale ..).mp ok
  cases h : r.origin <;> simp [buyer_iff,exampleQuality,h,i,j,k,l,m,n,p]

def checkBuyers (f : File) (a : Rental) (s : Purchase) (r : Remedy)
    (due cut : Moment) (tape : Active.Tape) :=
  let b := title f a s r
  if Active.active b && due.through cut then
    Active.evaluate .fixed .all ⟨b,due,[],none⟩ tape cut
  else none

theorem served {f a s r due cut tape out}
    (ok : checkBuyers f a s r due cut tape=some out) :
    coincide f a s r=true ∧ due.through cut=true ∧
    ∀ p∈f.group.holders.ids, Active.ceiling (title f a s r) f.group.payers.one p=some f.face := by
  unfold checkBuyers at ok
  dsimp only at ok
  split at ok
  · rename_i gate
    obtain ⟨w,t⟩ := Bool.and_eq_true _ _ |>.mp gate
    exact ⟨((inLease ..).mp w).2.2,t,Active.everyCeiling _ _ _ _ _ _ ok⟩
  contradiction
end Dogma.Plural.JointDuty.Statutory
