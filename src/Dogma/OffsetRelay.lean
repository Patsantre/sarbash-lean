import Dogma.AssignmentLocalResult
import Dogma.JoinedWorlds

set_option autoImplicit false
namespace Dogma.Offset.Relay
open Cession
open Triangle.ByAssignment.Current




structure Leg where
  move : Move
  sale : Bargain
  known : Option Moment
  checks : CheckList := {}
  deriving Repr

def Leg.event (l : Leg) : Cession.Event := ⟨l.move,.agreement l.sale,l.known⟩

def convey (r : Right) (l : Leg) (t : Moment) :=
  change r l.event t (Votes.allowed r l.move t l.sale l.checks.votes (situation l.checks))

def Transfer (r : Right) (l : Leg) (t : Moment) (s : Share) :=
  Change r l.event t true s ∧ Votes.Permitted r l.move l.sale.quantity l.checks.votes ∧
  (l.checks.ban=false ∨ Cession.yes l.move l.move.debtor l.move.date l.checks.votes.approvals=true) ∧
  l.checks.short=0

theorem convey_iff (r l t s) : convey r l t=some s ↔ Transfer r l t s := by
  rw [convey,change_iff]
  unfold Transfer
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    obtain ⟨_,_,_,_,_,_,_,_,u,v,w⟩ := (Votes.approval_iff ..).mp h
    exact ⟨⟨a,b,c,d,e,f,g,rfl,i⟩,u,v,w⟩
  · rintro ⟨⟨a,b,c,d,e,f,g,_,i⟩,u,v,w⟩
    exact ⟨a,b,c,d,e,f,g,(Votes.approval_iff ..).mpr
      ⟨b,c,d,e,f.1,f.2.1,f.2.2.1,f.2.2.2,u,v,w⟩,i⟩

structure Chain where
  debt : Right
  first : Leg
  second : Leg
  asOf : Moment
  deriving Repr

abbrev Title := Share × Share

def orderly (c : Chain) :=
  c.first.move.date.earlier c.second.move.date && c.first.move.id != c.second.move.id &&
  c.first.move.old != c.second.move.next && Foreign.cashBond c.debt.b

def title (c : Chain) : Option Title := do
  guard (orderly c)
  let a ← convey c.debt c.first c.asOf
  let b ← convey a.acquired c.second c.asOf
  return (a,b)

def Trace (c : Chain) (z : Title) :=
  c.first.move.date.earlier c.second.move.date=true ∧ c.first.move.id≠c.second.move.id ∧
  c.first.move.old≠c.second.move.next ∧ c.debt.b.conduct=.doAct ∧
  (∃ k, c.debt.b.object=.money k) ∧
  Transfer c.debt c.first c.asOf z.1 ∧ Transfer z.1.acquired c.second c.asOf z.2

theorem title_iff (c z) : title c=some z ↔ Trace c z := by
  obtain ⟨a,b⟩ := z
  simp [title,guard,Trace,orderly,Foreign.cashBond_iff,←convey_iff,and_assoc]

theorem face {r l t s} (h : Transfer r l t s) :
    Matches r l.move ∧ s.acquired.b.units+s.prior.b.units=r.b.units ∧
    s.acquired.b.deal=r.b.deal ∧ s.acquired.b.key=r.b.key ∧
    s.acquired.b.debtor=r.b.debtor ∧ s.acquired.b.creditor=l.move.next ∧
    s.prior.b.creditor=l.move.old ∧ s.acquired.b.units=l.sale.quantity := by
  obtain ⟨⟨_,_,m,_,_,_,_,_,split⟩,v,_⟩ := h
  have small := v.2.2.2.2.1
  have total := (remains _ _ _ _ split (ceiling _ _)).1
  rw [split.1,split.2.1] at total ⊢
  exact ⟨m,total,rfl,rfl,rfl,rfl,m.2.2.2.1,Nat.min_eq_right small⟩

theorem lineage {c z} (h : Trace c z) :
    c.first.move.next=c.second.move.old ∧ c.first.move.debtor=c.second.move.debtor ∧
    c.first.move.deal=c.second.move.deal ∧ c.first.move.key=c.second.move.key ∧
    z.1.prior.b.creditor=c.first.move.old ∧ z.2.prior.b.creditor=c.first.move.next ∧
    z.2.acquired.b.creditor=c.second.move.next ∧
    z.1.prior.b.units+z.2.prior.b.units+z.2.acquired.b.units=c.debt.b.units ∧
    z.2.acquired.b.units=c.second.sale.quantity ∧ c.second.sale.quantity≤c.first.sale.quantity := by
  obtain ⟨_,_,_,_,_,a,b⟩ := h
  obtain ⟨m,s,d,k,x,y,v,f⟩ := face a
  obtain ⟨n,t,_,_,_,w,u,g⟩ := face b
  have mid := y.symm.trans n.2.2.2.1
  exact ⟨mid,m.2.2.1.symm.trans (x.symm.trans n.2.2.1),
    m.1.symm.trans (d.symm.trans n.1),m.2.1.symm.trans (k.symm.trans n.2.1),
    v,u.trans mid.symm,w,by omega,g,by omega⟩



theorem oldLimit (x : Papers.Docket) (q s z)
    (ok : Papers.Local.answer x q=.ok (.ok (.ok (.posted s z)))) :
    x.f.counter.b.debtor=x.f.price.event.move.old ∧
    q.n.what.toParty=x.f.price.event.move.next := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,links,_⟩ := (Papers.Local.allowed ..).mp ok
  exact ⟨links.2.1,links.2.2.2.1⟩

theorem neitherLeg {c z} (h : Trace c z) (x : Papers.Docket) (q : LocalKey.Document)
    (leg : x.f.price.event.move=c.first.move ∨ x.f.price.event.move=c.second.move)
    (a : x.f.counter.b.debtor=c.first.move.old) (b : q.n.what.toParty=c.second.move.next)
    (s u) : Papers.Local.answer x q≠.ok (.ok (.ok (.posted s u))) := by
  intro hit
  obtain ⟨p,r⟩ := oldLimit _ _ _ _ hit
  obtain ⟨_,_,_,_,_,i,j⟩ := h
  have ij := (face i).1.2.2.2.2.1
  have jk := (face j).1.2.2.2.2.1
  have middle := (face i).2.2.2.2.2.1.symm.trans (face j).1.2.2.2.1
  rcases leg with e|e
  · rw [e,b] at r
    exact jk (middle.symm.trans r.symm)
  · rw [e,a] at p
    exact ij (p.trans middle.symm)

inductive Slot where | one | two
  deriving Repr, DecidableEq
structure Two (α : Type) where
  one : α
  two : α
  deriving Repr, DecidableEq

def Two.get {α : Type} (a : Two α) : Slot → α
  | .one => a.one
  | .two => a.two

abbrev Ref := Deal × Key

structure Source where
  claim : Claim
  basis : Moment
  arisen : Moment
  deriving Repr, DecidableEq

def Source.ref (x : Source) : Ref := (x.claim.b.deal,x.claim.b.key)
def Source.proof (x : Source) : Cut.Proof :=
  ⟨x.basis,x.arisen,x.claim.term,x.claim.permittedEarly,false⟩

structure Facts where
  chain : Chain
  mail : Cut.Mailbox

  labels : Two Ref
  sources : Two Source


  aliases : Option (Two Ref) := none
  stops : List Stop := []
  deriving Repr

theorem independent (f : Facts) (xs : Two Source) (b : Cut.Mailbox) (labels : Two Ref) :
    title ({f with sources:=xs,mail:=b,labels:=labels} : Facts).chain=title f.chain := rfl

def active (f : Facts) (i j : Slot) : Ref :=
  match i,f.aliases with
  | .two,some r => r.get j
  | _,_ => (f.sources.get j).ref

def index (f : Facts) (i j : Slot) : LocalKey.Index :=
  let p := f.labels.get i
  let a := active f i j
  ⟨p.2,p.1,a.2,a.1⟩

def both (p : Slot → Bool) := p .one && p .two

theorem both_iff (p) : both p=true ↔ ∀ i,p i=true := by
  rw [both,Bool.and_eq_true]
  exact ⟨fun h i => by cases i; exact h.1; exact h.2,fun h => ⟨h _,h _⟩⟩




def distinct (f : Facts) :=
  f.sources.one.claim.b.source != f.sources.two.claim.b.source &&
  both fun i => both fun j =>
    let a := active f i j
    decide ((f.chain.debt.b.deal,f.chain.debt.b.key)≠a ∧ f.labels.one≠a ∧ f.labels.two≠a) &&
    both fun k => decide (active f i .one≠active f k .two)

def Unambiguous (f : Facts) :=
  f.sources.one.claim.b.source≠f.sources.two.claim.b.source ∧
  ∀ i j, ((f.chain.debt.b.deal,f.chain.debt.b.key)≠active f i j ∧
     f.labels.one≠active f i j ∧ f.labels.two≠active f i j) ∧
    ∀ k, active f i .one≠active f k .two

theorem distinct_iff (f) : distinct f=true ↔ Unambiguous f := by
  simp only [distinct,Unambiguous,Bool.and_eq_true,bne_iff_ne,both_iff,decide_eq_true_eq]

theorem apart {f} (h : distinct f=true) (i j) :
    ((index f i j).leftDeal,(index f i j).left)≠
      ((index f i j).rightDeal,(index f i j).right) := by
  have u := ((distinct_iff ..).mp h).2 i j
  change f.labels.get i ≠ active f i j
  cases i
  · exact u.1.2.1
  · exact u.1.2.2

theorem oneSource {f} (h : distinct f=true) (i j k l q)
    (a : LocalKey.Identifies (index f i j) q)
    (b : LocalKey.Identifies (index f k l) q) : j=l := by
  have x := LocalKey.uniquePair _ _ q _ _ ((LocalKey.identified ..).mpr ⟨a,rfl⟩)
    ((LocalKey.identified ..).mpr ⟨b,rfl⟩)
  have y : active f i j=active f k l := congrArg (fun v => (v.rightDeal,v.right)) x
  have ne := ((distinct_iff ..).mp h).2
  cases j <;> cases l
  · rfl
  · exact False.elim ((ne i .one).2 k y)
  · exact False.elim ((ne k .one).2 i y.symm)
  · rfl

theorem sameOrigin {f} (h : distinct f=true) (j k : Slot) :
    (f.sources.get j).claim.b.source=(f.sources.get k).claim.b.source ↔ j=k := by
  have ne := ((distinct_iff ..).mp h).1
  cases j <;> cases k <;> simp [Two.get,ne,Ne.symm ne]

abbrev Dates := Two Moment
def notices (f : Facts) : Two Cut.State :=
  ⟨Cut.boundary f.mail f.chain.first.move f.chain.asOf,
   Cut.boundary f.mail f.chain.second.move f.chain.asOf⟩

def receipts (f : Facts) : Option Dates :=
  match notices f with
  | ⟨.received a,.received b⟩ => some ⟨a,b⟩
  | _ => none

def First (f : Facts) (m : Move) (u : Moment) :=
  Cut.At f.mail m f.chain.asOf u ∧
  ∀ d, Cut.At f.mail m f.chain.asOf d → u.through d=true

def Notified (f : Facts) (d : Dates) :=
  f.mail.consistent=true ∧ f.mail.complete=true ∧
  First f f.chain.first.move d.one ∧ First f f.chain.second.move d.two

theorem receipts_iff (f d) : receipts f=some d ↔ Notified f d := by
  have eq : receipts f=some d ↔
      Cut.boundary f.mail f.chain.first.move f.chain.asOf=.received d.one ∧
      Cut.boundary f.mail f.chain.second.move f.chain.asOf=.received d.two := by
    cases d
    unfold receipts notices
    cases Cut.boundary f.mail f.chain.first.move f.chain.asOf <;>
      cases Cut.boundary f.mail f.chain.second.move f.chain.asOf <;> simp
  rw [eq,Cut.date,Cut.date]
  unfold Notified First
  exact ⟨fun ⟨⟨a,b,c⟩,_,_,e⟩ => ⟨a,b,c,e⟩,fun ⟨a,b,c,e⟩ => ⟨⟨a,b,c⟩,a,b,e⟩⟩

end Dogma.Offset.Relay
