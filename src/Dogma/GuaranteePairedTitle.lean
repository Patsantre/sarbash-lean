import Dogma.GuaranteeCertifiedPayment
import Dogma.CessionSource
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Guarantee.Match.Title
open Obligations.IndependentGuarantee (AssignmentClause)
open Guarantee.Review (point)

theorem linked (g t c xs ys y) (h : recorded g t c xs ys=true) (m : y∈ys) :
    (∃ x ∈ xs, x.right=g.secured ∧ x.debtor=g.parties.principal ∧
      x.change.edge=y.change.edge) ∧ y.instrument=g.id ∧
      (c=.withoutConsent ∨ c=.withConsent ∧ ∃ a, y.assent=some a ∧
        a.instrument=y.instrument ∧ a.deal=y.change.id ∧ a.guarantor=g.parties.guarantor ∧
        a.fromParty=y.change.edge.origin ∧ a.toParty=y.change.edge.next ∧
        (⟨y.change.edge.stamp.day,y.change.edge.stamp.pos⟩ : When).before a.effective=false) := by
  obtain ⟨l,u,p⟩ := (recorded_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := (paired_iff ..).mp p
  obtain ⟨b,j,k⟩ := one e y.change (List.mem_map.mpr ⟨y,m,rfl⟩)
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp j
  exact ⟨⟨x,w,(l x w).1,(l x w).2,k⟩,(authorized_iff ..).mp (u y m)⟩

theorem empty (g t xs ys) (h : recorded g t .prohibited xs ys=true) : ys=[] := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    have k := (linked _ _ _ _ _ y h (List.mem_cons_self ..)).2.2
    simp at k

structure Deal where
  primary : Cession.Right
  source : Cession.Move
  pact : Cession.Bargain
  permitted : Bool
  grant : Order
  edition : Assignee.Edition
  side : SideEntry
  marks : List Certificate.Attestation

def entry (x : Deal) : MainEntry :=
  ⟨x.source.key,x.source.debtor,⟨x.source.id,⟨x.source.old,x.source.next,x.source.date⟩⟩⟩
def original (x : Deal) := x.edition.document.text
def transfer (x : Deal) : Cession.Event :=
  ⟨x.source,.agreement x.pact,some x.source.date⟩
def file (x : Deal) : Assignee.File :=
  ⟨original x,x.edition.assignment,[entry x],[x.side],some x.edition⟩

def together (x : Deal) (f : Call.Request) (e : Item Ledger.Payment) :=
  issue .applicant (original x) x.primary.b x.grant &&
    x.source.date.earlier (point f.main.sent) && x.side.change.edge.stamp.through e.time &&
    EventKeys.distinct [x.source.id,x.side.change.id,f.main.demand,e.uid]
def title (x : Deal) (f : Call.Request) (e : Item Ledger.Payment) :=
  if together x f e then
    Cession.change x.primary (transfer x) (point f.main.sent) x.permitted
  else none

theorem title_iff (x f e s) : title x f e=some s ↔
    issue .applicant (original x) x.primary.b x.grant=true ∧
    x.source.date.earlier (point f.main.sent)=true ∧ x.side.change.edge.stamp.through e.time=true ∧
    EventKeys.Unique [x.source.id,x.side.change.id,f.main.demand,e.uid] ∧
    Cession.Change x.primary (transfer x) (point f.main.sent) x.permitted s := by
  have i : title x f e=some s ↔ together x f e=true ∧
      Cession.change x.primary (transfer x) (point f.main.sent) x.permitted=some s := by
    unfold title
    split <;> simp_all
  simp [i,together,EventKeys.distinct_iff,Cession.change_iff,and_assoc]

def run (x : Deal) (r : Review.Inquiry) (f : Call.Request) (e : Item Ledger.Payment) (t : Moment) := do
  let s ← title x f e
  if s.prior.b.units=0 then
    let z ← Certificate.settle (Certificate.fromEdition x.edition) x.marks .yes (file x) r f e t
    some (s,z)
  else none

theorem result (x r f e t s z) : run x r f e t=some (s,z) ↔
    title x f e=some s ∧ s.prior.b.units=0 ∧
    Certificate.settle (Certificate.fromEdition x.edition) x.marks .yes (file x) r f e t=some z := by
  unfold run
  cases title x f e with
  | none => simp
  | some q =>
    cases Certificate.settle (Certificate.fromEdition x.edition) x.marks .yes (file x) r f e t <;>
      by_cases k : q.prior.b.units=0 <;> simp [k] <;> intros <;> subst_vars <;> simp_all

theorem sameHolder (x r f e t s p z) (h : run x r f e t=some (s,p,z)) :
    s.acquired.b.creditor=p ∧ s.acquired.b.units=x.primary.b.units ∧
    s.acquired.b.debtor=(original x).parties.principal ∧
    x.source.next=x.side.change.edge.next ∧ x.source.date=x.side.change.edge.stamp ∧
    x.edition.assignment≠.prohibited ∧ authorized (original x) x.edition.assignment x.side=true ∧
    f.main.fromParty=p ∧ e.what.beneficiary=p ∧ e.what.received=true := by
  obtain ⟨l,k,w⟩ := (result ..).mp h
  obtain ⟨a,d,g,_,c⟩ := (title_iff ..).mp l
  obtain ⟨_,_,_,_,_,_,_,j,_⟩ := (links ..).mp a
  obtain ⟨_,_,_,_,_,_,_,_,split⟩ := c
  obtain ⟨u,b,_,v,_⟩ := Cession.remains _ _ _ _ split (Cession.ceiling ..)
  rw [k,Nat.add_zero] at u
  obtain ⟨_,_,q⟩ := (Certificate.steps ..).mp w
  obtain ⟨i,y,m,_⟩ := Assignee.rightParty _ _ _ _ _ _ _ q
  obtain ⟨_,path,_,who,_⟩ := (Assignee.settled_iff ..).mp q
  have side : Assignee.untilPaid (file x) e=[x.side] := by simp [Assignee.untilPaid,file,g]
  have main : Assignee.untilSent (file x) f=[entry x] := by
    have u : x.source.date.through (point f.main.sent)=true := by simp [Moment.through,d]
    simp [Assignee.untilSent,file,entry,u]
  have rcd := ((Assignee.prior ..).mp path).1
  rw [side,main] at rcd
  obtain ⟨⟨r',m',_,_,k'⟩,_⟩ := linked _ _ _ _ _ x.side rcd (List.mem_cons_self ..)
  have a' := ((recorded_iff ..).mp rcd).2.1 x.side (List.mem_cons_self ..)
  have y' : x.edition.assignment≠.prohibited := by
    intro bad
    have bad' : (file x).clause=.prohibited := bad
    rw [bad'] at rcd
    have t' := empty _ _ _ _ rcd
    cases t'
  simp at m'
  subst r'
  have next : x.source.next=x.side.change.edge.next := congrArg Link.next k'
  have date : x.source.date=x.side.change.edge.stamp := congrArg Link.stamp k'
  unfold Assignee.beneficiary at who
  rw [side] at who
  exact ⟨v.trans (next.trans who),u,b.trans j,next,date,y',a',i,y,m⟩

end Dogma.Guarantee.Match.Title
