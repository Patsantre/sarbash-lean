import Dogma.GuaranteeTimeline
import Dogma.GuaranteeAll
import Dogma.GuaranteeOriginal
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Guarantee.Assignee
open Guarantee.Call Guarantee.Review Guarantee.Ledger
open Match (MainEntry SideEntry)
open Obligations.IndependentGuarantee (AssignmentClause)

structure Edition where
  document : Intake.Dispatch

def Edition.assignment (d : Edition) : AssignmentClause := (Intake.original d.document).assignment



structure File where
  issued : Undertaking
  clause : AssignmentClause
  primary : List MainEntry
  secondary : List SideEntry
  provided : Option Edition

def untilSent (c : File) (f : Request) :=
  c.primary.filter fun x => x.change.edge.stamp.through (point f.main.sent)
def untilPaid (c : File) (e : Item Payment) :=
  c.secondary.filter fun x => x.change.edge.stamp.through e.time

def owner (p : Person) : List SideEntry → Person
  | [] => p
  | y::ys => owner y.change.edge.next ys

theorem last (p xs q) : owner p xs=q ↔
    (xs=[] ∧ p=q) ∨ ∃ ys y, xs=ys++[y] ∧ y.change.edge.next=q := by
  induction xs generalizing p with
  | nil =>
    constructor
    · exact fun h => .inl ⟨rfl,h⟩
    rintro (⟨_,h⟩|⟨ys,_,h,_⟩)
    · exact h
    have k := congrArg List.length h
    simp at k
  | cons x xs ih =>
    rw [owner,ih]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨ys,y,rfl,e⟩)
      · exact .inr ⟨[],x,rfl,rfl⟩
      exact .inr ⟨x::ys,y,rfl,e⟩
    rintro (⟨e,_⟩|⟨ys,y,e,g⟩)
    · contradiction
    cases ys with
    | nil => cases e;exact .inl ⟨rfl,g⟩
    | cons a ys => cases e;exact .inr ⟨ys,y,rfl,g⟩

def continuing (c : File) (f : Request) (e : Item Payment) :=
  Match.recorded c.issued (point f.main.sent) c.clause (untilSent c f) (untilPaid c e) &&
    (untilPaid c e).all (fun y => y.change.edge.stamp.earlier (point f.main.sent))

theorem prior (c f e) : continuing c f e=true ↔
    Match.recorded c.issued (point f.main.sent) c.clause (untilSent c f) (untilPaid c e)=true ∧
    ∀ y ∈ c.secondary, y.change.edge.stamp.through e.time=true →
      y.change.edge.stamp.earlier (point f.main.sent)=true := by
  simp [continuing,List.all_eq_true,untilPaid,List.mem_filter,and_imp]



def authentic (c : File) (x : Inquiry) (f : Request) (e : Item Payment) :=
  c.provided.any fun d => d.assignment==c.clause && d.document.since==x.since &&
    Intake.applicable d.document c.issued x.terms (point f.main.sent) &&
    (untilPaid c e).all (fun y => (point d.document.step.atTime).through y.change.edge.stamp)

theorem authentic_iff (c x f e) : authentic c x f e=true ↔
    ∃ d, c.provided=some d ∧ d.assignment=c.clause ∧ d.document.since=x.since ∧
      d.document.text=c.issued ∧ d.document.filing=x.terms ∧
      Intake.Left d.document (point f.main.sent) ∧
      Intake.openWindow (some (Intake.inspect (Intake.original d.document)
        (Intake.chronology d.document silent (point f.main.sent)) (point f.main.sent)))=true ∧
      ∀ y ∈ untilPaid c e, (point d.document.step.atTime).through y.change.edge.stamp=true := by
  cases h : c.provided <;>
    simp [authentic,h,Option.any,Intake.effective,List.all_eq_true,and_assoc]

def beneficiary (c : File) (e : Item Payment) :=
  owner c.issued.parties.named (untilPaid c e)



def current (c : File) (x : Inquiry) (e : Item Payment) :=
  {x with base:={c.issued with parties:={c.issued.parties with named:=beneficiary c e}}}

theorem terms (c x e) :
    let g := (current c x e).base
    g.id=c.issued.id ∧ g.secured=c.issued.secured ∧ g.object=c.issued.object ∧
    g.quantity=c.issued.quantity ∧ g.issued=c.issued.issued ∧ g.last=c.issued.last ∧
    g.trigger=c.issued.trigger ∧ g.parties.guarantor=c.issued.parties.guarantor ∧
    g.parties.principal=c.issued.parties.principal := by
  repeat' first | apply And.intro | rfl

def settle (c : File) (x : Inquiry) (f : Request) (e : Item Payment) (t : Moment) :=
  if x.base=c.issued ∧ continuing c f e=true ∧ authentic c x f e=true then
    (Unified.withInspection (current c x e) f e t).map (fun p => (beneficiary c e,p))
  else none

theorem settled_iff (c x f e t p z) : settle c x f e t=some (p,z) ↔
    x.base=c.issued ∧ continuing c f e=true ∧ authentic c x f e=true ∧ beneficiary c e=p ∧
    Unified.fullFile (current c x e) f=true ∧ Unified.Conditions (current c x e) f e t ∧
    z=(x.payable-e.what.units,f.requested-e.what.units,e.what.units) := by
  unfold settle
  split
  · next h => simp [h.1,h.2.1,h.2.2,Option.map_eq_some',Unified.inspection_iff,current,and_comm,and_assoc,and_left_comm]
  · next h => exact iff_of_false (by intro g;cases g) (fun g => h ⟨g.1,g.2.1,g.2.2.1⟩)

theorem rightParty (c x f e t p z) (h : settle c x f e t=some (p,z)) :
    f.main.fromParty=p ∧ e.what.beneficiary=p ∧ e.what.received=true ∧
    f.main.guarantee=c.issued.id ∧ e.deal=c.issued.id ∧
    e.what.guarantor=c.issued.parties.guarantor ∧
    (∃ u, arrived f=some u ∧ (point u).earlier e.time=true) := by
  obtain ⟨_,_,_,rfl,_,w,_⟩ := (settled_iff ..).mp h
  obtain ⟨_,_,k,_,_,_,_,_,_,a,b,j,_,g,_,_,_,_,_,_,u⟩ := w.1
  have f' := (form_iff ..).mp k
  exact ⟨f'.2.1,j,g,f'.1,a,b,u⟩

theorem original (c x f e t p z) (h : settle c x f e t=some (p,z)) :
    (untilPaid c e=[] ∧ c.issued.parties.named=p) ∨
    ∃ ys y, untilPaid c e=ys++[y] ∧ y.change.edge.next=p := by
  exact (last ..).mp ((settled_iff ..).mp h).2.2.2.1

theorem provenEdition (c x f e t p z) (h : settle c x f e t=some (p,z)) :
    ∃ d, c.provided=some d ∧ d.assignment=c.clause ∧ d.document.since=x.since ∧ d.document.text=x.base ∧
      d.document.filing=x.terms ∧ Intake.Left d.document (point f.main.sent) ∧
      ∀ y ∈ untilPaid c e, (point d.document.step.atTime).through y.change.edge.stamp=true := by
  obtain ⟨a,_,j,_⟩ := (settled_iff ..).mp h
  obtain ⟨d,r,u,i,w,b,g,_,k⟩ := (authentic_iff ..).mp j
  exact ⟨d,r,u,i,w.trans a.symm,b,g,k⟩

end Dogma.Guarantee.Assignee
