import Dogma.AssumptionJoint
import Dogma.Takeover



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Internal
open Compare.D

def born : Moment := ⟨1,1⟩
def joined : Moment := ⟨2,2⟩
def paid : Moment := ⟨3,3⟩

structure Record where
  text : Text
  signed : List Signature
  transfer : Life.Event

def face (x : Record) := x.text.subject.units
def amount (x : Record) : Nat :=
  match x.transfer.fact with
  | .paid _ _ _ n => n
  | _ => 0

def parties (a : Text) :=
  a.ref.debt==7 && a.ref.creditor==1 && a.ref.original==2 && a.ref.incoming==3 &&
  a.clause==.ordinary && a.delay.isNone && a.subject.object==.money 1

def proper (x : Record) :=
  parties x.text && x.signed.all (fun y => born.through y.time) &&
  effective .originalParties x.text x.signed paid==some joined &&
  x.transfer==outlay (amount x) && decide (0<amount x) && decide (amount x≤face x)

def Valid (x : Record) :=
  let a := x.text
  a.ref.debt=7 ∧ a.ref.creditor=1 ∧ a.ref.original=2 ∧ a.ref.incoming=3 ∧
  a.clause=.ordinary ∧ a.delay=none ∧ a.subject.object=.money 1 ∧
  (∀ y∈x.signed,born.through y.time=true) ∧
  Made .originalParties a x.signed paid joined ∧ x.transfer=outlay (amount x) ∧
  0<amount x ∧ amount x≤face x

theorem actual (x) : proper x=true ↔ Valid x := by
  cases e : x.text.delay <;> simp [proper,parties,Valid,e,List.all_eq_true,made,and_assoc]

theorem entered (x : Record) (h : Valid x) :
    x.text.subject.key=7 ∧ x.text.subject.debtor=2 ∧ x.text.subject.creditor=1 ∧
    x.text.business.creditor=true ∧ x.text.business.original=true ∧
    x.transfer.fact=.paid 3 1 2 (amount x) ∧ x.transfer.id=3 ∧ x.transfer.debt=7 ∧
    x.transfer.day=paid.day ∧ x.transfer.order=paid.pos ∧
    (∀ k,k=1 ∨ k=3 → ∃ y∈x.signed,y.text=x.text ∧ y.time.through joined=true ∧ y.who=k) ∧
    Word.choose .context ⟨false,false,false⟩ .unresolved=some [.both] := by
  obtain ⟨debt,c,d,n,_,_,_,_,m,e,_⟩ := h
  obtain ⟨creditor,original,_,both,_⟩ := partiesAt _ _ _ _ _ m
  obtain ⟨b,_,f,g,_⟩ := m.1
  refine ⟨b.trans debt,g.trans d,f.trans c,creditor,original,
     congrArg Life.Event.fact e,congrArg Life.Event.id e,congrArg Life.Event.debt e,
     congrArg Life.Event.day e,congrArg Life.Event.order e,?_,rfl⟩
  intro k v
  exact both k (by rw [c,n];exact v)

def story (x : Record) : Life.Model.Input :=
  Life.VChecks.inp [opening,Compare.D.pact,x.transfer] 3 Life.VChecks.p (terms (face x))

theorem prior (x) (h : Valid x) :
    story x=caseN (face x) (amount x) ∧
    Life.Model.evaluate (story x)=.ok (nAnswer (face x) (amount x)) ∧
    (nBook (face x) (amount x)).remaining+amount x=face x ∧
    (nBook (face x) (amount x)).credited=amount x ∧
    (nBook (face x) (amount x)).excess=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e,hx,b⟩ := h
  have eq : story x=caseN (face x) (amount x) := by unfold story; rw [e]; rfl
  obtain ⟨_,r,z,v,_⟩ := nFigures (face x) (amount x)
  rw [eq,nSuccess _ _ hx,r,z,v,Nat.min_eq_right b]
  exact ⟨rfl,rfl,Nat.sub_add_cancel b,rfl,Nat.sub_eq_zero_of_le b⟩
end Dogma.Assumption.Takeover.Internal
