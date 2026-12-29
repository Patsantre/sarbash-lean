import Dogma.JoinedPayment
set_option autoImplicit false
namespace Dogma.Joined


inductive Text where | could | list | words
  deriving Repr, DecidableEq

def Text.atCut : Text → Offset.Cut.View
  | .could => .realBefore
  | .list => .list321
  | .words => .words322

inductive Allocation where | free | covered
  deriving Repr, DecidableEq

structure Plan where
  basis : Text
  toward : Allocation
  noBar : Bool
  deriving Repr, DecidableEq

namespace Events
open Offset

def opposing (f : Events) (p : Plan) : Claim :=
  let x := f.other
  {b:=⟨x.key,x.deal,2,.agreement,x.obligor,x.owner,.doAct,.money x.currency,x.amount⟩,
   term:=x.term,bars:=if p.noBar then [] else [.agreement]}

def contest (f : Events) (p : Plan) : Triangle.File :=
  {price:=⟨f.initial,none,f.conveyance,true⟩,counter:=f.opposing p,basis:=f.other.basis,
   arose:=f.other.arises,freeBefore:=p.noBar,mail:=⟨f.box,true,true⟩}



def residual (f : Events) :=
  {f.right with acquired:=(Cession.Mail.consume f.box f.balance f.cash).current}
theorem presentBy (f : Events) (p : Plan) (t : Moment) (past : f.sale.date.through t=true) :
    (Triangle.knownBy (f.contest p).price).through t=true := by
  have k : (Triangle.knownBy (f.contest p).price).through f.sale.date=true :=
    (Triangle.known _).2.1
  simp only [Moment.through_iff] at k past ⊢
  omega

def testAt (f : Events) := f.letter.what.received.getD f.letter.time
def proposed (f : Events) (p : Plan) :=
  Triangle.proposed (f.contest p) f.testAt 0 f.other.amount

theorem residual_face (f : Events) :
    f.residual.acquired.b.units+f.paid=f.principal.amount ∧
    f.residual.acquired.b.creditor=f.sale.buyer ∧
    f.residual.acquired.b.debtor=f.principal.debtor ∧
    f.residual.acquired.b.key=f.principal.key ∧
    f.residual.acquired.terms.due=f.principal.due := by
  exact ⟨f.bounds.2.2.1,rfl,rfl,rfl,rfl⟩

def passes (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  Triangle.permit {view:=p.basis.atCut} (f.contest p) f.residual s t == .yes

def Timing (f : Events) (p : Plan) (t : Moment) :=
  let a := Triangle.proof (f.contest p)
  Cut.ordered a=true ∧ Cut.current a t=true ∧
  Cut.Prior f.other.term f.sale.arrived ∧ Cut.Origin p.basis.atCut a f.sale.arrived

def Qualified (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  Triangle.Links (f.contest p) f.residual s ∧ s.what.received=some t ∧
  Timing f p t ∧ Hearing.Test {} (Triangle.original (f.contest p) f.residual s) t true

theorem testimony (d : Hearing.File) (t : Moment) (h : d.availableRight=.yes) :
    Hearing.verdict {} d t=.yes ↔ Hearing.Test {} d t true := by
  simp only [Hearing.verdict,h,←Hearing.threshold_iff]
  change Evidence.conclude [true] (Hearing.threshold {} d t) = .yes ↔ _
  rw [Evidence.certain_iff]
  simp

theorem alreadyDue (f : Events) (h : f.Admissible) (p : Plan) (t : Moment)
    (v : Cut.Reading) :
    Triangle.timing v (f.contest p) (.received f.sale.arrived) t =
      Cut.screen v (Triangle.proof (f.contest p)) (.received f.sale.arrived) t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,date,_⟩ := h.1
  have earlier : (f.contest p).price.initial.terms.due.earlier f.sale.arrived=true := date
  have fits : Triangle.fitsDate (f.contest p)=true := by
    simp [Triangle.fitsDate,Triangle.byThen,contest,Moment.through]
  simp [Triangle.timing,Triangle.priorRoom,earlier,fits]

theorem passes_iff (f : Events) (h : f.Admissible) (p : Plan) (s : Item Statement) (t : Moment)
    (past : f.sale.arrived.through t=true) :
    f.passes p s t=true ↔ f.Qualified p s t := by
  have k : Cut.boundary (f.contest p).mail (f.contest p).price.event.move t=
      .received f.sale.arrived := (f.documents h t past).2.2
  have u : (Triangle.proof (f.contest p)).term=f.other.term := rfl
  simp only [passes,beq_iff_eq,Triangle.permit_iff,Triangle.Conditions,k,alreadyDue f h p t,Cut.pass,
    Qualified,Timing,testimony _ _ (show (Triangle.original (f.contest p) f.residual s).availableRight
      =.yes by rfl),u,Cut.State.received.injEq,exists_eq_left,past]
  simp [past]

theorem testDate (f : Events) (h : f.Admissible) :
    f.sale.arrived.through f.testAt=true := by
  have p := h.1.2.2.1
  cases k : f.letter.what.received with
  | none => simp [testAt,k,Moment.through,p]
  | some t =>
    have z := (Trace.ordered_iff f.history).mpr h.1.1
    have v : f.letter.time.earlier t=true := by
      simp only [history,k,List.append_assoc,List.cons_append,List.nil_append] at z
      have tail {α : Type} (xs ys : List (Item α)) (a : Trace.ordered (xs++ys)=true) :
          Trace.ordered ys=true := by
        induction xs with
        | nil => exact a
        | cons x xs ih =>
          rw [List.cons_append,Trace.ordered,Bool.and_eq_true] at a
          exact ih a.2
      rw [Trace.ordered,Bool.and_eq_true] at z
      have y := tail _ _ z.2
      simp only [Trace.ordered,List.all_cons,Bool.and_eq_true] at y
      exact y.1.1.2
    have b := Moment.trans p v
    simp [testAt,k,Moment.through,b]

theorem identity (f : Events) (p : Plan) (s : Item Statement) (t : Moment)
    (ok : f.Qualified p s t) :
    f.other.owner=f.principal.debtor ∧ f.other.obligor=f.principal.lender ∧
    s.what.fromParty=f.principal.debtor ∧ s.what.toParty=f.sale.buyer ∧
    s.what.active=f.other.key ∧ s.what.passive=f.principal.key ∧
    s.deal=f.principal.deal ∧ s.what.received=some t ∧
    f.other.currency=f.principal.currency ∧ p.noBar=true := by
  obtain ⟨⟨a,b,c,d,_,_,e,g,i,_⟩,r,_,q⟩ := ok
  obtain ⟨_,_,_,_,_,eq,_,_,_,_,_,_,_,_,_,bars,_⟩ := q
  have cu : Object.money f.other.currency=Object.money f.principal.currency := eq
  have bar : (if p.noBar then ([] : List Stop) else [.agreement])=[] := bars
  cases k : p.noBar
  · simp [k] at bar
  · exact ⟨a,b,c,d,e,g,i,r,Object.money.inj cu,rfl⟩

theorem fixedTerm (f : Events) (p : Plan) (s : Item Statement) (t d : Moment)
    (ok : f.Qualified p s t) (term : f.other.term=.on d) :
    d.earlier f.sale.arrived=true := by
  have k := ok.2.2.1.2.2.1
  simpa [Cut.Prior,term] using k

end Events
end Dogma.Joined
