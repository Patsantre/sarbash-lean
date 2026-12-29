import Dogma.InterestLateLoss



set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Overdue.Period.Damage.Entitlement.Record.Later.Revision

def window (c : Case) :=
  {c with book:={c.book with payments:=c.book.payments.filter fun e => e.time.through c.asOf}}

def update (d : Document) (k : Key) (known dated : Moment) (n : Nat) :=
  let p := d.finding.proof
  let f := {d.finding with key:=k,date:=dated,proof:={p with known:=known,loss:={p.loss with units:=n}}}
  {d with finding:=f}

structure Amendment where
  previous : Key
  next : Document
  deriving Repr, DecidableEq

def follows (d : Document) (a : Amendment) :=
  let q := a.next.finding
  a.previous==d.finding.key && d.finding.date.earlier q.date &&
    d.finding.proof.known.through q.proof.known &&
    a.next==update d q.key q.proof.known q.date q.proof.loss.units

def Linked (d : Document) (a : Amendment) :=
  let q := a.next.finding
  a.previous=d.finding.key ∧ d.finding.date.earlier q.date=true ∧
    d.finding.proof.known.through q.proof.known=true ∧
    a.next=update d q.key q.proof.known q.date q.proof.loss.units

theorem follows_iff (d a) : follows d a=true ↔ Linked d a := by
  simp [follows,Linked,and_assoc]

def validPaper (c : Case) (d : Document) :=
  matchesCase c d && applies (current c) d.finding.proof d.finding

def climb (c : Case) (d : Document) : List Amendment → Option Document
  | [] => some d
  | a::xs => if follows d a && validPaper c a.next then climb c a.next xs else none

inductive Chain (c : Case) : Document → List Amendment → Document → Prop where
  | keep (d) : Chain c d [] d
  | step {d a xs f} : Linked d a → matchesCase c a.next=true →
      Checked c a.next.finding.proof a.next.finding →
      Chain c a.next xs f → Chain c d (a::xs) f

theorem history (c d xs f) : climb c d xs=some f ↔ Chain c d xs f := by
  induction xs generalizing d with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .keep _
    · intro h;cases h;rfl
  | cons a xs ih =>
    rw [climb,Defects.if_result,ih,Bool.and_eq_true,follows_iff,validPaper,
        Bool.and_eq_true,sameProof]
    constructor
    · rintro ⟨⟨p,r,s⟩,v⟩
      exact .step p r s v
    intro h
    cases h with
    | step k y i z => exact ⟨⟨k,y,i⟩,z⟩

theorem fixed (c d xs f) (h : Chain c d xs f) :
    f=update d f.finding.key f.finding.proof.known f.finding.date f.finding.proof.loss.units := by
  induction h with
  | keep d => rfl
  | @step d a _ f l _ _ _ ih =>
    have e := l.2.2.2
    exact ih.trans (by rw [e]; rfl)

def note (d : Document) : Item Unit :=
  ⟨d.finding.key,d.finding.proof.loss.deal,d.finding.date,()⟩

def visible (c : Case) (xs : List Amendment) :=
  xs.filter fun a => a.next.finding.date.through c.asOf

def documents (d : Document) (xs : List Amendment) := note d :: xs.map fun a => note a.next

def finalPaper (c : Case) (d : Document) (xs : List Amendment) :=
  let ys := visible c xs
  if Trace.ordered (documents d ys) && validPaper (window c) d then climb (window c) d ys else none

theorem selected (c d xs f) : finalPaper c d xs=some f ↔
    Trace.Admissible (documents d (visible c xs)) ∧ matchesCase (window c) d=true ∧
    Checked (window c) d.finding.proof d.finding ∧ Chain (window c) d (visible c xs) f := by
  simp only [finalPaper,Defects.if_result,Bool.and_eq_true,Trace.ordered_iff,
    validPaper,sameProof,history,and_assoc]

end Dogma.Overdue.Period.Damage.Entitlement.Record.Later.Revision
