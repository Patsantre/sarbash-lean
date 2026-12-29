import Dogma.TwoReturnsReview
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)





abbrev Entry := Life.Ledger.Line

def personal (d : Dossier) (l : Entry) :=
  l.event.debt == d.terms.debt &&
  l.event.fact == .paid d.terms.original d.terms.creditor d.terms.original l.amount &&
  decide (0 < l.excess)

def lots (d : Dossier) (z : Integrated.Report) :=
  z.answer.principal.book.entries.filter (personal d)

def Source (d : Dossier) (z : Integrated.Report) (l : Entry) :=
  l ∈ z.answer.principal.book.entries ∧ l.event.debt=d.terms.debt ∧
  l.event.fact=.paid d.terms.original d.terms.creditor d.terms.original l.amount ∧
  0 < l.received - l.prior

theorem lots_iff (d z l) : l ∈ lots d z ↔ Source d z l := by
  simp only [lots,Source,List.mem_filter,personal,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,Life.Ledger.Line.excess,and_assoc]

def ids (d : Dossier) (z : Integrated.Report) := (lots d z).map fun l => l.event.id

theorem listed_iff (d z j) : j ∈ ids d z ↔ ∃ l, Source d z l ∧ l.event.id=j := by
  simp only [ids,List.mem_map,lots_iff]



def original (d : Dossier) (z : Integrated.Report) (w : Version) (l : Entry) :=
  let j := l.event.id
  decide (l.event ∈ d.events) &&
  decide ((journal d).filter (fun e => e.id==j)=[l.event]) &&
  ((z.answer.principal.book.entries.filter fun x => x.event.id==j).length == 1) &&
  l.received == l.amount && l.excess == capacity z.answer.principal j &&
  (table d w).items.all (fun x => x.event.source != j) &&
  w.plan.course.all (fun a => Series.origin a != j) &&
  d.prior.payouts.all (fun r => r.source != j) &&
  d.book.rows.all (fun r => r.wire.source != j)

def Original (d : Dossier) (z : Integrated.Report) (w : Version) (l : Entry) :=
  let j := l.event.id
  l.event ∈ d.events ∧ (journal d).filter (fun e => e.id==j)=[l.event] ∧
  (z.answer.principal.book.entries.filter fun x => x.event.id==j).length=1 ∧ l.received=l.amount ∧
  l.excess=capacity z.answer.principal j ∧
  (∀ x ∈ (table d w).items, x.event.source≠j) ∧
  (∀ a ∈ w.plan.course, Series.origin a≠j) ∧
  (∀ r ∈ d.prior.payouts, r.source≠j) ∧ ∀ r ∈ d.book.rows, r.wire.source≠j

theorem original_iff (d z w l) : original d z w l=true ↔ Original d z w l := by
  simp only [original,Original,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne,and_assoc]



theorem sameLine {d z w l} (u : Source d z l) (k : Original d z w l) :
    z.answer.principal.book.lookup l.event.id=some l := by
  let p := fun x : Entry => x.event.id==l.event.id
  have len := k.2.2.1
  have m : l ∈ z.answer.principal.book.entries.filter p :=
    List.mem_filter.mpr ⟨u.1,by simp [p]⟩
  change (z.answer.principal.book.entries.filter p).length=1 at len
  unfold Book.lookup
  change z.answer.principal.book.entries.find? p=some l
  generalize z.answer.principal.book.entries=xs at m len ⊢
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases e : p x with
    | false =>
      simp only [List.find?_cons,List.filter_cons,e,Bool.false_eq_true,if_false] at m len ⊢
      exact ih m len
    | true =>
      simp only [List.filter_cons,e,if_true,List.length_cons,Nat.succ.injEq] at len
      have q : xs.filter p=[] := List.eq_nil_of_length_eq_zero len
      simp [List.filter_cons,e,q] at m
      rw [List.find?_cons,e,m]



def stamped (d : Dossier) (m : Model.Recourse) (e : Life.Event) :=
  e.id==m.payment && e.debt==d.terms.debt &&
  e.fact==.paid d.terms.creditor d.terms.original d.terms.original (DerivedReturn.amount e) &&
  decide (0 < DerivedReturn.amount e) && (atEvent e).through d.packet.asOf &&
  decide ((journal d).filter (fun u => u.id==e.id)=[e]) &&
  decide ((returns (main d).input).filter (fun u => u.id==e.id)=[e])

def Stamped (d : Dossier) (m : Model.Recourse) (e : Life.Event) :=
  e.id=m.payment ∧ e.debt=d.terms.debt ∧
  e.fact=.paid d.terms.creditor d.terms.original d.terms.original (DerivedReturn.amount e) ∧
  0 < DerivedReturn.amount e ∧ (atEvent e).through d.packet.asOf=true ∧
  (journal d).filter (fun u => u.id==e.id)=[e] ∧
  (returns (main d).input).filter (fun u => u.id==e.id)=[e]

theorem stamped_iff (d m e) : stamped d m e=true ↔ Stamped d m e := by
  simp only [stamped,Stamped,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]

def toDebtor (d : Dossier) (e : Life.Event) :=
  match e.fact with
  | .paid a b _ _ => a==d.terms.creditor && b==d.terms.original
  | _ => false

def chronology (d : Dossier) :=
  (journal d).map fun e => (⟨e.id,e.debt,atEvent e,e.fact⟩ : Dogma.Item Fact)



def inventory (d : Dossier) (z : Integrated.Report) (w : Version) :=
  Trace.ordered (chronology d) &&
  distinct Integrated.Document.key d.prior.documents &&
  (d.prior.documents.all fun p =>
    (journal d).all fun e => e.id != p.key && atEvent e != stampOf p) &&
  distinct (fun j => j) (ids d z) &&
  (lots d z).all (original d z w) &&
  (d.events.all fun e => !toDebtor d e || (priorMarks d).any fun m => m.payment==e.id) &&
  (priorMarks d).all fun m =>
    decide (m.source ∈ ids d z) && d.events.any (stamped d m) &&
    (d.prior.payouts.all fun r => r.id != m.payment) &&
    (d.book.rows.all fun r => r.wire.id != m.payment)

def Inventory (d : Dossier) (z : Integrated.Report) (w : Version) :=
  Trace.Admissible (chronology d) ∧
  Unique Integrated.Document.key d.prior.documents ∧
  (∀ p ∈ d.prior.documents, ∀ e ∈ journal d, e.id≠p.key ∧ atEvent e≠stampOf p) ∧
  Unique (fun j => j) (ids d z) ∧
  (∀ l, Source d z l → Original d z w l) ∧
  (∀ e ∈ d.events, toDebtor d e=true → ∃ m ∈ priorMarks d, m.payment=e.id) ∧
  ∀ m ∈ priorMarks d, m.source ∈ ids d z ∧ (∃ e ∈ d.events, Stamped d m e) ∧
    (∀ r ∈ d.prior.payouts, r.id≠m.payment) ∧ ∀ r ∈ d.book.rows, r.wire.id≠m.payment

theorem inventory_iff (d z w) : inventory d z w=true ↔ Inventory d z w := by
  have imp (b c : Bool) : (!b || c)=true ↔ (b=true → c=true) := by cases b <;> simp
  simp only [inventory,Inventory,Trace.ordered_iff,ReimbursementCost.distinct_iff,
    List.all_eq_true,List.any_eq_true,imp,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,original_iff,stamped_iff,lots_iff,and_assoc]



def authorizeAll (d : Dossier) (z : Integrated.Report) :=
  (priorMarks d).all fun m =>
    Separate.own (main d) z {d.question with discharge:=m.source} [] m

def Authorized (d : Dossier) (z : Integrated.Report) :=
  ∀ m ∈ priorMarks d, m.path=.refund ∧
    ∃ e ∈ returns (main d).input, marks (main d).input.story.rules e=[m] ∧
      ∃ r, authorize z.answer.principal (main d).input.evidence (main d).input.story.rules e=.ok r

theorem authorizeAll_iff (d z) : authorizeAll d z=true ↔ Authorized d z := by
  simp [authorizeAll,Authorized,List.all_eq_true,Separate.own_iff,Separate.PersonalReturn]

def SingleOrigin (d : Dossier) := ∀ m ∈ priorMarks d, m.source=d.question.discharge

theorem commonMarks {d z w} (h : Inventory d z w) :
    (∀ m ∈ priorMarks d, TwoReturns.Apart d z w m) ↔ SingleOrigin d ∧ Authorized d z := by
  constructor
  · intro a
    exact ⟨fun m i => (a m i).1.1,fun m i => ⟨(a m i).1.2.1,(a m i).1.2.2.2⟩⟩
  · rintro ⟨one,all⟩ m i
    obtain ⟨key,_,p,r⟩ := h.2.2.2.2.2.2 m i
    obtain ⟨l,u,e⟩ := (listed_iff ..).mp key
    obtain ⟨_,_,_,_,_,a,b,c,f⟩ := h.2.2.2.2.1 l u
    rw [e] at a b c f
    exact ⟨⟨one m i,(all m i).1,by simp,(all m i).2⟩,a,b,
      fun x v => ⟨c x v,p x v⟩,fun x v => ⟨f x v,r x v⟩⟩

end Dogma.Repeat.ReturnBeforeExpense.SurplusMap
