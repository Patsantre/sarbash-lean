import Dogma.SecondaryReviewChecks
import Dogma.InboxOnlyCases
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)







def issued (i : Integrated.Request) (z : Integrated.Report) (m : Model.Recourse)
    (e : Life.Event) :=
  marks i.input.story.rules e == [m] &&
    (authorize z.answer.principal i.input.evidence i.input.story.rules e).toOption.isSome

def own (i : Integrated.Request) (z : Integrated.Report) (q : Question)
    (xs : List Cell) (m : Model.Recourse) :=
  m.source == q.discharge && m.path == Path.refund &&
  xs.all (fun x => x.history.e.claim.source != m.source) &&
  (returns i.input).any (issued i z m)

def PersonalReturn (i : Integrated.Request) (z : Integrated.Report) (q : Question)
    (xs : List Cell) (m : Model.Recourse) :=
  m.source = q.discharge ∧ m.path = .refund ∧
  (∀ x ∈ xs, x.history.e.claim.source ≠ m.source) ∧
  ∃ e ∈ returns i.input, marks i.input.story.rules e = [m] ∧
    ∃ r, authorize z.answer.principal i.input.evidence i.input.story.rules e = .ok r

theorem own_iff (i z q xs m) : own i z q xs m = true ↔ PersonalReturn i z q xs m := by
  have val (a : Except Revision.Fault Revision.Payment) :
      a.toOption.isSome = true ↔ ∃ r, a = .ok r := by
    cases a <;> simp [Except.toOption]
  simp only [own,PersonalReturn,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,
    List.any_eq_true,issued,val,and_assoc]

variable {v : Reading} {i : Integrated.Request} {s : Packet} {q : Question}
    {f : Frame} {l : Pair.Letter} {xs : List Cell} {m : Model.Recourse}

theorem authorized (h : Ready v i s q f) (r : PersonalReturn i f.book q xs m) :
    let d := f.instruction.duty
    let a := f.book.answer.principal
    ∃ k n e c, e ∈ returns i.input ∧ e.id = m.payment ∧
      d.paid.fact = .paid d.debtor a.book.terms.creditor d.debtor k ∧
      before d.paid e = true ∧ e.fact = .paid c.debtor c.holder d.debtor n ∧
      candidate a q.discharge .refund = .ok c ∧
      i.input.evidence.status d.paid .refund = .supported := by
  intro d a
  obtain ⟨eq,mode,_,e,y,u,p,g⟩ := r
  obtain ⟨m',line,c,w,x,b,amount,n,mark,fact,k,t,r0,cl,status,_⟩ := DerivedReturn.details g
  have mm := List.cons.inj (u.symm.trans mark) |>.1
  subst m'
  have id : e.id = m.payment := by
    have z : m ∈ marks i.input.story.rules e := by simp [u]
    exact ((beq_iff_eq ..).mp (List.mem_filter.mp z).2).symm
  have self := h.2.2.1.1
  obtain ⟨contract,src,payer,total,_,orig,act,_,_,_,ds⟩ := self
  rw [eq] at k
  rw [orig] at k
  cases Option.some.inj k
  rw [act] at r0
  cases r0
  rw [mode] at status
  rw [eq,mode] at cl
  dsimp only [d]
  rw [ds]
  exact ⟨_,n,e,c,y,id,act,t,fact,cl,status⟩

theorem uniqueMark (r : PersonalReturn i f.book q xs m) :
    i.input.story.rules.reimbursements.filter (fun a => a.payment == m.payment) = [m] := by
  obtain ⟨_,_,_,e,_,h,_⟩ := r
  have z : m ∈ marks i.input.story.rules e := by simp [h]
  rw [show m.payment=e.id from (beq_iff_eq ..).mp (List.mem_filter.mp z).2]
  exact h

theorem distinct (h : Ready v i s q f) (a : PathOK v s q f.book l xs)
    (r : PersonalReturn i f.book q xs m)
    (x : Cell) (u : x ∈ xs) (n : Model.Recourse) (y : n ∈ x.history.actual.payments) :
    m.payment ≠ n.payment ∧ m.source ≠ n.source := by
  obtain ⟨_,_,_,_,_,all⟩ := source _ _ _ _ _ _ a
  obtain ⟨_,_,w⟩ := all x u
  have k := actual h.2.1 w n y
  have diff : m.source ≠ n.source := by rw [k.1];exact Ne.symm (r.2.2.1 x u)
  refine ⟨fun same => ?_,diff⟩
  have j := uniqueMark (f:=f) r
  rw [same,k.2.2] at j
  exact diff (congrArg Model.Recourse.source (List.cons.inj j).1.symm)

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
