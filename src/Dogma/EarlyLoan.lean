import Dogma.EarlyReply
import Dogma.LoanHistory



set_option autoImplicit false
namespace Dogma.Early.Repayment
open Bilateral.History

def book (b : DealFile) (f : Tender.File) (e : Item Tender.Message) : History :=
  ⟨b,f.prior,⟨e.uid,e.deal,e.time,f.proposed.what⟩,e.time⟩

def separate (b : DealFile) (f : Tender.File) :=
  b.issue.time.earlier f.proposed.time && b.issue.uid != f.proposed.uid &&
    b.terms.all (fun a => a.uid != f.proposed.uid)

def closing (b : DealFile) (f : Tender.File) (t : Moment) (e : Item Tender.Message) :=
  if separate b f && f.context.interestFreeLoan && e.what.choice==.accepted then
    (Tender.reply f t e).bind fun _ =>
      (inspect .exactAmount (book b f e)).filter (fun a => a.base==f.context.claim)
  else none

theorem accepted (b f t e z) : closing b f t e=some z ↔
    separate b f=true ∧ f.context.interestFreeLoan=true ∧ e.what.choice=.accepted ∧
    (∃ n,Tender.reply f t e=some n) ∧
    Linked .exactAmount (book b f e) z ∧ z.base=f.context.claim := by
  have same : (inspect .exactAmount (book b f e)).filter (fun a => a.base==f.context.claim)=some z ↔
      Linked .exactAmount (book b f e) z ∧ z.base=f.context.claim := by
    rw [← inspect_iff]
    cases inspect .exactAmount (book b f e) <;> simp [Option.filter]
    exact ⟨fun ⟨k,w⟩ => ⟨w,w ▸ k⟩,fun ⟨w,k⟩ => ⟨w.symm ▸ k,w⟩⟩
  unfold closing
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [h.1.1,h.1.2,h.2,Option.bind_eq_some,same]
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    apply iff_of_false (by simp)
    exact fun u => h ⟨⟨u.1,u.2.1⟩,u.2.2.1⟩

private theorem before (b : Bond) (xs : List (Item Delivery)) (e : Item Delivery)
    (h : Trace.Admissible (xs++[e])) (r : Moment) (g : e.time.earlier r=true) :
    volume b e.time xs=volume b r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ _ k m =>
      have p := (Moment.before_iff ..).mpr (m e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).2
      have v := Moment.trans p g
      simp [volume,Moment.through,p,v,ih k]

theorem capital (b f t e z n) (ok : closing b f t e=some z)
    (p : Tender.reply f t e=some n) :
    z.after.openAmount=n ∧ n+f.proposed.what.units=z.prior.openAmount ∧
    z.after.credited=z.prior.credited+f.proposed.what.units ∧
    b.issue.time.earlier f.proposed.time=true ∧ e.time.earlier f.terms.start=true := by
  obtain ⟨j,_,u,_,l,w⟩ := (accepted ..).mp ok
  have g := (inspect_iff ..).mpr l
  obtain ⟨a,d,_,_⟩ := reduced _ _ _ g
  obtain ⟨_,_,_,_,_,_,m,r,_,_,_,x,y⟩ := (Tender.checked ..).mp p
  have ord := ((Tender.permitted ..).mp x).2.2.2.1
  have eq := before f.context.claim f.prior f.proposed ord e.time m
  have old := l.2.2.1
  rw [← balance_iff,w] at old
  simp only [Tender.rest,u,if_true,eq] at y
  have k : n+f.proposed.what.units=z.prior.openAmount := by
    rw [← old]
    exact y
  change z.after.openAmount+f.proposed.what.units=z.prior.openAmount at a
  exact ⟨Nat.add_right_cancel (a.trans k.symm),k,d,((Bool.and_eq_true ..).mp
    ((Bool.and_eq_true ..).mp j).1).1,r⟩
end Dogma.Early.Repayment
