import Dogma.LinkedRefundTable
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
namespace Dogma.RefundDoubt.Other.Linked
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)



def reasons (i : Request) (f : Frame) :=
  (returns i.input).map fun e => (e,marks i.input.story.rules e,
    authorize f.book.answer.principal i.input.evidence i.input.story.rules e)

theorem reason_iff (i f e ms a) : (e,ms,a) ∈ reasons i f ↔
    e ∈ returns i.input ∧ marks i.input.story.rules e = ms ∧
    authorize f.book.answer.principal i.input.evidence i.input.story.rules e = a := by
  simp [reasons,List.mem_map,and_assoc]
  constructor
  · rintro ⟨k,b,rfl,h⟩
    exact ⟨b,h⟩
  rintro ⟨b,h⟩
  exact ⟨_,b,rfl,h⟩



def inspect (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) :=
  let r := report mode v i s q
  (r,r.sheet.map (fun f => (reasons i f,reasons (NoticeLog.complete i s q) f)))

theorem explanations {mode v i s q z} (h : fromList mode v i s q = some z) :
    let k := NoticeLog.complete i s q
    let w := inspect mode v i s q
    ∃ c, Proven mode v k s q c ∧ table s q c = z ∧
      w.1.first=Integrated.evaluate i strict ∧ w.1.reviewed=some (Integrated.evaluate k strict) ∧
      w.1.sheet=some c.sheet ∧ w.2=some (reasons i c.sheet,reasons k c.sheet) := by
  have a := ((list_iff ..).mp h).1
  obtain ⟨c,u,b⟩ := existsCase h
  have t := (frame_iff ..).mpr u.ready
  exact ⟨c,u,b,rfl,by simp [inspect,report,NoticeLog.admits_iff,a],by
    simp [inspect,report,NoticeLog.admits_iff,a,t],by simp [inspect,report,NoticeLog.admits_iff,a,t]⟩

theorem separateReasons {i f q xs m s} (h : Sibling i f q xs m) (r : Ready .separate i s q f) :
    ∃ j w, ∃ e : Life.Event, m.payment=e.id ∧ j≠e.id ∧
      f.stamp = .conditional j w ∧ (w=.unknown ∨ w=.excluded) ∧
      (e,[m],.error (.condition w)) ∈ reasons i f ∧
      Model.Recourse.mk j m.source .refund ∈ f.book.answer.receipts ∧
      Integrated.evaluate i strict = .error (.history (.primary (.recovery j (.condition w)))) := by
  obtain ⟨e,mv,key,_,_,_,_,_,w,g,j,a,n,p,k⟩ := h
  have t : m.payment=e.id := by
    have hit : m ∈ marks i.input.story.rules e := by simp [key]
    exact (beq_iff_eq ..).mp (List.mem_filter.mp hit).2
  have u := r.2.1
  rw [a] at u
  exact ⟨j,w,e,t,t ▸ n,a,p,(reason_iff ..).mpr ⟨mv,key,g⟩,k,u.2.1⟩

end Dogma.RefundDoubt.Other.Linked
