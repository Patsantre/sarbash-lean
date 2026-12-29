import Dogma.LinkedReasons
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
namespace Dogma.RefundDoubt.Other.Linked
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)




variable {mode : Mode} {v : Bases.Reading} {i : Request} {s : Packet} {q : Question}
  {f : Frame} {ys : List Rated} {xs : List Cell} {c : Case} {m : Model.Recourse}
  {z : List Position}

theorem keepMode {other : Mode} (h : Allowed mode v i s q f ys xs)
    (u : ∀ t ∈ f.book.answer.receipts, Opinion mode i s q ⟨f,ys,xs⟩ t →
      Opinion other i s q ⟨f,ys,xs⟩ t) : Allowed other v i s q f ys xs := by
  refine ⟨h.1,?_,?_⟩
  · rcases h.2.1 with a|a|⟨t,j,a⟩
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨t,j,u t j a⟩)
  · intro t j
    rcases h.2.2 t j with a|a|a|a
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl a))
    · exact .inr (.inr (.inr (u t j a)))

theorem ordinarySafe (h : fromList .ordinary v i s q = some z) :
    fromList .compareLiteral v i s q = some z := by
  obtain ⟨book,f,a,b,d,e,t⟩ := (list_iff ..).mp h
  refine (list_iff ..).mpr ⟨book,f,a,b,d,e,fun y j => ⟨(t y j).1,fun x p => ?_⟩⟩
  obtain ⟨w,k⟩ := (t y j).2 x p
  exact ⟨keepMode w (fun _ _ l => nomatch l.1),k⟩

theorem difference (h : fromList .compareLiteral v i s q = some z)
    (n : fromList .ordinary v i s q ≠ some z) :
    let k := NoticeLog.complete i s q
    ∃ c, Proven .compareLiteral v k s q c ∧ table s q c=z ∧
      ∃ t ∈ c.sheet.book.answer.receipts, Opinion .compareLiteral k s q c t := by
  obtain ⟨book,f,a,b,d,e,t⟩ := (list_iff ..).mp h
  apply Classical.byContradiction
  intro no
  apply n
  refine (list_iff ..).mpr ⟨book,f,a,b,d,e,fun y j => ⟨(t y j).1,fun x p => ?_⟩⟩
  obtain ⟨w,k⟩ := (t y j).2 x p
  refine ⟨keepMode w ?_,k⟩
  intro r hit op
  exact False.elim (no ⟨⟨f,y,x⟩,⟨a,b,j,d,w⟩,k,r,hit,op⟩)

theorem readingOnly (h : Proven mode v i s q c) (p : Opinion mode i s q c m) :
    mode = .compareLiteral ∧ q.plan.notice = ⟨.delivery,.literal⟩ ∧
    i.payouts=[] ∧ m.path=.repeatRegress ∧ m.source≠q.discharge ∧
    Integrated.evaluate i strict =
      .error (.history (.primary (.recovery m.payment (.condition .excluded)))) ∧
    Excluded i c.sheet m ∧ ∃ x ∈ c.costs, Used s q c m x ∧
      (∀ y ∈ group q c x, Entitled v s q c.mail y .repeatRegress) ∧
      (∀ a, position s q c x = a →
        a.source=m.source ∧ a.elected=some .repeatRegress ∧
          a.paid=x.history.actual.paid ∧ 0<a.paid ∧ a.paid + a.left=a.face ∧
          a.regress=true ∧ a.refund=false) := by
  obtain ⟨fail,ex,x,j,u⟩ := notAuthorized p h.ready
  obtain ⟨v1,v2,v3,v4,v5,_⟩ := p
  have memo := u
  obtain ⟨_,key,pick,_,_,_,_,pos,way⟩ := u
  have who := (route_iff h j _).mp way
  refine ⟨v1,v2,v3,v4,v5,fail,ex,x,j,memo,who,?_⟩
  intro a eq
  obtain ⟨src,_,el,paid,sum,refund,regress⟩ := (position_iff h j a).mp eq
  refine ⟨src.trans key,el.trans pick,paid,paid.symm ▸ pos,sum,regress.mpr who,?_⟩
  cases w : a.refund with
  | false => rfl
  | true => exact nomatch (refund.mp w x (grouped q j).1).1 _ pick

end Dogma.RefundDoubt.Other.Linked
