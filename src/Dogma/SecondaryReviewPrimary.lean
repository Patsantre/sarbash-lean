import Dogma.InboxBasisDisplay
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)







structure Primary (i : Integrated.Request) (r : Integrated.Report) : Prop where
  established : Model.evaluate (principalInput i.input.story)=.ok r.answer.principal
  evidence : r.answer.evidence=i.input.evidence
  problems : r.planIssues=PlanCheck.diagnose r.answer
  papers : r.documents=i.visibleDocs.map (Integrated.entry r.ledger r.money i.visibleDocs)
  valid : ∀ a ∈ r.documents, a.row.valid .checkBalance=true

variable {v i s q f ys u}

theorem primary (h : Ready v i s q f) : Primary i f.book := by
  have g := h.2.1
  unfold Observed at g
  cases e : f.stamp with
  | certified =>
    rw [e] at g
    obtain ⟨p,a⟩ := g
    have r := Revision.accepted p.primary
    have o : f.book.filingsOK=true := by
      simp [Integrated.Report.passes,strict] at a
      exact a.2
    exact ⟨r.1,r.2.2.2.2,p.issues,p.docs,List.all_eq_true.mp o⟩
  | conditional n w =>
    rw [e] at g
    obtain ⟨_,_,a,b,run,_,hb,z⟩ := g
    rw [hb] at z ⊢
    exact ⟨run,rfl,rfl,rfl,z.2.2.2.2.2⟩

private theorem nilFilter {α β : Type} (d : α → Option β) (ls : List α) :
    ls.filterMap d=[] ↔ ∀ x ∈ ls, d x=none := by
  induction ls with
  | nil => simp [List.filterMap]
  | cons x xs ih =>
    cases e : d x <;> simp [List.filterMap,e,ih]

theorem paidPlan {z : Revision.Answer} (h : E.State z.principal.rules z.principal.book) :
    PlanCheck.diagnose z=[] ↔ E.FitsPayments
      (E.allowed z.evidence.facts z.principal.book) z.principal.book := by
  rw [PlanCheck.diagnose,nilFilter]
  constructor
  · intro clean n p paid
    have base := h.credit _ _ paid
    obtain ⟨c,ok⟩ := h.settled _ _ paid
    obtain ⟨⟨a,e,_⟩,_⟩ := (E.query_iff h.sound.balance).mp ok
    obtain ⟨l,m,d,reason,flo⟩ := paid
    have nil := clean l m
    apply (E.allowed_here e _).mpr
    apply Classical.byContradiction
    intro bad
    simp [PlanCheck.inspect,flo,base,e,bad] at nil
  · intro fits l m
    unfold PlanCheck.inspect
    split
    · next n p d why flow =>
        have paid : E.Paid z.principal.book n p := ⟨l,m,d,why,flow⟩
        have base := h.credit n p paid
        obtain ⟨c,ok⟩ := h.settled _ _ paid
        obtain ⟨⟨a,e,_⟩,_⟩ := (E.query_iff h.sound.balance).mp ok
        simp [base,e,(E.allowed_here e p).mp (fits n p paid)]
    · rfl

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
