import FixFilingEffects




set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed

variable {i : Input} {z : Answer} {a b : Audit} {fs : List Filing}
  {j : EventId} {l : Line} {c : Claim} {f g : Filing} {t : E.Enforcement}

theorem same_next (hit : z.principal.book.lookup j = some l)
    (title : z.review j .repeatRegress = .title c t)
    (seen : f.day ≤ z.principal.h.asOf) (seen' : g.day ≤ z.principal.h.asOf)
    (valid : f.valid l.event c = true) (valid' : g.valid l.event c = true) :
    z.followUp j (some f) = z.followUp j (some g) := by
  simp [Answer.followUp,title,hit,Nat.not_lt.mpr seen,Nat.not_lt.mpr seen',valid,valid']

theorem paid_erases_document (hit : z.principal.book.lookup j = some l)
    (title : z.review j .repeatRegress = .title c t) (paid : 0 < c.recovered)
    (valid : f.valid l.event c = true) :
    z.followUp j (some f) = z.followUp j none ∧
    z.followUp j none = .compare ⟨c.debtor,z.principal.h.terms.creditor,
      some true,true,c.recovered⟩ := by
  simp [Answer.followUp,title,hit,valid,second,paid]

theorem choice_missing (no : z.choice j ≠ some .repeatRegress) (f : Option Filing) :
    z.followUp j f = .unconfirmed (z.review j .repeatRegress) := by
  unfold Answer.followUp
  cases eq : z.review j .repeatRegress <;> try rfl
  exact False.elim (no (title_requires_choice (q := .repeatRegress) rfl eq))

theorem same_day (ok : evaluate i = .ok z) :
    z.principal.h.asOf = i.story.raw.asOf := by
  rw [← ((Timeline.prepare_iff ..).mp
    ((Model.graph ..).mp (accepted ok).1).prepared).2.2]
  rfl



theorem next_to_row (ok : run i fs = .ok a)
    (hit : a.answer.principal.book.lookup j = some l)
    (title : a.answer.review j .repeatRegress = .title c t)
    {r : Row} (mem : r ∈ (a.report j).documents) :
    r.valid .journal = true ↔
      r.filing.valid l.event c = true ∧ r.collision = none := by
  obtain ⟨member,id⟩ := mem_documents.mp mem
  obtain ⟨_,_,b,_⟩ := (mem_rows ok).mp member
  obtain ⟨_,base,_,can,_,_,rfl⟩ := (title_iff (run_iff.mp ok).1).mp ⟨t,title⟩
  have orig : r.origin = .eligible l.event base := by
    rw [b,id]
    exact basis_iff.mpr ⟨l,hit,rfl,can⟩
  rw [journal_iff,orig]
  simp [Filing.valid,and_assoc]

theorem distinct_rows (ok : run i [f] = .ok a) (ok' : run i [g] = .ok b)
    (seen : f.day ≤ i.story.raw.asOf) (seen' : g.day ≤ i.story.raw.asOf)
    (different : f ≠ g) :
    a.rows ≠ b.rows := by
  intro same
  have eq := (visible_rows ok).symm.trans
    ((congrArg (List.map Row.filing) same).trans (visible_rows ok'))
  simp [visibleFilings,List.filter_cons,seen,seen',different] at eq

theorem distinct_amount (ok : run i [f] = .ok a) (ok' : run i [g] = .ok b)
    (seen : f.day ≤ i.story.raw.asOf) (seen' : g.day ≤ i.story.raw.asOf)
    (diff : f.amount ≠ g.amount) :
    a.rows ≠ b.rows :=
  distinct_rows ok ok' seen seen' (fun eq => diff (congrArg Filing.amount eq))

theorem distinct_position (ok : run i [f] = .ok a) (ok' : run i [g] = .ok b)
    (seen : f.day ≤ i.story.raw.asOf) (seen' : g.day ≤ i.story.raw.asOf)
    (diff : f.order ≠ g.order) :
    a.rows ≠ b.rows :=
  distinct_rows ok ok' seen seen' (fun eq => diff (congrArg Filing.order eq))




theorem cannot_decode {α : Type} (field : Filing → α)
    (hit : z.principal.book.lookup j = some l)
    (title : z.review j .repeatRegress = .title c t)
    (seen : f.day ≤ z.principal.h.asOf) (seen' : g.day ≤ z.principal.h.asOf)
    (valid : f.valid l.event c = true) (valid' : g.valid l.event c = true)
    (diff : field f ≠ field g) :
    ¬∃ read : Next → α, ∀ x : Filing, x.day ≤ z.principal.h.asOf →
      x.valid l.event c = true → read (z.followUp j (some x)) = field x := by
  rintro ⟨read,h⟩
  exact diff ((h f seen valid).symm.trans
    ((congrArg read (same_next hit title seen seen' valid valid')).trans (h g seen' valid')))


theorem unchanged (ok : run i fs = .ok a) {gs : List Filing} (ok' : run i gs = .ok b) :
    a.answer = b.answer ∧ a.money = b.money ∧
    ∀ j, (a.report j).regress = (b.report j).regress ∧
      (a.report j).receipts = (b.report j).receipts := by
  obtain ⟨ev,ha⟩ := run_iff.mp ok
  obtain ⟨ev',hb⟩ := run_iff.mp ok'
  have eq := Except.ok.inj (ev.symm.trans ev')
  refine ⟨eq,?_,?_⟩
  · rw [congrArg Audit.money ha,congrArg Audit.money hb]
    rfl
  · intro j
    refine ⟨?_,(selection ok j).2.2.2.2.trans (selection ok' j).2.2.2.2.symm⟩
    exact congrArg (fun z => z.explain j .repeatRegress) eq

end Revision.FilingReview
