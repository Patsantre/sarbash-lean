import FixFilingChecks
set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed
variable {i : Input} {z : Answer} {a : Audit} {fs : List Filing} {r : Row}
  {j : EventId} {l : Line} {c : Claim} {e : Event} {m : Mode} {f : Filing}
theorem candidate_iff_ledger {u : Model.Answer} :
    candidate u j .repeatRegress = .ok c ↔ ∃ l, u.book.lookup j = some l ∧
      repeatScope u l = true ∧ Ledger.review u.book j (some .repeatRegress) = .ok c := by
  cases hit : u.book.lookup j <;> simp [candidate,hit]
  split <;> simp_all
theorem limit {b : Book} (hit : b.lookup j = some l)
    (ok : Ledger.review b j (some .repeatRegress) = .ok c) :
    c.limit = l.excess ∧ 0 < c.limit := by
  simp only [Ledger.review,bind,Except.bind,pure,Except.pure,hit] at ok
  repeat' first | contradiction | split at ok
  cases Except.ok.inj ok
  rename_i v ent _ _
  simp [entitlement,Path.pool,bind,Except.bind,pure,Except.pure] at ent
  repeat' first | contradiction | split at ent
  cases ent
  exact ⟨rfl,Nat.pos_of_ne_zero (by assumption)⟩

theorem origin_exact (ok : evaluate i = .ok z)
    (can : candidate z.principal j .repeatRegress = .ok c) :
    c.source = j ∧ c.path = .repeatRegress ∧ c.recovered = 0 ∧
      c.limit = z.principal.book.cost j .excess ∧ 0 < c.limit := by
  obtain ⟨l,hit,_,valid⟩ := candidate_iff_ledger.mp can
  have state := E.calculated (accepted ok).1
  obtain ⟨source,path,recovered,_⟩ := review_sound valid
  obtain ⟨face,pos⟩ := limit hit valid
  exact ⟨source,path,recovered.trans (E.unreturned state j),
    face.trans (E.exactCost state.sound.once hit .excess).symm,pos⟩



theorem availability (ok : run i fs = .ok a) (mem : r ∈ a.rows)
    (orig : r.origin = .eligible e c) :
    c.source = r.filing.source ∧ c.path = .repeatRegress ∧
    c.limit = a.answer.principal.book.cost r.filing.source .excess ∧
    r.spent = totalPaid (prior i r.filing.source r.filing.day r.filing.order) ∧
    ∃ left, r.available = some left ∧ r.spent + left = c.limit := by
  obtain ⟨_,_,b,p,_⟩ := (mem_rows ok).mp mem
  have accepted := (run_iff.mp ok).1
  obtain ⟨_,_,_,can⟩ := basis_iff.mp (b.symm.trans orig)
  obtain ⟨id,path,_,cost,_⟩ := origin_exact accepted can
  have bound : r.spent ≤ c.limit := by rw [Row.spent,p,cost];exact prior_le accepted ..
  exact ⟨id,path,cost,congrArg totalPaid p,c.limit - r.spent,
    by rw [Row.available,orig],Nat.add_sub_of_le bound⟩



theorem balance_iff (ok : run i fs = .ok a) (mem : r ∈ a.rows) :
    r.valid .checkBalance = true ↔ r.valid .journal = true ∧
      totalPaid (prior i r.filing.source r.filing.day r.filing.order) + r.filing.amount ≤
        a.answer.principal.book.cost r.filing.source .excess := by
  rw [strict_iff,journal_iff]
  constructor
  · rintro ⟨e,c,b,v,col,bound⟩
    obtain ⟨_,_,cost,spent,_⟩ := availability ok mem b
    rw [← cost,← spent]
    exact ⟨⟨e,c,b,v,col⟩,bound⟩
  · rintro ⟨⟨e,c,b,v,col⟩,bound⟩
    obtain ⟨_,_,cost,spent,_⟩ := availability ok mem b
    exact ⟨e,c,b,v,col,by rw [cost,spent];exact bound⟩

private theorem free_iff {es : List Event} :
    es.find? (fun e => sameTime f e.day e.order) = none ↔
      ∀ e ∈ es, ¬(f.day = e.day ∧ f.order = e.order) := by
  induction es with
  | nil => simp [List.find?]
  | cons e es ih =>
    cases h : sameTime f e.day e.order <;>
      simp only [List.find?,h,Bool.false_eq_true,↓reduceIte,ih] <;>
      simp [sameTime] at h <;> simp [h]
    exact fun _ => h

theorem conflict_iff {es : List Event} :
    conflict es fs f = none ↔
      (∀ e ∈ es, ¬(f.day = e.day ∧ f.order = e.order)) ∧
      (fs.filter (fun g => sameTime f g.day g.order)).length ≤ 1 := by
  rw [← free_iff]
  unfold conflict
  cases es.find? (fun e => sameTime f e.day e.order) <;> simp



def Fits (i : Input) (z : Answer) (fs : List Filing) (f : Filing) : Prop :=
  (∃ l c, z.principal.book.lookup f.source = some l ∧
    candidate z.principal f.source .repeatRegress = .ok c ∧ f.valid l.event c = true) ∧
  (∀ e ∈ visible i.story.raw, ¬(f.day = e.day ∧ f.order = e.order)) ∧
  ((visibleFilings i.story.raw.asOf fs).filter
      (fun g => sameTime f g.day g.order)).length ≤ 1 ∧
  totalPaid (prior i f.source f.day f.order) + f.amount ≤
    z.principal.book.cost f.source .excess

theorem row_iff (ok : run i fs = .ok a) (mem : r ∈ a.rows) :
    r.valid .checkBalance = true ↔ Fits i a.answer fs r.filing := by
  obtain ⟨_,_,b,_,col⟩ := (mem_rows ok).mp mem
  rw [balance_iff ok mem,journal_iff,b,col,(accepted (run_iff.mp ok).1).2.2.2.1]
  simp only [basis_iff,conflict_iff]
  constructor
  · rintro ⟨⟨e,c,⟨l,src,rfl,can⟩,form,free,once⟩,limit⟩
    exact ⟨⟨l,c,src,can,form⟩,free,once,limit⟩
  · rintro ⟨⟨l,c,src,can,form⟩,free,once,limit⟩
    exact ⟨⟨l.event,c,⟨l,src,rfl,can⟩,form,free,once⟩,limit⟩

theorem control_iff (ok : run i fs = .ok a) :
    a.check .checkBalance = .ok () ↔
      ∀ f ∈ fs, f.day ≤ i.story.raw.asOf → Fits i a.answer fs f := by
  rw [check_iff]
  constructor
  · intro check f mem seen
    obtain ⟨r,h,rfl⟩ := (visible_document ok (j := f.source)).mpr ⟨mem,seen,rfl⟩
    have member := (mem_documents.mp h).1
    exact (row_iff ok member).mp (check r member)
  · intro check r mem
    obtain ⟨h,day,_⟩ := (mem_rows ok).mp mem
    exact (row_iff ok mem).mpr (check _ h day)

theorem errors_iff (ok : run i fs = .ok a) :
    r ∈ a.errors .checkBalance ↔ r ∈ a.rows ∧ ¬Fits i a.answer fs r.filing := by
  simp only [Audit.errors,List.mem_filter,Bool.not_eq_true]
  constructor
  · rintro ⟨mem,invalid⟩
    exact ⟨mem,fun fits => by rw [(row_iff ok mem).mpr fits] at invalid; contradiction⟩
  · rintro ⟨mem,bad⟩
    refine ⟨mem,?_⟩
    cases eq : r.valid .checkBalance
    · rfl
    · exact False.elim (bad ((row_iff ok mem).mp eq))

theorem decision_iff (ok : run i fs = .ok a) {d : Decision} :
    d ∈ a.decisions ↔ d.entry ∈ a.rows ∧ d.journal = d.entry.problem .journal ∧
      d.controlled = d.entry.problem .checkBalance ∧
      (d.controlled = none ↔ Fits i a.answer fs d.entry.filing) := by
  rw [Audit.decisions,List.mem_map]
  constructor
  · rintro ⟨s,h,rfl⟩
    refine ⟨h,rfl,rfl,?_⟩
    simpa only [Row.valid,Option.isNone_iff_eq_none,Row.decision] using row_iff ok h
  · rintro ⟨mem,base,ctrl,_⟩
    exact ⟨d.entry,mem,by rw [Row.decision,←base,←ctrl]⟩

theorem reference_iff (ok : run i fs = .ok a) (mem : r ∈ a.rows) :
    r.problemFor j .checkBalance = none ↔
      r.filing.source = j ∧ Fits i a.answer fs r.filing := by
  rw [← row_iff ok mem]
  by_cases eq : r.filing.source = j <;>
    simp [Row.problemFor,eq,Row.valid,Option.isNone_iff_eq_none]

theorem zero_refused (ok : run i fs = .ok a) (mem : r ∈ a.rows)
    (form : r.valid .journal = true)
    (zero : totalPaid (prior i r.filing.source r.filing.day r.filing.order) =
      a.answer.principal.book.cost r.filing.source .excess) :
    r.problem .checkBalance = some (.aboveBalance 0) ∧ r ∈ a.errors .checkBalance ∧
    a.check .checkBalance = .error (a.errors .checkBalance) := by
  obtain ⟨_,_,b,_⟩ := journal_iff.mp form
  obtain ⟨_,_,cost,spent,left,avail,eq⟩ := availability ok mem b
  have closed : left = 0 := by rw [spent,zero,← cost] at eq;exact Nat.add_left_cancel eq
  rw [closed] at avail
  have err := refuse_empty form avail
  have present := mem_errors.mpr ⟨mem,_,err⟩
  refine ⟨err,present,?_⟩
  cases h : a.errors .checkBalance with
  | nil => rw [h] at present;contradiction
  | cons => simp [Audit.check,h]

end Revision.FilingReview
