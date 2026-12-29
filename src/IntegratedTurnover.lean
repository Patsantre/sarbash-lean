import IntegratedSafety
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


namespace Revision.Integrated.Turnover
open Life Life.Ledger Revision Integrated



private theorem separated_idle (t : Terms) (p : Model.Rules) (past : List Event)
    (es : List Event) (ok : structureCheck t p past es = none)
    (e : Event) (mem : e ∈ es) (sep : separate p e = true) :
    Compare.B.effect t e = .idle := by
  induction es generalizing past with
  | nil => contradiction
  | cons a es ih =>
    rw [structureCheck] at ok
    split at ok
    · contradiction
    next h =>
      rcases List.mem_cons.mp mem with rfl|m
      · simp only [Revision.format,sep,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
        repeat' first | contradiction | split at h
        all_goals simp_all [Compare.B.effect]
        rename_i hfinal
        exact hfinal.2.2 ▸ hfinal.1.1.2
      · exact ih _ ok m

private theorem drop_idle (t : Terms) (p : Model.Rules) (es : List Event)
    (idle : ∀ e ∈ es, separate p e = true → Compare.B.effect t e = .idle) :
    Compare.B.sums t (es.filter fun e => !separate p e) = Compare.B.sums t es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    specialize ih (fun x h => idle x (.tail _ h))
    cases k : separate p e
    · simp [k,List.filter_cons,Compare.B.sums,ih]
    · simp [k,List.filter_cons,Compare.B.sums,idle e (.head _) k,ih]

def gross (s : Request) :=
  Compare.B.sums s.input.story.raw.terms (visible s.input.story.raw)

theorem raw (s : Request) (p : Policy) (z : Report) (ok : Integrated.evaluate s p = .ok z) :
    z.answer.principal.book.remaining = s.input.story.raw.terms.principal -
      ((gross s).1 + (gross s).2) := by
  let i := s.input
  have valid : validate i = none := (FilingReview.admissible (graph.mp ok).1.primary).1
  have idle (e : Event) (mem : e ∈ visible i.story.raw) (sep : separate i.story.rules e = true) :
      Compare.B.effect i.story.raw.terms e = .idle := by
    have a := (List.mem_filter.mp mem).1
    have someTag : i.story.raw.events.any (separate i.story.rules) = true :=
      List.any_eq_true.mpr ⟨e,a,sep⟩
    rw [validate,if_pos someTag] at valid
    split at valid
    · contradiction
    · exact separated_idle _ _ [] _ valid e a sep
  have sums : Compare.B.sums i.story.raw.terms (visible (principalInput i.story).raw) = gross s := by
    unfold visible principalInput
    dsimp only
    rw [DerivedReturn.filter_commute]
    exact drop_idle _ _ _ idle
  have model := (Model.graph ..).mp (Integrated.principal ok).1
  have cash := model.money
  rw [← ((Timeline.prepare_iff ..).mp model.prepared).2.2] at cash
  have bal := (Ledger.evaluate_sound cash).1.balance
  have turn := Compare.B.turnover (Ledger.evaluate_run cash)
  simp only [Book.initial,Book.cash,Book.offset,total,Nat.zero_add] at turn
  rw [bal.exactRemaining,← bal.receipts]
  change _ - (total Line.cash _ + total Line.offset _) = _
  rw [turn.1,turn.2]
  change _ - ((Compare.B.sums i.story.raw.terms (visible (principalInput i.story).raw)).1 +
    (Compare.B.sums i.story.raw.terms (visible (principalInput i.story).raw)).2) = _
  rw [sums]
  rfl

theorem same {s t : Request} {p q : Policy} {z w : Report}
    (one : Integrated.evaluate s p = .ok z) (two : Integrated.evaluate t q = .ok w)
    (nominal : s.input.story.raw.terms.principal = t.input.story.raw.terms.principal)
    (external : gross s = gross t) :
    z.answer.principal.book.remaining = w.answer.principal.book.remaining := by
  rw [raw _ _ _ one,raw _ _ _ two,nominal,external]

end Revision.Integrated.Turnover
