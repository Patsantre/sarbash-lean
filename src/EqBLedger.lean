import EqBBase
set_option autoImplicit false
namespace Compare.B
open Life Life.Ledger Life.Model


def Dest (t : Terms) (payee : Nat) : Ledger.Decision → Prop
  | .cash .. => payee = t.creditor
  | .reimburse .. => payee ≠ t.creditor
  | .unknown .. => True
  | _ => False

theorem dest_paid (h : History) (p : Rules) (b : Book) (e : Event)
    {x y w n : Nat} (paid : e.fact = .paid x y w n) :
    Dest h.terms y (qualify p h b e) := by
  by_cases eq : y = h.terms.creditor
  · simp only [qualify,paid,eq,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    unfold guarantor
    repeat' first | split | exact True.intro | rfl
  · have diff : (y != h.terms.creditor) = true := by simpa using eq
    simp only [qualify,paid,diff,↓reduceIte]
    unfold Model.internal
    repeat' first | split | exact True.intro | exact eq

def Shape (t : Terms) (e : Event) (b : Book) (f : Flow) : Prop :=
  match effect t e with
  | .idle => f = .unchanged ∨ ∃ i p a why, f = .reimbursement i p a why
  | .cash x _ n => ∃ r a why, f = .cash r a why ∧ roleOf t x = some r ∧
      (⟨e,b.remaining,f⟩ : Line).amount = n
  | .offset w n => ∃ z why, f = .offset w z why ∧
      (⟨e,b.remaining,f⟩ : Line).amount = n ∧ n ≤ b.remaining

theorem classified {t : Terms} {p : Rules} {b : Book} {e : Event} {f : Flow}
    (hc : classify t (qualify p) b e = .ok f) : Shape t e b f := by
  cases he : e.fact <;>
    simp only [classify,he,Except.ok.injEq] at hc <;>
    try (exact (by subst f; simp [Shape,effect,he]))
  case paid x y w n =>
    have dst := dest_paid (priorHistory t b e) p b e he
    change Dest t y _ at dst
    generalize qualify p (priorHistory t b e) b e = d at hc dst
    cases d <;> simp only [Dest] at dst <;> try contradiction
    case cash a why =>
      subst y
      simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at hc
      repeat' first | contradiction | split at hc
      cases Except.ok.inj hc
      simp only [Shape,effect,he,ite_true]
      exact ⟨_,a,why,rfl,by assumption,by simp [Line.amount,he]⟩
    case reimburse i path a why =>
      simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at hc
      repeat' first | contradiction | split at hc
      cases Except.ok.inj hc
      simp only [Shape,effect,he,if_neg dst]
      exact .inr ⟨i,path,a,why,rfl⟩
    case unknown =>
      simp only [classifyPayment,bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at hc
      repeat' first | contradiction | split at hc
  case offsetApplied w n =>
    simp only [classifyOffset,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at hc
    repeat' first | contradiction | split at hc
    cases Except.ok.inj hc
    simp only [Shape,effect,he]
    exact ⟨_,_,rfl,by simp [Line.amount,he],Nat.le_of_not_gt (by assumption)⟩

theorem suretyRole {t : Terms} (dist : Timeline.Distinct t) {x : Nat} {r : Role}
    (role : roleOf t x = some r) : r = .surety ↔ x = t.surety := by
  obtain ⟨_,_,_,_,os,ns⟩ := dist
  unfold roleOf at role
  split at role
  · cases role; subst x; simp [os]
  split at role
  · cases role; subst x; simp [ns]
  split at role
  · cases role; subst x; simp
  contradiction

theorem line_view (b : Book) (e : Event) (f : Flow) :
    let l : Line := ⟨e,b.remaining,f⟩
    readZ (b.post e f) = ⟨l.remaining,b.excess + l.excess,
      b.creditedBy .surety + l.creditedBy .surety,b.credited + l.credited,
      dateLine (readZ b).dated l⟩ := by
  simp [readZ,Book.post,Book.excess,Book.creditedBy,Book.credited,
    total_append,total,List.foldl_append]

theorem z_delta {t : Terms} (dist : Timeline.Distinct t)
    {e : Event} {b : Book} {f : Flow} (ok : Shape t e b f) :
    readZ (b.post e f) = advance t (readZ b) e := by
  rw [line_view]
  unfold advance
  unfold Shape at ok
  cases h : effect t e <;> rw [h] at ok
  case idle =>
    rcases ok with rfl | ⟨_,_,_,_,rfl⟩ <;>
      simp [readZ,dateLine,push,Line.remaining,Line.excess,Line.creditedBy,Line.credited,
        Line.received,Line.cash,Line.offset]
  case cash x w n =>
    obtain ⟨r,a,why,rfl,role,amount⟩ := ok
    have iff := suretyRole dist role
    simp [readZ,dateLine,Line.remaining,Line.excess,Line.creditedBy,Line.credited,
      Line.received,Line.cash,Line.offset,amount,iff]
  case offset w n =>
    obtain ⟨z,why,rfl,amount,bound⟩ := ok
    simp [readZ,dateLine,push,Line.remaining,Line.excess,Line.creditedBy,Line.credited,
      Line.received,Line.cash,Line.offset,amount,Nat.min_eq_right bound,Nat.sub_eq_zero_of_le bound]

theorem z_step {t : Terms} (dist : Timeline.Distinct t)
    {p : Rules} {e : Event} {u v : Book}
    (ok : step t (qualify p) u e = .ok v) :
    readZ v = advance t (readZ u) e := by
  obtain ⟨_,_,hc,_,rfl⟩ := step_ok ok
  exact z_delta dist (classified hc)

theorem z_induction {t : Terms} (dist : Timeline.Distinct t)
    {p : Rules} {xs : List Event} {u v : Book}
    (ok : run t (qualify p) u xs = .ok v) :
    readZ v = xs.foldl (advance t) (readZ u) := by
  induction xs generalizing u with
  | nil => cases Except.ok.inj ok; rfl
  | cons e es ih =>
    rw [run] at ok
    split at ok
    · contradiction
    next mid h =>
      rw [ih ok,z_step dist h]
      rfl

theorem z_total {t : Terms} (dist : Timeline.Distinct t)
    {p : Rules} {xs : List Event} {b : Book}
    (ok : run t (qualify p) (.initial t) xs = .ok b) :
    readZ b = totals t xs :=
  z_induction dist ok

theorem evaluated_totals {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a) :
    a.h = Timeline.project i.raw ∧ a.rules = i.rules ∧ a.book.events = visible i.raw ∧
    readZ a.book = totals i.raw.terms (visible i.raw) := by
  have d := (graph _ _).mp ok
  have h := ((Timeline.prepare_iff _ _).mp d.prepared).2.2
  have hz := z_total (Timeline.prepared d.prepared).valid.distinct (evaluate_run d.money)
  have ht := (evaluate_sound d.money).2
  rw [← h] at ht hz
  exact ⟨h.symm,d.reading,ht,hz⟩

theorem all_prefixes {i : Input} {a : Answer} {c : Basis}
    (ok : Model.evaluate i = .ok a)
    (roles : ∀ e ∈ visible i.raw, Proper i.raw.terms c e)
    (xs ys : List Event) (cut : visible i.raw = xs ++ ys) :
    ∃ (s : State i.raw.terms) (b : Book),
      oldRun i.raw.terms c (start i.raw.terms) xs = .ok s ∧
      run i.raw.terms (qualify i.rules) (.initial i.raw.terms) xs = .ok b ∧
      readOld s = readZ b ∧ readZ b = totals i.raw.terms xs ∧
      Sound i.raw.terms.principal b ∧ b.events = xs ∧
      a.book.remaining ≤ s.account.remaining ∧ ∃ tail, a.book.entries = b.entries ++ tail := by
  have d := (graph _ _).mp ok
  obtain ⟨h,p,_,_⟩ := evaluated_totals ok
  have hr := evaluate_run d.money
  rw [h,p] at hr
  change run i.raw.terms (qualify i.rules) (.initial _) (visible i.raw) = .ok _ at hr
  rw [cut,run_append] at hr
  split at hr
  case h_2 => contradiction
  next b hb =>
    obtain ⟨sound,trace⟩ := run_sound (initial_sound _) hb
    obtain ⟨s,old,ho⟩ := old_total (c := c) (t := i.raw.terms) (xs := xs) (by
      intro e m; apply roles; rw [cut]; exact List.mem_append_of_mem_left _ m)
    have hz := z_total ((Timeline.prepare_iff _ _).mp d.prepared).1.distinct hb
    have eq := ho.trans hz.symm
    have mono := run_mono hr
    have left : s.account.remaining = b.remaining := congrArg Totals.left eq
    exact ⟨s,b,old,hb,eq,hz,sound,trace,by rw [left]; exact mono.1,mono.2⟩

end Compare.B
