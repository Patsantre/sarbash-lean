import EqBBase
set_option autoImplicit false
namespace Compare.B
open Life Obligations.DebtAssumption
open Obligations.ClaimTransfer (rowsThrough insertRow Issue)
open Obligations.Surety (Moment)

theorem journal_cons (t : Terms) (c : Basis) (e : Event) (xs : List Event) :
    journal t c (e :: xs) =
      match entry t c e with
      | none => journal t c xs
      | some r => r :: journal t c xs := by
  cases h : entry t c e <;> simp [journal,List.filterMap,h]

theorem journal_append (t : Terms) (c : Basis) (xs ys : List Event) :
    journal t c (xs ++ ys) = journal t c xs ++ journal t c ys := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append,journal_cons,ih,journal_cons]
    cases entry t c e <;> rfl

theorem journal_mem (t : Terms) (c : Basis) (xs : List Event) (r : Row) :
    r ∈ journal t c xs ↔ ∃ e ∈ xs, entry t c e = some r := by
  induction xs with
  | nil => simp [journal,List.filterMap]
  | cons x ys ih =>
    rw [journal_cons]
    cases h : entry t c x with
    | none => simp [ih,h]
    | some y =>
      simp [ih,h]
      constructor
      · rintro (a | a)
        · exact .inl a.symm
        · exact .inr a
      · rintro (a | a)
        · exact .inl a.symm
        · exact .inr a

theorem row_stamp {t : Terms} {c : Basis} {e : Event} {r : Row}
    (hit : entry t c e = some r) :
    r.right = e.debt ∧ r.id = e.id ∧ r.time = stamp e := by
  obtain ⟨_,_,_,_,rfl⟩ := entry_origin _ _ hit
  exact ⟨rfl,rfl,rfl⟩

def Window (c : Basis) (xs : List Event) : Prop :=
  ∀ e ∈ xs, (stamp e).before c.first = false ∧ c.cut.before (stamp e) = false

theorem window_of_closed {h : History} (can : Timeline.Canonical h)
    {c : Basis} {x : Event} {xs : List Event} (seq : h.events = x :: xs)
    (opening : c.first = stamp x) (last : c.cut = closing h) : Window c h.events := by
  intro e m
  have up := (before_close m).mpr (can.horizon _ m)
  rw [opening,last]
  constructor
  · rw [seq] at m
    rcases List.mem_cons.mp m with rfl | a
    · simp [Moment.before]
    have ht (ys : List Event) (inY : e ∈ ys) : ∃ l r, ys = l ++ e :: r := by
      induction ys with
      | nil => contradiction
      | cons z zs ih =>
        rcases List.mem_cons.mp inY with rfl | b
        · exact ⟨[],zs,rfl⟩
        obtain ⟨l,r,eq⟩ := ih b
        exact ⟨z::l,r,by rw [eq]; rfl⟩
    obtain ⟨l,r,eq⟩ := ht xs a
    have lo := (can.valid.atRow (x :: l) e r (by rw [seq,eq]; rfl)).ordered x (by simp)
    rw [← stamp_before] at lo
    simp [Moment.before] at lo ⊢
    omega
  · simp [Moment.before] at up ⊢
    omega

private def selectRow (right : Nat) (opening cut : Moment) (r : Row) (prior : List Row) :
    Except Issue (ForInStep (List Row)) := do
  let mut result := prior
  if r.right = right && !cut.before r.time && (opening.before r.time || (true && opening == r.time)) then
    if let some seen := result.find? (fun x => x.id = r.id) then
      if seen != r then throw .conflict
    else
      if result.any (fun x => x.time = r.time) then throw .ambiguousOrder
      result := insertRow r result
  return .yield result

private theorem select_eq (right : Nat) (opening cut : Moment) (rs : List Row) :
    rowsThrough right opening cut rs true =
      (do let result ← List.forIn.loop (selectRow right opening cut) rs []
          pure result) := by
  unfold selectRow
  simp only [rowsThrough,selectRow,List.forIn,bind,Except.bind,pure,Except.pure]
  simp only [ForIn.forIn, List.forIn]
  congr 2
  all_goals funext r rs
  all_goals simp
  all_goals split <;> try rfl
  all_goals cases h : List.find? (fun x : Row => decide (x.id = r.id)) rs <;> simp [h]

private theorem insert_at_end (r : Row) (xs : List Row)
    (sep : ∀ x ∈ xs, x.id ≠ r.id ∧ x.time.before r.time = true) :
    xs.find? (fun x => x.id = r.id) = none ∧
    xs.any (fun x => x.time = r.time) = false ∧ insertRow r xs = xs ++ [r] := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih (fun y m => sep y (by simp [m]))
    obtain ⟨id,lt⟩ := sep x (by simp)
    have ne : x.time ≠ r.time := by intro h; simp [h,Moment.before] at lt
    have rev : r.time.before x.time = false := by simp [Moment.before] at lt ⊢; omega
    simp [id,ne,rev,a,b,c,insertRow,List.find?_cons]

private theorem select_next {t : Terms} {c : Basis} {past : List Event} {e : Event}
    (good : Timeline.GoodAt t past e)
    (w : (stamp e).before c.first = false ∧ c.cut.before (stamp e) = false)
    {r : Row} (hit : entry t c e = some r) :
    selectRow t.debt c.first c.cut r (journal t c past) =
      .ok (.yield (journal t c past ++ [r])) := by
  obtain ⟨debt,key,time⟩ := row_stamp hit
  have sep : ∀ x ∈ journal t c past, x.id ≠ r.id ∧ x.time.before r.time = true := by
    intro x m
    obtain ⟨a,ma,ha⟩ := (journal_mem _ _ _ _).mp m
    obtain ⟨_,k,dt⟩ := row_stamp ha
    rw [k,key,dt,time,stamp_before]
    exact ⟨good.fresh _ ma, good.ordered _ ma⟩
  obtain ⟨fresh,strict,ins⟩ := insert_at_end r _ sep
  have low : (c.first.before r.time || (true && c.first == r.time)) = true := by
    rw [time]
    rcases w with ⟨lo,_⟩
    simp [Moment.before] at lo ⊢
    have eq : c.first.day = (stamp e).day → c.first.withinDay = (stamp e).withinDay →
        c.first = stamp e := by cases c.first; cases stamp e; simp; exact fun a b => ⟨a,b⟩
    by_cases days : c.first.day = (stamp e).day
    · by_cases o : c.first.withinDay = (stamp e).withinDay
      · simp [eq days o]
      · omega
    · omega
  have high : c.cut.before r.time = false := time.symm ▸ w.2
  have same := debt.trans good.own
  simp [selectRow,same,high,fresh,strict,ins,low,pure,Except.pure,bind,Except.bind]
    <;> simp at low <;> rcases low with h | h <;> simp [h]

private theorem rows_loop {t : Terms} {c : Basis} {xs : List Event}
    (valid : Timeline.Valid t xs) (win : Window c xs)
    (past rest : List Event) (eq : xs = past ++ rest) :
    List.forIn.loop (selectRow t.debt c.first c.cut) (journal t c rest) (journal t c past) =
      .ok (journal t c xs) := by
  induction rest generalizing past with
  | nil =>
    rw [List.append_nil] at eq
    rw [eq]; rfl
  | cons e es ih =>
    have mem : e ∈ xs := by rw [eq]; exact List.mem_append_of_mem_right _ (by simp)
    have next := ih (past ++ [e]) (by rw [List.append_assoc]; exact eq)
    rw [journal_append,journal_cons] at next
    rw [journal_cons]
    cases h : entry t c e with
    | none =>
      rw [h] at next
      simpa [show journal t c [] = [] from rfl] using next
    | some r =>
      have got := select_next (valid.atRow past e es eq) (win _ mem) h
      rw [h] at next
      simp only [List.forIn.loop,got,bind,Except.bind]
      exact next

theorem rows_exact {t : Terms} {c : Basis} {xs : List Event}
    (valid : Timeline.Valid t xs) (win : Window c xs) :
    rowsThrough t.debt c.first c.cut (journal t c xs) true = .ok (journal t c xs) := by
  rw [select_eq]
  have loop := rows_loop valid win [] xs rfl
  change List.forIn.loop _ _ [] = _ at loop
  simp only [loop,bind,Except.bind,pure,Except.pure]


def NoOffset (t : Terms) (xs : List Event) : Prop :=
  ∀ e ∈ xs, ∀ w n, effect t e ≠ .offset w n


structure FileData (t : Terms) (c : Basis) (d : Decision) : Prop where
  dates : c.cut.before c.first = false
  complete : c.evidence.completeThrough.before c.cut = false
  initial : ∃ a, ruling t c c.first = .ok a ∧
    a.effective.any (fun z => z.before c.first) = false
  last : ruling t c c.cut = .ok d

private def payRow (t : Terms) (c : Basis) (r : Row) (s : State t) :
    Except Problem (ForInStep (State t)) := do
  let mut state := s
  if let .external x := r.event then
    state ← (source t c).post (reference t c) (fun _ => none) state
      (← ruling t c r.time) r.id r.time x
  return .yield state

private theorem pay_loop {t : Terms} {c : Basis} {xs : List Event}
    (no : NoOffset t xs) (s : State t) :
    List.forIn.loop (payRow t c) (journal t c xs) s = oldRun t c s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    have rest := ih (fun x m => no x (by simp [m]))
    rw [journal_cons,oldRun]
    unfold entry oldStep
    cases h : effect t e with
    | idle => exact rest s
    | offset w n => exact (no e (by simp) w n h).elim
    | cash p w n =>
      simp only [List.forIn.loop,payRow,cashRow,bind,Except.bind,pure,Except.pure]
      cases ruling t c (stamp e) with
      | error => rfl
      | ok d =>
        simp only
        cases (source t c).post (reference t c) (fun _ => none) s d e.id (stamp e) (receipt t c p w n)
        · rfl
        · exact rest _

private theorem run_eq {t : Terms} {c : Basis} {xs : List Event} {d : Decision}
    (pack : FileData t c d) (valid : Timeline.Valid t xs) (win : Window c xs) :
    (source t c).run (reference t c) (journal t c xs) (fun _ => none) (ruling t c) c.cut =
      (do let s ← List.forIn.loop (payRow t c) (journal t c xs) (start t)
          pure (s,d)) := by
  have ok := rows_exact valid win
  have cover : c.cut.before c.cut = false := by simp [Moment.before]
  unfold Source.run
  simp only [show (source t c).contract = (reference t c).contract from rfl,
    show (source t c).claim.id = (reference t c).debt from rfl,
    show (source t c).claim.creditor = (reference t c).creditor from rfl,
    show (source t c).claim.debtor = (reference t c).original from rfl,
    show (source t c).time = c.first from rfl,show (source t c).through = c.cut from rfl,
    show (source t c).carried = [] from rfl,show (source t c).includeOpening = true from rfl,
    show (reference t c).debt = t.debt from rfl,
    bne_self_eq_false,Bool.or_false,Bool.false_eq_true,↓reduceIte,pack.dates,cover,
    pure_bind,pack.last,List.nil_append,ok,Except.mapError,bind,Except.bind,pure,Except.pure]
  simp only [ForIn.forIn,List.forIn,start]
  congr 2
  funext row st
  cases hx : row.event <;> simp only [payRow,hx,pure,Except.pure,bind,Except.bind]
  <;> cases ruling t c row.time <;> rfl


private def checkFile {K P I : Type} [DecidableEq K] [DecidableEq P] (f : File K P I) (cut asOf : Moment) : Except Problem Unit := do
  let r := f.agreement.ref
  let src := f.debt
  if src.contract != r.contract || src.claim.id != r.debt || src.claim.debtor != r.original ||
      src.claim.creditor != r.creditor then throw .wrongDebt
  if cut.before src.time || asOf.before cut then throw .chronology
  if src.through.before cut || f.facts.completeThrough.before asOf then throw .incomplete
  let initial ← f.agreement.decide f.facts src.time asOf
  if initial.effective.any (fun z => z.before src.time || (z == src.time && !src.includeOpening)) then
    throw .chronology

private theorem file_eq (t : Terms) (c : Basis) (xs : List Event) :
    (dossier t c xs).atTime c.cut c.cut =
      (do checkFile (dossier t c xs) c.cut c.cut
          (source t c).run (reference t c) (journal t c xs) (fun _ => none) (ruling t c) c.cut) := rfl

private theorem check_ok {t : Terms} {c : Basis} {d : Decision} (pack : FileData t c d)
    (xs : List Event) : checkFile (dossier t c xs) c.cut c.cut = .ok () := by
  obtain ⟨a,ha,hz⟩ := pack.initial
  have cover : c.cut.before c.cut = false := by simp [Moment.before]
  simp [checkFile,dossier,source,agreement,reference,pack.dates,cover,pack.complete,
    ruling,bind,Except.bind,pure,Except.pure] at ha ⊢
  simp [ha,hz,bind,Except.bind,pure,Except.pure]

theorem file_run {t : Terms} {c : Basis} {d : Decision} {xs : List Event}
    (pack : FileData t c d) (valid : Timeline.Valid t xs) (win : Window c xs)
    (no : NoOffset t xs) :
    (dossier t c xs).atTime c.cut c.cut =
      (do let s ← oldRun t c (start t) xs
          pure (s,d)) := by
  rw [file_eq,check_ok pack]
  change (source t c).run _ _ _ _ _ = _
  rw [run_eq pack valid win,pay_loop no]

theorem file_total {t : Terms} {c : Basis} {d : Decision} {xs : List Event}
    (pack : FileData t c d) (valid : Timeline.Valid t xs) (win : Window c xs)
    (no : NoOffset t xs) (ok : ∀ e ∈ xs, Proper t c e) :
    ∃ s : State t, (dossier t c xs).atTime c.cut c.cut = .ok (s,d) ∧
      readOld s = totals t xs := by
  obtain ⟨s,run,vals⟩ := old_total ok
  exact ⟨s,by rw [file_run pack valid win no,run]; rfl,vals⟩

end Compare.B
