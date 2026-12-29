import EqBChecks
import EqBSetoff
set_option autoImplicit false
namespace Compare.B
open Life Life.Model
open Obligations.DebtAssumption



inductive Observation where
  | amount (debt creditor : Nat) (v : Totals)
  | oldError (why : Problem)
  | zError (why : Life.Model.Error)

def obsZ : Except Life.Model.Error Answer → Observation
  | .error e => .zError e
  | .ok a => .amount a.book.terms.debt a.book.terms.creditor (readZ a.book)

def obsOld (f : File Nat Nat Nat) :
    Except Problem (Running Nat Nat f.debt.claim.quantity × Decision) → Observation
  | .error e => .oldError e
  | .ok pair => .amount f.debt.claim.id f.debt.claim.creditor (readOld pair.1)

def obsMixed (t : Terms) : Except Problem (State t) → Observation
  | .error e => .oldError e
  | .ok s => .amount t.debt t.creditor (readOld s)

def mixed (i : Input) (c : Basis) :=
  oldRun i.raw.terms c (start i.raw.terms) (visible i.raw)

def encodeOld (i : Input) (c : Basis) :=
  dossier i.raw.terms c (visible i.raw)

structure Shared (i : Input) (c : Basis) : Prop where
  input : Inputs i c.policy
  roles : ∀ e ∈ visible i.raw, Proper i.raw.terms c e

structure CashFile (i : Input) (c : Basis) (d : Decision) extends Shared i c : Prop where
  no : NoOffset i.raw.terms (visible i.raw)
  first : ∃ x xs, visible i.raw = x :: xs ∧ c.first = stamp x
  cut : c.cut = closing (Timeline.project i.raw)
  file : FileData i.raw.terms c d

theorem mixed_success {i : Input} {c : Basis} (h : Shared i c) :
    ∃ s a, mixed i c = .ok s ∧ Life.Model.evaluate i = .ok a ∧
      readOld s = readZ a.book ∧ readOld s = totals i.raw.terms (visible i.raw) ∧
      a.book.terms = i.raw.terms ∧ a.book.events = visible i.raw := by
  obtain ⟨a,ev⟩ := (ready_success h.input.ready).2
  obtain ⟨s,run,ho⟩ := old_total h.roles
  obtain ⟨ha,_,trace,vals⟩ := evaluated_totals ev
  have t := Ledger.fixed_terms ((graph _ _).mp ev).money
  rw [ha] at t
  exact ⟨s,a,run,ev,ho.trans vals.symm,ho,t,trace⟩

theorem mixed_equivalence {i : Input} {c : Basis} (h : Shared i c) :
    obsMixed i.raw.terms (mixed i c) = obsZ (Life.Model.evaluate i) := by
  obtain ⟨s,a,run,ev,eq,_,terms,_⟩ := mixed_success h
  simp only [run,ev,obsMixed,obsZ,terms,eq]

theorem CashFile.window {i : Input} {c : Basis} {d : Decision} (h : CashFile i c d) :
    Window c (visible i.raw) := by
  obtain ⟨x,xs,seq,opening⟩ := h.first
  exact window_of_closed h.input.canonical seq opening h.cut

theorem file_success {i : Input} {c : Basis} {d : Decision} (h : CashFile i c d) :
    ∃ (s : State i.raw.terms) (a : Answer), (encodeOld i c).atTime c.cut c.cut = .ok (s,d) ∧
      Life.Model.evaluate i = .ok a ∧ readOld s = readZ a.book ∧
      a.book.terms = i.raw.terms ∧ a.book.events = visible i.raw := by
  obtain ⟨s,a,run,ev,eq,_,terms,trace⟩ := mixed_success h.toShared
  refine ⟨s,a,?_,ev,eq,terms,trace⟩
  unfold encodeOld
  unfold mixed at run
  rw [file_run (xs := visible i.raw) h.file h.input.canonical.valid h.window h.no,run]; rfl

theorem file_equivalence {i : Input} {c : Basis} {d : Decision} (h : CashFile i c d) :
    obsOld (encodeOld i c) ((encodeOld i c).atTime c.cut c.cut) =
      obsZ (Life.Model.evaluate i) := by
  obtain ⟨s,a,run,ev,eq,terms,_⟩ := file_success h
  simp only [run,ev,obsOld,obsZ,terms,eq]
  rfl



theorem prefix_equivalence {i : Input} {c : Basis} (h : Shared i c)
    {xs ys : List Event} (seq : visible i.raw = xs ++ ys) :
    ∃ (s : State i.raw.terms) (b : Ledger.Book) (a : Answer),
      Life.Model.evaluate i = .ok a ∧
      oldRun i.raw.terms c (start i.raw.terms) xs = .ok s ∧
      Ledger.run i.raw.terms (qualify i.rules) (.initial i.raw.terms) xs = .ok b ∧
      readOld s = readZ b ∧ b.events = xs ∧ Ledger.Once b ∧
      s.account.remaining + s.account.received = i.raw.terms.principal ∧
      s.account.received + s.excess = b.cash + b.offset ∧
      s.account.remaining = i.raw.terms.principal - (b.cash + b.offset) ∧
      s.excess = b.cash + b.offset - i.raw.terms.principal ∧
      s.account.received ≤ i.raw.terms.principal ∧
      s.thirdPartyApplied = b.creditedBy .surety ∧
      a.book.remaining ≤ s.account.remaining ∧
      (s.account.remaining = 0 → a.book.remaining = 0) ∧
      ∃ tail, a.book.entries = b.entries ++ tail := by
  obtain ⟨a,ev⟩ := (ready_success h.input.ready).2
  obtain ⟨s,b,run,ledger,eq,_,sound,trace,le,tail⟩ := all_prefixes ev h.roles xs ys seq
  obtain ⟨balance,once,_⟩ := sound
  obtain ⟨alloc,receipts,split,exactRest⟩ := balance
  have rest : s.account.remaining = b.remaining := congrArg Totals.left eq
  have paid : s.account.received = b.credited := congrArg Totals.applied eq
  have over : s.excess = b.excess := congrArg Totals.excess eq
  refine ⟨s,b,a,ev,run,ledger,eq,trace,once,?_,?_,?_,?_,?_,congrArg Totals.used eq,
    le,fun z => Nat.eq_zero_of_le_zero (z ▸ le),tail⟩
  all_goals simp only [Money] at *; omega

theorem line_cost {t : Terms} {e : Event} {b : Ledger.Book} {f : Ledger.Flow}
    (shape : Shape t e b f) :
    let l : Ledger.Line := ⟨e,b.remaining,f⟩
    l.credited = (advance t (readZ b) e).applied - (readZ b).applied ∧
    l.excess = (advance t (readZ b) e).excess - (readZ b).excess := by
  unfold Shape at shape
  unfold advance
  cases he : effect t e <;> rw [he] at shape
  case idle =>
    rcases shape with rfl | ⟨_,_,_,_,rfl⟩ <;>
      simp [Ledger.Line.credited,Ledger.Line.excess,Ledger.Line.received,
        Ledger.Line.cash,Ledger.Line.offset]
  case cash =>
    obtain ⟨_,_,_,rfl,_,amount⟩ := shape
    simp [Ledger.Line.credited,Ledger.Line.excess,Ledger.Line.received,
      Ledger.Line.cash,Ledger.Line.offset,amount,readZ,Nat.add_sub_cancel_left]
  case offset =>
    obtain ⟨_,_,rfl,amount,bound⟩ := shape
    simp [Ledger.Line.credited,Ledger.Line.excess,Ledger.Line.received,
      Ledger.Line.cash,Ledger.Line.offset,amount,readZ,Nat.add_sub_cancel_left,Nat.min_eq_right bound,Nat.sub_eq_zero_of_le bound]



theorem by_id {i : Input} {c : Basis} {a : Answer} (ev : Life.Model.evaluate i = .ok a)
    (roles : ∀ x ∈ visible i.raw, Proper i.raw.terms c x)
    {xs ys : List Event} {e : Event} (seq : visible i.raw = xs ++ e :: ys) :
    ∃ (s u : State i.raw.terms),
      oldRun i.raw.terms c (start i.raw.terms) xs = .ok s ∧
      oldStep i.raw.terms c s e = .ok u ∧
      Ledger.occurrences e.id a.book.ids = 1 ∧
      a.book.cost e.id .credited = u.account.received - s.account.received ∧
      a.book.cost e.id .excess = u.excess - s.excess ∧
      u.account.remaining + a.book.cost e.id .credited = s.account.remaining := by
  have d := (graph _ _).mp ev
  obtain ⟨ha,hp,_,_⟩ := evaluated_totals ev
  have m := d.money
  rw [ha,hp] at m
  have loc : (Timeline.project i.raw).events = xs ++ e :: ys := seq
  obtain ⟨b,v,runB,_,step,rest⟩ := Ledger.split_at_event m loc
  obtain ⟨_,f,hc,_,rfl⟩ := Ledger.step_ok step
  have shape := classified hc
  have cost := line_cost shape
  let l : Ledger.Line := ⟨e,b.remaining,f⟩
  have mem : l ∈ a.book.entries := by
    obtain ⟨more,tail⟩ := (Ledger.run_mono rest).2
    rw [tail]
    exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ (List.Mem.head _))
  have credit := Ledger.one_credit m mem .credited
  have extra := Ledger.one_credit m mem .excess
  simp only [l,Ledger.Line.cost,ite_true] at credit extra
  have once := (Ledger.exactly_once m e.id).2
  have listed : e.id ∈ (Timeline.project i.raw).events.map Event.id := by
    rw [loc]
    exact List.mem_map.mpr ⟨e,List.mem_append_of_mem_right _ (by simp),rfl⟩
  rw [if_pos listed] at once
  obtain ⟨s,run,ho⟩ := old_total (t := i.raw.terms) (c := c) (xs := xs)
    (fun x h => roles x (by rw [seq]; exact List.mem_append_of_mem_left _ h))
  obtain ⟨u,hstep,hu⟩ := old_step s (roles e (by rw [seq]; exact List.mem_append_of_mem_right _ (by simp)))
  have dist := ((Timeline.prepare_iff _ _).mp d.prepared).1.distinct
  have eq : readOld s = readZ b := ho.trans (z_total dist runB).symm
  rw [eq] at hu
  have posted : readOld u = readZ (b.post e f) := hu.trans (z_delta dist shape).symm
  have left : u.account.remaining = l.remaining := congrArg Totals.left posted
  have first : s.account.remaining = b.remaining := congrArg Totals.left eq
  refine ⟨s,u,run,hstep,once,?_,?_,?_⟩
  · change _ = (readOld u).applied - (readOld s).applied
    rw [hu,eq,credit]; exact cost.1
  · change _ = (readOld u).excess - (readOld s).excess
    rw [hu,eq,extra]; exact cost.2
  · rw [left,first,credit,Nat.add_comm]; exact (Ledger.line_bounds l).1

theorem repeated_impossible {i : Input} {a : Answer}
    {xs ys zs : List Event} {e f : Event}
    (seq : visible i.raw = xs ++ e :: (ys ++ f :: zs)) (same : f.id = e.id) :
    Life.Model.evaluate i ≠ .ok a := by
  intro ev
  have m := ((graph _ _).mp ev).money
  rw [(evaluated_totals ev).1] at m
  exact Ledger.repeated_id_rejected (h := Timeline.project i.raw)
    (xs := xs) (ys := ys) (zs := zs) seq same m



theorem subcount (t : Terms) (c : Basis) (xs : List Event) (id : Nat) :
    Ledger.occurrences id ((journal t c xs).map (·.id)) ≤
      Ledger.occurrences id (xs.map Event.id) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [journal_cons,List.map_cons,Ledger.occurrences]
    cases hit : entry t c e with
    | none => exact Nat.le_trans ih (Nat.le_add_left _ _)
    | some r =>
      simp only [List.map_cons,Ledger.occurrences,(row_stamp hit).2.1]
      exact Nat.add_le_add (Nat.le_refl _) ih

theorem file_occurrences {i : Input} {c : Basis} {d : Decision} (h : CashFile i c d)
    (id : Nat) :
    (encodeOld i c).rows c.cut = .ok (journal i.raw.terms c (visible i.raw)) ∧
    Ledger.occurrences id ((journal i.raw.terms c (visible i.raw)).map (·.id)) ≤ 1 ∧
    (Ledger.occurrences id ((journal i.raw.terms c (visible i.raw)).map (·.id)) = 1 ↔
      ∃ e ∈ visible i.raw, e.id = id ∧ ∃ p w n, e.fact = .paid p i.raw.terms.creditor w n) := by
  have rows := rows_exact (t := i.raw.terms) (xs := visible i.raw) h.input.canonical.valid h.window
  constructor
  · change (Obligations.ClaimTransfer.rowsThrough i.raw.terms.debt c.first c.cut
        (journal i.raw.terms c (visible i.raw)) true).mapError Problem.ledger = _
    rw [rows]; rfl
  obtain ⟨a,ev⟩ := (ready_success h.input.ready).2
  have good := (Ledger.evaluate_sound ((graph _ _).mp ev).money).1.once id
  rw [Ledger.Book.ids,(evaluated_totals ev).2.2.1] at good
  have le := Nat.le_trans (subcount i.raw.terms c _ id) good
  refine ⟨le,?_⟩
  apply Iff.symm
  constructor
  · intro hy
    obtain ⟨e,m,eq,p,w,n,hp⟩ := hy
    have hit := entry_fields i.raw.terms c e hp
    have pos := (Ledger.occurrences_pos id _).mpr
      (List.mem_map.mpr ⟨_,(journal_mem _ _ _ _).mpr ⟨e,m,hit⟩,eq⟩ :
        id ∈ (journal i.raw.terms c (visible i.raw)).map (·.id))
    exact Nat.le_antisymm le pos
  · intro one
    have pos : 0 < Ledger.occurrences id ((journal i.raw.terms c (visible i.raw)).map (·.id)) := by rw [one]; decide
    obtain ⟨r,m,eq⟩ := List.mem_map.mp ((Ledger.occurrences_pos _ _).mp pos)
    obtain ⟨e,m,he⟩ := (journal_mem _ _ _ _).mp m
    obtain ⟨p,w,n,hp,_⟩ := entry_origin _ _ he
    exact ⟨e,m,(row_stamp he).2.1.symm.trans eq,p,w,n,hp⟩

theorem same_events {i j : Input} {a b : Answer}
    (left : Life.Model.evaluate i = .ok a) (right : Life.Model.evaluate j = .ok b)
    (terms : i.raw.terms = j.raw.terms) (events : visible i.raw = visible j.raw) :
    readZ a.book = readZ b.book := by
  rw [(evaluated_totals left).2.2.2,(evaluated_totals right).2.2.2,terms,events]

theorem file_prefix {i : Input} {a : Answer} {c : Basis} {d : Decision}
    (ev : Life.Model.evaluate i = .ok a)
    {xs ys : List Event} (seq : visible i.raw = xs ++ ys) (ne : xs ≠ [])
    (pack : FileData i.raw.terms c d) (win : Window c xs)
    (no : NoOffset i.raw.terms xs) (roles : ∀ e ∈ xs, Proper i.raw.terms c e) :
    ∃ (s : State i.raw.terms) (b : Ledger.Book),
      (dossier i.raw.terms c xs).atTime c.cut c.cut = .ok (s,d) ∧
      Ledger.run i.raw.terms (qualify i.rules) (.initial i.raw.terms) xs = .ok b ∧
      readOld s = readZ b ∧ b.events = xs ∧
      ∃ tail, a.book.entries = b.entries ++ tail := by
  have der := (graph _ _).mp ev
  have valid := (Timeline.prepared der.prepared).valid
  obtain ⟨ha,hp,_,_⟩ := evaluated_totals ev
  rw [ha] at valid
  change Timeline.Valid i.raw.terms (visible i.raw) at valid
  obtain ⟨s,run,vals⟩ := file_total pack (valid.initial seq ne) win no roles
  have z := Ledger.evaluate_run der.money
  rw [ha,hp] at z
  change Ledger.run i.raw.terms (qualify i.rules) (.initial i.raw.terms) (visible i.raw) = _ at z
  rw [seq,Ledger.run_append] at z
  split at z
  case h_2 => contradiction
  next b hb =>
    exact ⟨s,b,run,hb,vals.trans (z_total valid.distinct hb).symm,
      (Ledger.run_sound (Ledger.initial_sound _) hb).2,(Ledger.run_mono z).2⟩



def sums (t : Terms) : List Event → Nat × Nat
  | [] => (0,0)
  | e :: es =>
    let rest := sums t es
    match effect t e with
    | .idle => rest
    | .cash _ _ x => (x + rest.1,rest.2)
    | .offset _ x => (rest.1,x + rest.2)

theorem turnover {t : Terms} {p : Rules} {u v : Ledger.Book} {xs : List Event}
    (ok : Ledger.run t (qualify p) u xs = .ok v) :
    v.cash = u.cash + (sums t xs).1 ∧ v.offset = u.offset + (sums t xs).2 := by
  induction xs generalizing u with
  | nil =>
    cases Except.ok.inj ok; simp [sums]
  | cons e es ih =>
    rw [Ledger.run] at ok
    split at ok
    · contradiction
    next mid h =>
      obtain ⟨_,f,hc,_,rfl⟩ := Ledger.step_ok h
      have shape := classified hc
      unfold Shape at shape
      obtain ⟨cash,off⟩ := ih ok
      rw [cash,off,sums]
      cases he : effect t e <;> rw [he] at shape
      case idle =>
        rcases shape with rfl | ⟨_,_,_,_,rfl⟩ <;>
          simp [Ledger.Book.cash,Ledger.Book.offset,Ledger.Book.post,
            Ledger.total_append,Ledger.total,Ledger.Line.cash,Ledger.Line.offset]
      case cash =>
        obtain ⟨_,_,_,rfl,_,amount⟩ := shape
        simp [Ledger.Book.cash,Ledger.Book.offset,Ledger.Book.post,
          Ledger.total_append,Ledger.total,Ledger.Line.cash,Ledger.Line.offset,amount,Nat.add_assoc]
      case offset =>
        obtain ⟨_,_,rfl,amount,bound⟩ := shape
        simp [Ledger.Book.cash,Ledger.Book.offset,Ledger.Book.post,Ledger.total_append,Ledger.total,
          Ledger.Line.cash,Ledger.Line.offset,amount,Nat.min_eq_right bound,Nat.add_assoc]

theorem raw_balance {i : Input} {c : Basis} (h : Shared i c) :
    let t := i.raw.terms
    let x := sums t (visible i.raw)
    ∃ (s : State t) (a : Answer), mixed i c = .ok s ∧ Life.Model.evaluate i = .ok a ∧
      a.book.cash = x.1 ∧ a.book.offset = x.2 ∧
      s.account.remaining = t.principal - (x.1+x.2) ∧
      s.excess = x.1+x.2 - t.principal ∧ s.excess ≤ x.1 ∧
      s.account.received = min t.principal (x.1+x.2) ∧
      (s.account.remaining = 0 ↔ t.principal ≤ x.1+x.2) ∧
      (s.excess > 0 ↔ t.principal < x.1+x.2) := by
  obtain ⟨s,a,run,ev,eq,_,_,_⟩ := mixed_success h
  obtain ⟨ha,hp,_,_⟩ := evaluated_totals ev
  have m := ((graph _ _).mp ev).money
  rw [ha,hp] at m
  have trans := turnover (Ledger.evaluate_run m)
  simp only [Ledger.Book.initial,Ledger.Book.cash,Ledger.Book.offset,Ledger.total,Nat.zero_add] at trans
  have cx : a.book.cash = (sums i.raw.terms (visible i.raw)).1 := trans.1
  have ox : a.book.offset = (sums i.raw.terms (visible i.raw)).2 := trans.2
  have cap := (Ledger.overpayment m).2.2.2
  obtain ⟨alloc,_,l,o⟩ := Ledger.balance m
  have rest : s.account.remaining = a.book.remaining := congrArg Totals.left eq
  have paid : s.account.received = a.book.credited := congrArg Totals.applied eq
  have over : s.excess = a.book.excess := congrArg Totals.excess eq
  refine ⟨s,a,run,ev,cx,ox,?_⟩
  rw [rest,over,paid,← cx,← ox]
  change a.book.remaining + a.book.credited = i.raw.terms.principal at alloc
  change a.book.remaining = i.raw.terms.principal - _ at l
  change a.book.excess = _ - i.raw.terms.principal at o
  simp only [Money] at *
  omega



theorem claims_balance {i : Input} {c : Basis} {d : Decision} (h : CashFile i c d)
    (evidence : (encodeOld i c).statusFor (encodeOld i c).agreement.ref.original c.cut d.effective ≠
      .evidenceMissing) (collectible : Option Nat) :
    ∃ a, Life.Model.evaluate i = .ok a ∧
      ((encodeOld i c).claims c.cut c.cut (fun _ n => n) none collectible).map Claims.remaining =
        .ok a.book.remaining := by
  obtain ⟨s,a,run,ev,eq,_⟩ := file_success h
  have left : s.account.remaining = a.book.remaining := congrArg Totals.left eq
  refine ⟨a,ev,?_⟩
  unfold File.claims
  rw [run]
  by_cases hs : d.mode = .subsidiary <;>
    simp [evidence,bind,Except.bind,pure,Except.pure,Except.map,left,hs]

theorem backed_source {h : History} {p : Rules} {v : Totals} {policy w n : Nat}
    (ok : Backed h p v policy w n) :
    ∃ e lim sub, e ∈ visible h ∧ e.id = policy ∧
      e.fact = .security h.terms.original lim sub := by
  obtain ⟨_,c,_,_,_,contract,id,_⟩ := ok
  have hc : Life.Surety.policy h = some c := contract
  obtain ⟨m,sec⟩ := Life.Surety.policySource hc
  exact ⟨c.issued,_,_,m,id,sec⟩

end Compare.B
