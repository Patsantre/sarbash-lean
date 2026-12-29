import MixBCap


set_option autoImplicit false
namespace Mixed.B
open Life Life.Model Life.Ledger

variable {t : Terms} {p : Rules} {b v z : Book} {e : Event}
  {xs ys es : List Event} {i : Input} {a : Answer}

abbrev Reach (t : Terms) (p : Rules) (xs : List Event) (b : Book) : Prop :=
  run t (qualify p) (.initial t) xs = .ok b



def Checks (t : Terms) (p : Rules) (es : List Event) : Prop :=
  ∀ xs e ys b, es = xs ++ e :: ys → Reach t p xs b → Guard t p b e

theorem divide (all : Reach t p es z) (seq : es = xs ++ ys) :
    ∃ b, Reach t p xs b ∧ run t (qualify p) b ys = .ok z := by
  unfold Reach at all
  rw [seq,run_append] at all
  split at all
  · exact ⟨_,by assumption,all⟩
  · contradiction

theorem checks_iff (valid : Timeline.Valid t es) :
    Checks t p es ↔ ∃ z, Reach t p es z := by
  constructor
  · intro rules
    have go (rest : List Event) (u : Book) (cut : es = u.events ++ rest)
        (past : Reach t p u.events u) : ∃ z, run t (qualify p) u rest = .ok z := by
      induction rest generalizing u with
      | nil => exact ⟨u,rfl⟩
      | cons e ys ih =>
        obtain ⟨v,next⟩ := guard_next (valid.atRow _ _ _ cut) (rules _ _ _ u cut past)
        obtain ⟨tr,hv,_⟩ := extend valid.distinct past next
        obtain ⟨z,hz⟩ := ih v (by rw [tr.trace,List.append_assoc];exact cut)
          (by unfold Reach;rw [tr.trace];exact hv)
        exact ⟨z,by rw [run,next];exact hz⟩
    exact go es (.initial t) rfl rfl
  · rintro ⟨z,all⟩ xs e ys b seq past
    obtain ⟨u,hu,rest⟩ := divide all seq
    cases Except.ok.inj (hu.symm.trans past)
    have pos : Timeline.GoodAt t b.events e := by
      rw [(balance valid.distinct hu).trace]; exact valid.atRow _ _ _ seq
    rw [run] at rest
    split at rest
    · contradiction
    · exact (guard_iff pos).mpr ⟨_,by assumption⟩

theorem first_failure {err : Issue} (valid : Timeline.Valid t es)
    (bad : run t (qualify p) (.initial t) es = .error err) :
    ∃ xs e ys b, es = xs ++ e :: ys ∧ Reach t p xs b ∧ Balance t xs b ∧
      step t (qualify p) b e = .error err ∧ ¬Guard t p b e := by
  have go (rest : List Event) (u : Book) (cut : es = u.events ++ rest)
      (past : Reach t p u.events u) (endRun : run t (qualify p) u rest = .error err) :
      ∃ xs e ys b, es = xs ++ e :: ys ∧ Reach t p xs b ∧ Balance t xs b ∧
        step t (qualify p) b e = .error err ∧ ¬Guard t p b e := by
    induction rest generalizing u with
    | nil => contradiction
    | cons e ys ih =>
      rw [run] at endRun
      split at endRun
      · next fault problem =>
        cases endRun
        refine ⟨_,_,_,u,cut,past,balance valid.distinct past,problem,?_⟩
        intro guard
        obtain ⟨_,accepted⟩ := guard_next (valid.atRow _ _ _ cut) guard
        rw [problem] at accepted
        contradiction
      next v accepted =>
        obtain ⟨transition,hv,_⟩ := extend valid.distinct past accepted
        exact ih v (by rw [transition.trace,List.append_assoc];exact cut)
          (by unfold Reach;rw [transition.trace];exact hv) endRun
  exact go es (.initial t) rfl rfl bad

theorem total_mono {b v : Book} (more : ∃ tail, v.entries = b.entries ++ tail)
    (g : Line → Money) : total g b.entries ≤ total g v.entries := by
  obtain ⟨tail,hs⟩ := more
  rw [hs,total_append];exact Nat.le_add_right ..

structure Continues (b v : Book) : Prop where
  rows : ∃ tail, v.entries = b.entries ++ tail
  amounts : ∀ g, total g b.entries ≤ total g v.entries
  decreases : v.remaining ≤ b.remaining
  used : b.creditedBy .surety ≤ v.creditedBy .surety
  closed : b.remaining = 0 →
    v.remaining = 0 ∧ v.credited = b.credited ∧ v.offset = b.offset ∧
    (∀ r, v.creditedBy r = b.creditedBy r) ∧ v.excess = b.excess + (v.cash - b.cash)

theorem continues (start : Sound t.principal b) (ok : run t (qualify p) b ys = .ok v) :
    Continues b v := by
  obtain ⟨le,trace⟩ := run_mono ok
  have monotone := total_mono trace
  have used : ∀ r, b.creditedBy r ≤ v.creditedBy r := fun r => monotone (fun l => l.creditedBy r)
  refine ⟨trace,monotone,le,used .surety,?_⟩
  intro zero
  have done : v.remaining = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans le (Nat.le_of_eq zero))
  obtain ⟨left,received,taken,_⟩ := start.balance
  obtain ⟨right,received',taken',_⟩ := (run_sound start ok).1.balance
  have off : b.offset ≤ v.offset := monotone Line.offset
  have fees : b.cash ≤ v.cash := monotone Line.cash
  have d := used .original
  have n := used .incoming
  have s := used .surety
  have split := by_role b
  have split' := by_role v
  simp only [Money] at *
  refine ⟨done,by omega,by omega,?_,by omega⟩
  intro r;cases r <;> omega

structure Slice (t : Terms) (p : Rules) (z : Book) (xs ys : List Event) (b : Book) : Prop where
  actual : Reach t p xs b
  totals : Balance t xs b
  shared : Funding t b
  suffixRun : run t (qualify p) b ys = .ok z
  stable : Continues b z
  unique : ∀ v, Reach t p xs v → v = b

theorem slices (valid : Timeline.Valid t es) (all : Reach t p es z)
    (seq : es = xs ++ ys) : ∃ b, Slice t p z xs ys b := by
  obtain ⟨u,hu,tail⟩ := divide all seq
  have totals := balance valid.distinct hu
  exact ⟨u,hu,totals,funding valid seq hu,tail,continues totals.sound tail,
    fun _ hv => Except.ok.inj (hv.symm.trans hu)⟩

theorem real_run (all : Model.evaluate i = .ok a) :
    Timeline.Valid i.raw.terms (visible i.raw) ∧
    Reach i.raw.terms i.rules (visible i.raw) a.book := by
  have d := (graph _ _).mp all
  have valid := (Timeline.prepared d.prepared).valid
  have money := evaluate_run d.money
  obtain ⟨h,p,_,_⟩ := Compare.B.evaluated_totals all
  rw [h] at valid
  rw [h,p] at money
  exact ⟨valid,money⟩

def Prefixes (i : Input) (a : Answer) : Prop :=
  ∀ xs ys, visible i.raw = xs ++ ys →
    ∃ b, Slice i.raw.terms i.rules a.book xs ys b

theorem prefixes (all : Model.evaluate i = .ok a) : Prefixes i a :=
  fun _ _ seq => slices (real_run all).1 (real_run all).2 seq



theorem mixed (all : Model.evaluate i = .ok a) :
    Balance i.raw.terms (visible i.raw) a.book ∧ Prefixes i a ∧
    a.spent = a.book.suretyFor i.raw.terms.original + a.book.suretyFor i.raw.terms.incoming ∧
    a.spent ≤ ((a.security.contract.map Surety.Contract.limit).getD 0) ∧
    Checks i.raw.terms i.rules (visible i.raw) := by
  obtain ⟨valid,money⟩ := real_run all
  have sums := balance valid.distinct money
  have cap := funding valid (ys := []) (List.append_nil _).symm money
  refine ⟨sums,prefixes all,cap.one,?_,(checks_iff valid).mpr ⟨_,money⟩⟩
  have d := (graph _ _).mp all
  obtain ⟨frame,_,rep⟩ := Surety.evaluated d.cover
  have pol : a.security.contract = Surety.policy a.h := by rw [rep];rfl
  have view : visible a.h = a.h.events :=
    congrArg History.events ((Timeline.prepare_iff _ _).mp (Timeline.prepared d.prepared).fixed).2.2
  rw [pol,Surety.policy,view,← (evaluate_sound d.money).2,(Compare.B.evaluated_totals all).1]
  exact cap.bound




theorem at_event (all : Model.evaluate i = .ok a)
    (seq : visible i.raw = xs ++ e :: ys) :
    let t := i.raw.terms
    ∃ b v f, Slice t i.rules a.book xs (e::ys) b ∧
      Next t i.rules b e v ∧ Slice t i.rules a.book (xs ++ [e]) ys v ∧
      priorHistory t b e = ⟨t,e.day,xs⟩ ∧ Posted t i.rules b e f ∧ v = b.post e f ∧
      AtID a.book ⟨e,b.remaining,f⟩ ∧
      ∀ g, total g v.entries = total g b.entries + amountAt a.book g e.id := by
  obtain ⟨valid,money⟩ := real_run all
  obtain ⟨u,left⟩ := prefixes all _ _ seq
  have after := left.suffixRun
  rw [run] at after
  split at after
  · contradiction
  next v event =>
    obtain ⟨transition,hv,vals⟩ := extend valid.distinct left.actual event
    have cut : visible i.raw = (xs ++ [e]) ++ ys := by rw [List.append_assoc];exact seq
    have right : Slice i.raw.terms i.rules a.book (xs ++ [e]) ys v :=
      ⟨hv,vals,funding valid cut hv,after,continues vals.sound after,
        fun _ hw => Except.ok.inj (hw.symm.trans hv)⟩
    obtain ⟨f,_,post,rfl⟩ := transition.accepted
    have line : AtID a.book ⟨e,u.remaining,f⟩ := by
      apply (balance valid.distinct money).rows
      obtain ⟨tail,ht⟩ := right.stable.rows
      rw [ht]
      exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ (.head ..))
    refine ⟨u,_,f,left,transition,right,by rw [priorHistory,left.totals.trace],post,rfl,line,?_⟩
    intro g
    have amt := line.values g
    simp only at amt
    simp [Book.post,total_append,total,amt]

theorem failure_or_prefixes (i : Input) :
    (∃ err, Model.evaluate i = .error err ∧ ∀ a, Model.evaluate i ≠ .ok a) ∨
    (∃ a, Model.evaluate i = .ok a ∧ Prefixes i a ∧ ∀ v, Model.evaluate i = .ok v → v = a) := by
  cases h : Model.evaluate i with
  | error err => exact .inl ⟨err,rfl,by intro a e;contradiction⟩
  | ok a => exact .inr ⟨a,rfl,prefixes h,fun v hv => (Except.ok.inj hv).symm⟩

end Mixed.B
