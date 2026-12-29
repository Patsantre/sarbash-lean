import EqIGuard
import EqCJoin
set_option autoImplicit false
namespace Compare.I

open Life Life.Model Obligations.DebtAssumption
open Obligations.Surety (Moment)

def Parties (i : Input) (a : Answer) (d : Decision) : Prop :=
  A.runOld i.raw (A.close i.raw) = .ok d ∧
  A.oldView (A.encodeOld i.raw (A.close i.raw)) (A.events i.raw) d = A.zView a.transfer

theorem sides {i : Input} {a : Answer} (ev : evaluate i = .ok a)
    (ok : A.domainOK i = true) : ∃ d, Parties i a d := by
  have law := (A.domain_iff _).mp ok
  obtain ⟨d,h,c⟩ := A.on_answer ((graph _ _).mp ev) law.1
  exact ⟨d,h,c.2.2.2.mpr law.2⟩

theorem file {i : Input} {a : Answer} {d : Decision} {s : B.State i.raw.terms}
    (h : Domain i) (r : Parties i a d) (st : oldStream i = .ok s)
    (no : B.NoOffset i.raw.terms (visible i.raw)) :
    (oldFile i).atTime (A.close i.raw) (A.close i.raw) = .ok (s,d) := by
  let g := Timeline.project i.raw
  have can : Timeline.Canonical g := (inputs h).canonical
  obtain ⟨x,xs,seq,_,_⟩ := A.openings g can
  have list : visible i.raw = x :: xs := seq
  have first : (basis i).first = A.atEvent x := by simp [basis,list]
  have start : (A.close i.raw).before (A.atEvent x) = false :=
    ((A.close_mem i.raw x).mp (by rw [list];exact .head ..)).2.2
  have pack : B.FileData i.raw.terms (basis i) d := by
    refine ⟨by rw [first];exact start,by rw [(document i).2.2];exact A.before_self _,?_,?_⟩
    · rw [first,decision]
      have yes := A.at_open can seq start
      unfold A.encodeOld at yes
      rw [projectEvents] at yes
      exact ⟨_,yes,rfl⟩
    · rw [decision]; exact r.1
  have win : B.Window (basis i) ((visible i.raw).map shift) := by
    intro e m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    rw [first,(clocks y x).1]
    refine ⟨?_,((A.close_mem _ _).mp my).2.2⟩
    rw [list] at my
    rcases List.mem_cons.mp my with rfl|m
    · exact A.before_self _
    obtain ⟨u,v,row⟩ := A.split_mem m
    have ord := (can.valid.atRow (x::u) y v (by rw [seq,row];rfl)).ordered x (.head ..)
    rw [← A.event_order] at ord
    simp [Moment.before] at ord ⊢
    omega
  have no' : B.NoOffset i.raw.terms ((visible i.raw).map shift) := by
    intro e m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact no y my
  unfold oldFile
  change (B.dossier _ _ _).atTime (basis i).cut (basis i).cut = _
  rw [B.file_run (xs := (visible i.raw).map shift) pack (shiftValid can.valid) win no']
  unfold oldStream oldPrefix at st
  rw [st];rfl

def Prefixes (i : Input) (a : Answer) : Prop :=
  ∀ xs ys, visible i.raw = xs ++ ys →
    ∃ (s : B.State i.raw.terms) (b : Ledger.Book),
      oldPrefix i xs = .ok s ∧
      Ledger.run i.raw.terms (qualify i.rules) (.initial i.raw.terms) xs = .ok b ∧
      B.readOld s = dated (B.readZ b) ∧ b.events = xs ∧ Ledger.Once b ∧
      s.thirdPartyApplied = b.creditedBy .surety ∧
      a.book.remaining ≤ s.account.remaining ∧ ∃ tail, a.book.entries = b.entries ++ tail

theorem prefixes {i : Input} {a : Answer} (h : Domain i) (ev : evaluate i = .ok a) :
    Prefixes i a := by
  intro xs ys seq
  obtain ⟨s,old,ho⟩ := prefixValue (i := i) (xs := xs) (fun e m =>
    proper h e (by rw [seq];exact List.mem_append_of_mem_left _ m))
  obtain ⟨ha,hp,_,_⟩ := B.evaluated_totals ev
  have run := Ledger.evaluate_run ((graph _ _).mp ev).money
  rw [ha,hp] at run
  change Ledger.run i.raw.terms (qualify i.rules) (.initial _) (visible i.raw) = .ok _ at run
  rw [seq,Ledger.run_append] at run
  split at run
  case h_2 => contradiction
  next b hb =>
    obtain ⟨sound,trace⟩ := Ledger.run_sound (Ledger.initial_sound _) hb
    have hz := B.z_total (inputs h).valid.distinct hb
    have eq := ho.trans (congrArg dated hz.symm)
    have left : s.account.remaining = b.remaining := congrArg B.Totals.left eq
    exact ⟨s,b,old,hb,eq,trace,sound.once,congrArg B.Totals.used eq,
      by rw [left];exact (Ledger.run_mono run).1,(Ledger.run_mono run).2⟩



set_option maxHeartbeats 1600000 in
theorem readEvidence {h : History} {r : Rules} {b : Ledger.Book} {last : Bool} {s : Surety.Report}
    (ok : Surety.evaluate h (facts h r b last) = .ok s) (fixed : visible h = h.events) :
    C.readFrame h = s.facts := by
  obtain ⟨v,val,rfl⟩ := Surety.evaluated ok
  have eq : Surety.scan h.terms [] {} (visible h) = .ok v := by
    cases scan : Surety.scan h.terms [] {} (visible h) with
    | error err =>
      simp only [Surety.validate,scan,bind,Except.bind,pure,Except.pure] at val
      split at val <;> contradiction
    | ok w =>
      simp only [Surety.validate,scan,facts,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at val
      by_cases diff : [h.terms.creditor,h.terms.original,h.terms.incoming,h.terms.surety].eraseDups.length != 4
      · simp only [Surety.validate,diff,↓reduceIte,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at val
      by_cases missing : w.opening.isNone
      · simp only [Surety.validate,diff,missing,scan,↓reduceIte,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at val
      simp only [Surety.validate,scan,facts,diff,missing,↓reduceIte,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at val
      have skip (q : Prop) [Decidable q] (e : Surety.Issue) (y : Except Surety.Issue Surety.Frame)
          (m : (if q then Except.error e else y) = Except.ok v) : y = Except.ok v := by
        split at m <;> first | contradiction | assumption
      have val := skip _ _ _ val
      have val := skip _ _ _ val
      cases h1 : change (debt h r) <;> simp only [h1] at val <;> try (repeat' first | contradiction | exact val | split at val)
      all_goals cases h2 : w.agreement <;> simp only [h2] at val <;> try contradiction
      all_goals repeat' first | contradiction | exact val | (have val := skip _ _ _ val) | split at val
  rw [fixed] at eq
  exact C.read_sound eq

def ReadyAt (h : History) (p : Rules) (last : Bool) (s : Surety.Report) : Prop :=
  C.readFrame h = s.facts ∧
  ∀ x, (x = s.original ∨ x = s.incoming) →
    (C.oldStage h.asOf last p.reading (C.readFrame h) x.person).map
      (fun r => Obligations.Surety.Route.subsidiary.ready ⟨r,0,false⟩) = x.response.ground

theorem readyAt {h : History} {p : Rules} {b : Ledger.Book} {last : Bool} {s : Surety.Report}
    (ok : Surety.evaluate h (facts h p b last) = .ok s) (fixed : visible h = h.events) :
    ReadyAt h p last s := by
  have raw := readEvidence ok fixed
  refine ⟨raw,?_⟩
  intro x atSide
  rw [raw,(C.equations ok atSide).2.2.2]
  exact C.stage_correct _ (facts h p b last) rfl _ _

def External (i : Input) (a : Answer) : Prop :=
  ∃ (d : Decision) (s : B.State i.raw.terms),
    Parties i a d ∧ oldStream i = .ok s ∧
    B.readOld s = dated (B.readZ a.book) ∧
    a.book.terms = i.raw.terms ∧ a.book.events = visible i.raw ∧
    a.original.ceiling = some (A.liableUnits d.mode.owesOriginal s.account.remaining) ∧
    a.incoming.asPrimary = some (A.liableUnits d.mode.owesIncoming s.account.remaining) ∧
    (B.NoOffset i.raw.terms (visible i.raw) →
      (oldFile i).atTime (A.close i.raw) (A.close i.raw) = .ok (s,d)) ∧
    Prefixes i a ∧ ReadyAt a.h a.rules true a.security

theorem external {i : Input} (h : Domain i) : ∃ a, evaluate i = .ok a ∧ External i a := by
  obtain ⟨a,ev⟩ := (B.ready_success (inputs h).ready).2
  obtain ⟨d,r⟩ := sides ev ((A.domain_iff _).mpr
    ⟨((A.valid_iff _).mp h.valid).2.2.2.2,A.consistent_all h.reading _ _⟩)
  obtain ⟨s,st,eq⟩ := prefixValue (proper h)
  obtain ⟨ha,_,trace,v⟩ := B.evaluated_totals ev
  have same := eq.trans (congrArg dated v.symm)
  have z := (graph _ _).mp ev
  have terms := Ledger.fixed_terms z.money
  rw [ha] at terms
  have left : s.account.remaining = a.book.remaining := congrArg B.Totals.left same
  obtain ⟨cd,_,cn,_⟩ := A.amounts r.2
  exact ⟨a,ev,d,s,r,st,same,terms,trace,by rw [left];exact cd,by rw [left];exact cn,
    file h r st,prefixes h ev,readyAt z.cover (A.visible_all (Timeline.prepared z.prepared))⟩
end Compare.I
