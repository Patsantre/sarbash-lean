import FixChoiceActual



set_option autoImplicit false
namespace Revision.ProposalCheck
open Life Life.Ledger Mixed



def inspect (s : Request) (a : Answer) (_ : evaluate s.input = .ok a) : List Row :=
  rows s.offers a

structure Journal where
  answer : Answer
  report : List Row

inductive Refusal where
  | initial (error : Revision.Error)
  | proposals (report : List Row)
  deriving Repr

def journal (s : Request) : Except Revision.Error Journal :=
  match ok : evaluate s.input with
  | .error e => .error e
  | .ok a => .ok ⟨a,inspect s a ok⟩

def strict (s : Request) : Except Refusal Answer :=
  match journal s with
  | .error e => .error (.initial e)
  | .ok j => if passes j.report then .ok j.answer else .error (.proposals j.report)

variable {s : Request} {a : Answer} {e : Revision.Error} {rs : List Row}

theorem inspect_iff (ok : evaluate s.input = .ok a) :
    passes (inspect s a ok) = true ↔ Valid s.offers a :=
  passes_iff ..

theorem journal_ok (ok : evaluate s.input = .ok a) :
    journal s = .ok ⟨a,inspect s a ok⟩ := by
  unfold journal
  split
  · next _ h => rw [ok] at h; contradiction
  · next _ h => cases Except.ok.inj (h.symm.trans ok); rfl

theorem journal_iff :
    journal s = .ok ⟨a,rs⟩ ↔ evaluate s.input = .ok a ∧ rs = rows s.offers a := by
  unfold journal
  split
  · simp_all
  · simp_all [inspect,eq_comm]

theorem initial (h : evaluate s.input = .error e) :
    journal s = .error e ∧ strict s = .error (.initial e) := by
  have er : journal s = .error e := by
    unfold journal
    split <;> simp_all
  simp [strict,er]

theorem strict_iff :
    strict s = .ok a ↔ evaluate s.input = .ok a ∧ Valid s.offers a := by
  cases ok : evaluate s.input with
  | error e => simp [(initial ok).2]
  | ok z =>
    rw [strict,journal_ok ok]
    simp only [inspect]
    by_cases g : passes (rows s.offers z) = true
    · have v := (passes_iff ..).mp g
      simp [g]
      exact fun h => h ▸ v
    · simp [g]
      intro h
      subst a
      exact fun v => g ((passes_iff ..).mpr v)

theorem strict_reject (ok : evaluate s.input = .ok a) :
    strict s = .error (.proposals (inspect s a ok)) ↔ ¬ Valid s.offers a := by
  rw [strict,journal_ok ok,← inspect_iff ok]
  cases t : passes (inspect s a ok) <;> simp [t]

theorem no_proposals (empty : s.offers = []) (ok : evaluate s.input = .ok a) :
    strict s = .ok a := by
  refine strict_iff.mpr ⟨ok,(passes_iff ..).mp ?_⟩
  rw [empty]; rfl



theorem free (ok : evaluate s.input = .ok a) {j : EventId}
    (empty : paths s.offers j .excess = []) :
    a.choice j = (a.accounts j).chosen ∧
    ∀ q, a.choice j = some q ↔ ∃ m ∈ a.receipts, m.source = j ∧ m.path = q := by
  have eq : a.choice j = (a.accounts j).chosen := by
    have noneSel : a.evidence.select j .excess = none := by rw [select_eq ok,select,empty]
    have no : confirmed a.principal a.evidence j = none := by
      unfold confirmed proposal
      rw [noneSel]; rfl
    cases h : (a.accounts j).chosen <;> simp [Answer.choice,h,no]
  rw [eq]
  exact ⟨rfl,fun _ => locked_iff ok⟩

abbrev Key := EventId × Pool



def missing (s : Request) (keys : List Key) : List Key :=
  keys.filter fun k => (s.input.evidence.select k.1 k.2).isNone

theorem missing_iff (keys : List Key) :
    missing s keys = [] ↔ ∀ k ∈ keys, ∃ q, paths s.offers k.1 k.2 = [q] := by
  rw [missing,List.filter_eq_nil]
  simp only [← selected]
  change (∀ k ∈ keys, ¬(select s.offers k.1 k.2).isNone = true) ↔ _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  cases select s.offers k.1 k.2 <;> simp



inductive Observation where
  | absent (observation : View)
  | offered (result : Row)
  deriving Repr, DecidableEq

def probe (a : Answer) (k : Key) : Observation :=
  match a.evidence.select k.1 k.2 with
  | none => .absent (view a k.1 k.2)
  | some q => .offered (diagnose a ⟨k.1,k.2,q⟩ [q])

def covered (a : Answer) (extra : List Key) : List Key :=
  a.principal.book.ids.map (fun j => (j,.credited)) ++
  a.principal.book.ids.map (fun j => (j,.excess)) ++ extra



def legacy (a : Answer) (extra : List Key := []) : List Observation :=
  (covered a extra).map (probe a)

theorem legacy_iff (extra : List Key) (x : Observation) :
    x ∈ legacy a extra ↔ ∃ k ∈ covered a extra, probe a k = x :=
  List.mem_map


theorem probe_iff {k : Key} {r : Row} :
    probe a k = .offered r ↔ ∃ q, a.evidence.select k.1 k.2 = some q ∧
      r = diagnose a ⟨k.1,k.2,q⟩ [q] := by
  cases sel : a.evidence.select k.1 k.2 <;> simp [probe,sel,eq_comm]



theorem bound_row (ok : evaluate s.input = .ok a) {r : Row} (mem : r ∈ inspect s a ok) :
    r.offer ∈ s.offers ∧ r.observed.id = r.offer.source ∧ r.observed.pool = r.offer.pool ∧
    r.groupPaths = paths s.offers r.offer.source r.offer.pool ∧
    r.observed.proposed = s.input.evidence.select r.offer.source r.offer.pool ∧
    (∀ e, r.observed.source = some e → e.id = r.offer.source) ∧
    (∀ m ∈ r.observed.payments, m.source = r.offer.source ∧ m.path.pool = r.offer.pool) := by
  obtain ⟨o,m,rfl⟩ := List.mem_map.mp mem
  refine ⟨m,rfl,rfl,rfl,?_,?_,?_⟩
  · exact congrFun (congrFun (select_eq ok) _) _
  · intro e hit
    change (a.principal.book.lookup o.source).map Line.event = some e at hit
    cases h : a.principal.book.lookup o.source with
    | none => simp [h] at hit
    | some l =>
      simp [h] at hit
      subst e
      exact (Compare.D.findSource h).2
  · intro m member
    change m ∈ payments a o.source o.pool at member
    simpa only [Bool.and_eq_true,beq_iff_eq] using (List.mem_filter.mp member).2

end Revision.ProposalCheck
