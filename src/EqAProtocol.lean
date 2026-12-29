import EqAPure
import EqAPrefix
import Versions

set_option autoImplicit false
namespace Compare.A
open Life Life.Model
open Life.Transfer (Evidence)
open Obligations.DebtAssumption (Clause)


def representable (p : Rules) (e : Evidence) : Bool :=
  e.pacts.all fun a => match a.route with
  | .originalAndIncoming =>
    !a.subsidiary && !a.offered && e.consents.all (fun m => m.precedes a.src && p.contractualConsent)
  | .creditorAndIncoming => !(a.subsidiary && a.offered)

def readingOK (p : Rules) (s o v : Bool) : Bool :=
  (!s || p.wording == .contextual) &&
  (!o || v || (p.release == .establishedUnlessDeclined && p.wording == .contextual)) &&
  (!v || p.afterRefusal == .residual)

def aligned (t : Terms) (p : Rules) (e : Evidence) : Bool :=
  e.pacts.all fun a =>
    if a.route == .creditorAndIncoming && t.business then
      readingOK p a.subsidiary a.offered (objection e).isSome
    else true

theorem representable_iff (p : Rules) (e : Evidence) :
    representable p e = true ↔ Represented p e := by
  unfold representable Represented
  rw [List.all_eq_true]
  have eq (a : Transfer.Pact) :
      (match a.route with
      | .originalAndIncoming =>
        !a.subsidiary && !a.offered && e.consents.all (fun m => m.precedes a.src && p.contractualConsent)
      | .creditorAndIncoming => !(a.subsidiary && a.offered)) = true ↔
      match a.route with
      | .originalAndIncoming =>
        a.subsidiary = false ∧ a.offered = false ∧
          ∀ m ∈ e.consents, m.precedes a.src = true ∧ p.contractualConsent = true
      | .creditorAndIncoming => ¬ (a.subsidiary = true ∧ a.offered = true) := by
    cases a.route <;> simp [List.all_eq_true,and_assoc]
    cases a.subsidiary <;> simp
  exact ⟨fun h a ha => (eq a).mp (h a ha),fun h a ha => (eq a).mpr (h a ha)⟩

theorem reading_iff (p : Rules) (s o v : Bool) :
    readingOK p s o v = true ↔ Reading p s o v := by
  cases s <;> cases o <;> cases v <;> simp [readingOK,Reading,and_assoc]

theorem aligned_iff (t : Terms) (p : Rules) (e : Evidence) :
    aligned t p e = true ↔ Aligned t p e := by
  unfold aligned Aligned
  simp [List.all_eq_true,reading_iff]
  constructor
  · intro h x m r b
    exact (h x m).resolve_left (by simp [r,b])
  intro h x m
  cases r : x.route <;> cases b : t.business <;> simp
  exact h x m r b

def domainOK (i : Input) : Bool :=
  representable i.rules (events i.raw) && aligned i.raw.terms i.rules (events i.raw)

theorem domain_iff (i : Input) :
    domainOK i = true ↔ Domain i.raw.terms i.rules (events i.raw) := by
  simp [domainOK,Domain,representable_iff,aligned_iff]

def validInput (i : Input) : Bool :=
  match Timeline.prepare i.raw with
  | .error _ => false
  | .ok _ => observed i && ((events i.raw).error? i.raw.terms).isNone &&
              representable i.rules (events i.raw)

theorem valid_iff (i : Input) : validInput i = true ↔ AInput i := by
  cases prep : Timeline.prepare i.raw with
  | error e =>
    simp [validInput,prep]
    intro h
    have yes := prepared_input h
    rw [prep] at yes
    contradiction
  | ok h =>
    obtain ⟨va,seen,_⟩ := (Timeline.prepare_iff _ _).mp prep
    simp [validInput,AInput,prep,va,seen,representable_iff,and_assoc]
    <;> cases (events i.raw).error? i.raw.terms <;> simp


def Consistent (p : Rules) : Prop :=
  p.release = .establishedUnlessDeclined ∧ p.wording = .contextual ∧ p.afterRefusal = .residual

theorem consistent_all {p : Rules} (r : Consistent p) (t : Terms) (e : Evidence) :
    Aligned t p e := by
  simp [Aligned,Reading,r.1,r.2.1,r.2.2]

theorem representable_prefix {t : Terms} {e small : Evidence} {q : Obligations.Surety.Moment}
    (cut : Truncated t e small q) {p : Rules} (rep : Represented p e) : Represented p small := by
  intro a ha
  have left := rep a ((cut.pact a).mp ha).1
  cases route : a.route with
  | creditorAndIncoming => rw [route] at left; exact left
  | originalAndIncoming =>
    rw [route] at left
    exact ⟨left.1,left.2.1,fun m hm => left.2.2 m ((cut.consent m).mp hm).1⟩


theorem stable_row {h : History} (c : Timeline.Canonical h) {p : Rules}
    (full : (events h).error? h.terms = none) (rep : Represented p (events h))
    (rule : Consistent p)
    {l r : List Event} {e : Event} (row : h.events = l ++ e :: r)
    (money : (∃ x y w n, e.fact = .paid x y w n) ∨ (∃ x n, e.fact = .offsetApplied x n))
    (clean : (events (prior h e)).error? h.terms = none) :
    let x := encodeOld h (close h)
    let g := prior h e
    ∃ d, x.a.decide x.f (atEvent e) (close h) = .ok d ∧
      oldView (encodeOld g (atEvent e)) (events g) d = zView (debt g p) := by
  have started : e.fact ≠ .opened := by
    rcases money with ⟨_,_,_,_,eq⟩ | ⟨_,_,eq⟩ <;> simp [eq]
  have neutral := payment_irrelevant money
  have g := (prefix_cut c row started).2.1
  have cut := truncate (row_portion c row started neutral) c g (links _ _ full) (links _ _ clean)
  exact fixed_row_view c full rep row started neutral clean
    ⟨representable_prefix cut rep,consistent_all rule _ _⟩


def owes (t : Terms) (d : Obligations.DebtAssumption.Decision) (person : Nat) : Option Bool :=
  if person == t.original then some d.mode.owesOriginal
  else if person == t.incoming then some d.mode.owesIncoming else none

theorem debtor_at_row {h : History} (c : Timeline.Canonical h) {p : Rules}
    (full : (events h).error? h.terms = none) (rep : Represented p (events h))
    (rule : Consistent p)
    {l r : List Event} {e : Event} (row : h.events = l ++ e :: r)
    (money : (∃ x y w n, e.fact = .paid x y w n) ∨ (∃ x n, e.fact = .offsetApplied x n))
    (clean : (events (prior h e)).error? h.terms = none) :
    let x := encodeOld h (close h)
    ∃ d, x.a.decide x.f (atEvent e) (close h) = .ok d ∧
      ∀ person, owes h.terms d person = (debt (prior h e) p).debtor person := by
  obtain ⟨d,old,eq⟩ := stable_row c full rep rule row money clean
  refine ⟨d,old,?_⟩
  have orig : some d.mode.owesOriginal = (debt (prior h e) p).original := congrArg View.owesD eq
  have inc : some d.mode.owesIncoming = (debt (prior h e) p).incoming :=
    congrArg (fun v => v.core.owesN) eq
  intro person
  unfold owes Transfer.Result.debtor
  rw [orig,inc]
  rfl



def leftVersions (q : Query) (vs : List Version) :=
  vs.map fun v => (v,(obsOld (q.input v).raw (close (q.input v).raw)).toOption)

def rightVersions (q : Query) (vs : List Version) :=
  (alternatives q vs).map fun pair => (pair.1,pair.2.toOption.map (fun a => zView a.transfer))

theorem version_graph (q : Query) (vs : List Version)
    (domain : ∀ v ∈ vs, let i := q.input v
      AInput i ∧ Aligned i.raw.terms i.rules (events i.raw) ∧ OtherChecks i) :
    leftVersions q vs = rightVersions q vs ∧
    (∀ v ∈ vs, ∃ a, evaluate (q.input v) = .ok a ∧
      (v,some (zView a.transfer)) ∈ leftVersions q vs) := by
  have run (v : Version) (m : v ∈ vs) := together (q.input v)
    (domain v m).1 (domain v m).2.1 (domain v m).2.2
  constructor
  · clear domain
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      obtain ⟨a,z,old,_⟩ := run v (.head ..)
      have tail := ih (fun x hx => run x (.tail _ hx))
      unfold leftVersions rightVersions alternatives at tail ⊢
      simp only [List.map_cons,z,old,tail]
      rfl
  intro v m
  obtain ⟨a,z,old,_⟩ := run v m
  refine ⟨a,z,List.mem_map.mpr ⟨v,m,?_⟩⟩
  simp [old,Except.toOption]


theorem not_both (cl : Clause) :
    ¬ ((cl == .release) = true ∧ (cl == .subsidiary) = true) := by
  cases cl <;> decide

theorem cannot_encode_both (p : Rules) (e : Evidence) (a : Transfer.Pact) (m : a ∈ e.pacts)
    (s : a.subsidiary = true) (o : a.offered = true) : ¬ Represented p e := by
  intro h
  have fact := h a m
  cases r : a.route <;> simp [r,s,o] at fact



theorem priorities (p : Rules) (day : Day) (effect : p.release = .establishedUnlessDeclined) :
    let f := fun priority => Transfer.resolve (params {p with priority := priority} day) ⟨true,true,false⟩
    f .unresolved = .priorityOpen ∧ f .releaseFirst = .released ∧ f .subsidiaryFirst = .subsidiary ∧
    Transfer.resolve (params {p with wording := .contextual} day) ⟨true,true,true⟩ = .subsidiary := by
  simp [params,Transfer.resolve,Transfer.Clauses.effective,Transfer.Clauses.blocked,effect]

end Compare.A
