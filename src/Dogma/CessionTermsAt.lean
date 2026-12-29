import Dogma.CessionTermsAtLedger

set_option autoImplicit false

namespace Dogma.Cession.TermsAt
open Mail





structure Rules where
  law : Evidence
  contract : Evidence
  clash : Bool := false
  deriving Repr, DecidableEq

inductive Route where
  | ordinary | statute | pact | both
  deriving Repr, DecidableEq

def Compatible (r : Rules) : Route → Prop
  | .ordinary => r.law.allows false = true ∧ r.contract.allows false = true
  | .statute => r.law.allows true = true ∧ r.contract.allows false = true
  | .pact => r.law.allows false = true ∧ r.contract.allows true = true
  | .both => r.law.allows true = true ∧ r.contract.allows true = true ∧ r.clash = false

def Rules.options (r : Rules) : List Route :=
  r.law.options.bind fun l => r.contract.options.bind fun c =>
    if l && c && r.clash then []
    else [if l then (if c then .both else .statute) else (if c then .pact else .ordinary)]

def Rules.presumption (r : Rules) : Evidence :=
  Evidence.conclude r.options (· == .ordinary)

theorem options_iff (r : Rules) (v : Route) : v ∈ r.options ↔ Compatible r v := by
  simp only [Rules.options,Joint.collect,Evidence.option_iff]
  have pair (p : Bool → Prop) : (∃ b, p b) ↔ p false ∨ p true := by
    constructor
    · rintro ⟨(_|_),q⟩
      · exact Or.inl q
      · exact Or.inr q
    · exact fun h => h.elim (fun q => ⟨_,q⟩) (fun q => ⟨_,q⟩)
  cases v <;> cases e : r.clash <;> simp [Compatible,pair,e]

theorem certain_iff (r : Rules) :
    r.presumption = .yes ↔ r.law = .no ∧ r.contract = .no := by
  obtain ⟨l,c,k⟩ := r
  cases l <;> cases c <;> cases k <;> decide

theorem conflict_iff (r : Rules) :
    r.presumption = .conflict ↔
    r.law = .conflict ∨ r.contract = .conflict ∨
    r.law = .yes ∧ r.contract = .yes ∧ r.clash = true := by
  obtain ⟨l,c,k⟩ := r
  cases l <;> cases c <;> cases k <;> decide

theorem unknown_iff (r : Rules) :
    r.presumption = .unknown ↔ Compatible r .ordinary ∧
      (r.law = .unknown ∨ r.contract = .unknown) := by
  obtain ⟨l,c,k⟩ := r
  cases l <;> cases c <;> cases k <;> simp [Compatible,Evidence.allows] <;> decide

theorem displaced_iff (r : Rules) :
    r.presumption = .no ↔ r.options ≠ [] ∧ (r.law = .yes ∨ r.contract = .yes) := by
  obtain ⟨l,c,k⟩ := r
  cases l <;> cases c <;> cases k <;> decide



structure Address where
  deal : Deal
  key : Key
  debtor : Person
  source : Key
  deriving Repr, DecidableEq

def identify (r : Right) : Address := ⟨r.b.deal,r.b.key,r.b.debtor,r.b.source⟩

abbrev Book (α : Type) := Address → Moment → α

variable {α : Type}

structure Terms (α : Type) where
  due : Moment
  other : α
  deriving Repr, DecidableEq

def readAt (book : Book α) (r : Right) (d : Moment) : Terms α :=
  ⟨r.terms.due,book (identify r) d⟩

structure Report (α : Type) where
  prior : State
  acquired : State
  date : Moment
  terms : Terms α
  deriving Repr, DecidableEq


def project (f : File) (book : Book α) : Option (Report α) :=
  (ledger f).map fun (s,z) => ⟨s,z,f.move.date,readAt book z.current f.move.date⟩


structure Text (f : File) (book : Book α) (a : Report α) : Prop where
  facts : Facts f a.prior
  shift : a.acquired = successor a.prior f.move
  point : a.date = f.move.date
  due : a.terms.due = a.prior.current.terms.due
  other : a.terms.other = book (identify a.prior.current) f.move.date

theorem preserved {f : File} {s z : State} (h : ledger f = some (s,z)) (book : Book α) :
    readAt book z.current f.move.date = readAt book s.current f.move.date := by
  rw [((ledger_iff ..).mp h).2]
  rfl

theorem project_iff (f : File) (book : Book α) (a : Report α) :
    project f book = some a ↔ Text f book a := by
  constructor
  · intro ok
    obtain ⟨⟨s,z⟩,h,rfl⟩ := Option.map_eq_some.mp ok
    obtain ⟨g,w⟩ := (ledger_iff ..).mp h
    exact ⟨g,w,rfl,congrArg Terms.due (preserved h book),
      congrArg Terms.other (preserved h book)⟩
  · intro t
    have k := (ledger_iff ..).mpr ⟨t.facts,t.shift⟩
    unfold project
    rw [k]
    change some (Report.mk a.prior a.acquired f.move.date (readAt book a.acquired.current f.move.date)) = _
    rw [preserved k book,← t.point]
    have eq : readAt book a.prior.current a.date = a.terms := by
      rw [t.point,readAt,← t.due,← t.other]
    rw [eq]



inductive Outcome (α : Type) where
  | ordinary (a : Report α)
  | unverified
  | special (byRule : Route)
  deriving Repr, DecidableEq

def onRoute (f : File) (book : Book α) (v : Route) : Outcome α :=
  if v = .ordinary then
    match project f book with
    | some a => .ordinary a
    | none => .unverified
  else .special v

def answers (f : File) (book : Book α) (r : Rules) :=
  r.options.map (onRoute f book)

def Allowed (f : File) (book : Book α) (r : Rules) : Outcome α → Prop
  | .ordinary a => Compatible r .ordinary ∧ Text f book a
  | .unverified => Compatible r .ordinary ∧ ¬∃ s, Facts f s
  | .special v => v ≠ .ordinary ∧ Compatible r v

theorem noProject (f : File) (book : Book α) :
    project f book = none ↔ ¬∃ s, Facts f s := by
  simp only [← possible]
  cases h : ledger f with
  | none => simp [project,h]
  | some pair => obtain ⟨s,z⟩ := pair; simp [project,h]

theorem answers_iff (f : File) (book : Book α) (r : Rules) (y : Outcome α) :
    y ∈ answers f book r ↔ Allowed f book r y := by
  simp only [answers,List.mem_map,options_iff]
  cases y with
  | ordinary a =>
    simp only [Allowed,← project_iff]
    constructor
    · rintro ⟨v,u,e⟩
      unfold onRoute at e
      split at e
      · subst v
        cases k : project f book <;> simp [k] at e
        exact ⟨u,congrArg some e⟩
      · contradiction
    · rintro ⟨u,e⟩
      exact ⟨_,u,by simp [onRoute,e]⟩
  | unverified =>
    rw [Allowed,← noProject f book]
    constructor
    · rintro ⟨v,u,e⟩
      unfold onRoute at e
      split at e
      · subst v
        cases k : project f book
        · exact ⟨u,rfl⟩
        · simp [k] at e
      · contradiction
    · rintro ⟨u,e⟩
      exact ⟨_,u,by simp [onRoute,e]⟩
  | special v =>
    constructor
    · rintro ⟨w,u,e⟩
      unfold onRoute at e
      split at e
      · cases k : project f book <;> simp [k] at e
      · cases e; exact ⟨by assumption,u⟩
    · rintro ⟨n,u⟩
      exact ⟨_,u,by simp [onRoute,n]⟩


def decideAt (f : File) (book : Book α) (r : Rules) :=
  if r.presumption = .yes then project f book else none

theorem decide_iff (f : File) (book : Book α) (r : Rules) (a : Report α) :
    decideAt f book r = some a ↔ r.law = .no ∧ r.contract = .no ∧ Text f book a := by
  unfold decideAt
  simp only [certain_iff]
  split <;> simp_all [project_iff, ← and_assoc]

theorem exists_iff (f : File) (book : Book α) (r : Rules) (s : State) :
    (∃ a, decideAt f book r = some a ∧ a.prior = s) ↔
    r.law = .no ∧ r.contract = .no ∧ Facts f s := by
  constructor
  · rintro ⟨a,k,rfl⟩
    obtain ⟨l,c,t⟩ := (decide_iff ..).mp k
    exact ⟨l,c,t.facts⟩
  · rintro ⟨l,c,h⟩
    exact ⟨⟨s,successor s f.move,f.move.date,readAt book s.current f.move.date⟩,
      (decide_iff ..).mpr ⟨l,c,⟨h,rfl,rfl,rfl,rfl⟩⟩,rfl⟩

theorem sameTerms {f : File} {book : Book α} {r : Rules} {a : Report α}
    (ok : decideAt f book r = some a) :
    ledger f = some (a.prior,a.acquired) ∧ a.date = f.move.date ∧
    a.terms = readAt book a.prior.current f.move.date ∧
    a.terms = readAt book a.acquired.current f.move.date := by
  obtain ⟨_,_,h⟩ := (decide_iff ..).mp ok
  have k := (ledger_iff ..).mpr ⟨h.facts,h.shift⟩
  have eq : a.terms = readAt book a.prior.current f.move.date := by
    rw [readAt,←h.due,←h.other]
  exact ⟨k,h.point,eq,eq.trans (preserved k book).symm⟩

theorem empty_iff (f : File) (book : Book α) (r : Rules) :
    answers f book r = [] ↔ r.presumption = .conflict := by
  have nil : answers f book r = [] ↔ r.options = [] := by
    unfold answers
    cases r.options <;> simp
  rw [nil]
  obtain ⟨l,c,k⟩ := r
  cases l <;> cases c <;> cases k <;> decide

theorem singleton_iff (f : File) (book : Book α) (r : Rules) (a : Report α) :
    answers f book r = [.ordinary a] ↔ decideAt f book r = some a := by
  constructor
  · intro eq
    have forced : r.presumption = .yes := by
      apply (Evidence.certain_iff ..).mpr
      have mem : ∀ w ∈ r.options, w = .ordinary := by
        intro w m
        have included : onRoute f book w ∈ answers f book r := List.mem_map_of_mem _ m
        rw [eq] at included
        by_cases no : w = .ordinary
        · exact no
        simp [onRoute,no] at included
      constructor
      · have h : Outcome.ordinary a ∈ answers f book r := by simp [eq]
        obtain ⟨v,m,_⟩ := List.mem_map.mp h
        exact ⟨v,m⟩
      · exact fun w m => (beq_iff_eq ..).mpr (mem w m)
    obtain ⟨l,c⟩ := (certain_iff _).mp forced
    have t := (answers_iff f book r (.ordinary a)).mp (by simp [eq])
    exact (decide_iff ..).mpr ⟨l,c,t.2⟩
  · intro k
    obtain ⟨l,c,t⟩ := (decide_iff ..).mp k
    have o : r.options = [.ordinary] := by
      cases r with
      | mk a b j => simp only at l c; subst a; subst b; cases j <;> rfl
    simp [answers,o,onRoute,(project_iff ..).mpr t]

end Dogma.Cession.TermsAt
