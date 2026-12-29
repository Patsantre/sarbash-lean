import Dogma.OfferOutcome




set_option autoImplicit false
namespace Dogma.Foreign.PersonalInstruction
open Actor PersonalOffer

inductive Subject where
  | ordinary
  | legalAct (task : Key) (agent inName atExpenseOf : Person)
  | workBy (result : Key) (author : Person)
  deriving DecidableEq, Repr

inductive Authority where | statute | act | agreement
  deriving DecidableEq, Repr
def Authority.source : Authority → Source
  | .statute => .law
  | .act => .regulation
  | .agreement => .contract

inductive Role where | perform | receive
  deriving DecidableEq, Repr


structure Clause where
  debt : Bond
  origin : Authority
  role : Role
  named : Person
  deriving DecidableEq, Repr


structure Grant where
  debt : Bond
  issuer : Person
  nominee : Person
  start : Moment
  untilTime : Moment
  deriving DecidableEq, Repr



structure Obstacle where
  debt : Bond
  unable : Person
  interestOf : Person
  since : Moment
  ableAgain : Moment
  deriving DecidableEq, Repr

structure File where
  frame : Frame
  subject : Subject
  due : Moment
  cut : Moment
  replies : List (Item Response) := []

  trust : Evidence := .unknown
  clauses : List Clause := []
  grants : List Grant := []
  obstacles : List Obstacle := []
  threats : List Threat := []
  excuseDelay : Bool := false
  deriving DecidableEq, Repr

abbrev File.debt (f : File) := f.frame.principal
abbrev File.third (f : File) := f.frame.proposal.what.giver
abbrev File.offered (f : File) := f.frame.proposal.time

def mandate (f : File) :=
  let b := f.debt
  b.basis == .agreement && b.conduct == .doAct &&
    match b.object with
    | .service k => f.subject == .legalAct k b.debtor b.creditor b.creditor
    | _ => false

def Mandate (f : File) : Prop :=
  f.debt.basis = .agreement ∧ f.debt.conduct = .doAct ∧
  ∃ k, f.debt.object = .service k ∧
    f.subject = .legalAct k f.debt.debtor f.debt.creditor f.debt.creditor

theorem mandate_iff (f) : mandate f = true ↔ Mandate f := by
  cases h : f.debt.object <;> simp [mandate, Mandate, h, and_assoc]

def authorship (f : File) :=
  f.debt.conduct == .doAct &&
    match f.debt.object with
    | .work k => f.subject == .workBy k f.debt.debtor
    | _ => false

def Authorship (f : File) : Prop :=
  f.debt.conduct = .doAct ∧
  ∃ k, f.debt.object = .work k ∧ f.subject = .workBy k f.debt.debtor

theorem authorship_iff (f) : authorship f = true ↔ Authorship f := by
  cases h : f.debt.object <;> simp [authorship, Authorship, h]

def names (f : File) (c : Clause) :=
  c.debt == f.debt && c.role == .perform && c.named == f.debt.debtor

def Named (f : File) (c : Clause) : Prop :=
  c.debt = f.debt ∧ c.role = .perform ∧ c.named = f.debt.debtor

theorem names_iff (f c) : names f c = true ↔ Named f c := by
  simp [names, Named, and_assoc]

def consent (f : File) (t : Moment) (g : Grant) :=
  g.debt == f.debt && g.issuer == f.debt.creditor && g.nominee == f.third &&
  g.start.through t && t.earlier g.untilTime

def Consent (f : File) (t : Moment) (g : Grant) : Prop :=
  g.debt = f.debt ∧ g.issuer = f.debt.creditor ∧ g.nominee = f.third ∧
  g.start.through t = true ∧ t.earlier g.untilTime = true

theorem consent_iff (f t g) : consent f t g = true ↔ Consent f t g := by
  simp [consent, Consent, and_assoc]

def forced (f : File) (t : Moment) (o : Obstacle) :=
  o.debt == f.debt && o.unable == f.debt.debtor && o.interestOf == f.debt.creditor &&
  o.since.through t && t.through f.offered && f.offered.through f.due &&
  f.due.earlier o.ableAgain

def Forced (f : File) (t : Moment) (o : Obstacle) : Prop :=
  o.debt = f.debt ∧ o.unable = f.debt.debtor ∧ o.interestOf = f.debt.creditor ∧
  o.since.through t = true ∧ t.through f.offered = true ∧
  f.offered.through f.due = true ∧ f.due.earlier o.ableAgain = true

theorem forced_iff (f t o) : forced f t o = true ↔ Forced f t o := by
  simp [forced, Forced, and_assoc]



def empowered (f : File) (t : Moment) :=
  f.grants.any (consent f t) || f.obstacles.any (forced f t)

def AuthorityAt (f : File) (t : Moment) : Prop :=
  (∃ g ∈ f.grants, Consent f t g) ∨ (∃ o ∈ f.obstacles, Forced f t o)

theorem empowered_iff (f t) : empowered f t = true ↔ AuthorityAt f t := by
  simp [empowered, AuthorityAt, List.any_eq_true, consent_iff, forced_iff]



def entrusted (f : File) (d : Moment) :=
  mandate f && f.frame.remote && f.frame.intact && f.frame.directions.any fun z =>
    z.time.through d && instructs f.debt f.frame.proposal z && empowered f z.time

def Entrusted (f : File) (d : Moment) : Prop :=
  Mandate f ∧ Outsider f.frame ∧ f.frame.intact = true ∧
  ∃ z ∈ f.frame.directions, z.time.through d = true ∧
    Instruction f.debt f.frame.proposal z ∧ AuthorityAt f z.time

theorem entrusted_iff (f d) : entrusted f d = true ↔ Entrusted f d := by
  simp [entrusted, Entrusted, List.any_eq_true, instructions_iff, remote_iff,
    mandate_iff, empowered_iff, and_assoc]

theorem actualOrder {f d} (h : Entrusted f d) : Commissioned f.frame := by
  obtain ⟨_, _, i, z, hz, _, ins, _⟩ := h
  exact ⟨i, z, hz, ins⟩


def select (f : File) (d : Moment) : List Source :=
  [Source.law, .regulation, .contract, .essence].filter fun s =>
    (f.clauses.any fun c => names f c && c.origin.source == s) ||
    (s == .essence && (authorship f || (mandate f && !entrusted f d)))

def From (f : File) (d : Moment) (s : Source) : Prop :=
  (∃ c ∈ f.clauses, Named f c ∧ c.origin.source = s) ∨
  s = .essence ∧ (Authorship f ∨ (Mandate f ∧ ¬ Entrusted f d))

theorem source_iff (f d s) : s ∈ select f d ↔ From f d s := by
  have mem : s ∈ [Source.law, .regulation, .contract, .essence] := by cases s <;> decide
  simp only [select, List.mem_filter, mem, true_and, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, names_iff, authorship_iff, mandate_iff, From,
    Bool.not_eq_true', ← Bool.not_eq_true (b := entrusted f d), entrusted_iff]

def Personal (f : File) (d : Moment) : Prop :=
  (∃ c ∈ f.clauses, Named f c) ∨ Authorship f ∨ (Mandate f ∧ ¬ Entrusted f d)

theorem personal_iff (f d) : (∃ s, s ∈ select f d) ↔ Personal f d := by
  simp only [source_iff, From, Personal]
  constructor
  · rintro ⟨s, ⟨c, hc, n, _⟩ | ⟨_, k⟩⟩
    · exact .inl ⟨c, hc, n⟩
    · exact .inr k
  · rintro (⟨c, hc, n⟩ | k)
    · exact ⟨c.origin.source, .inl ⟨c, hc, n, rfl⟩⟩
    · exact ⟨.essence, .inr ⟨rfl, k⟩⟩

theorem clear_iff (f d) : select f d = [] ↔ ¬ Personal f d := by
  rw [← personal_iff]
  cases select f d <;> simp [exists_or]

theorem mandateDuty (f d) (h : Mandate f) :
    Personal f d ↔ (∃ c ∈ f.clauses, Named f c) ∨ ¬ Entrusted f d := by
  have other : ¬ Authorship f := by
    obtain ⟨k, e, _⟩ := h.2.2
    rintro ⟨_, j, p, _⟩
    rw [e] at p
    contradiction
  simp [Personal, h, other]


theorem change (f before after) (h : Mandate f) (prior : ¬ Entrusted f before) :
    Personal f before ∧
    (select f after = [] ↔ Entrusted f after ∧ ∀ c ∈ f.clauses, ¬ Named f c) := by
  rw [clear_iff, mandateDuty f before h, mandateDuty f after h]
  exact ⟨.inr prior, by simp [not_or, and_comm]⟩

theorem moneyDuty (f d k) (h : f.debt.object = .money k) :
    Personal f d ↔ ∃ c ∈ f.clauses, Named f c := by
  simp [Personal, Mandate, Authorship, h]

theorem trustIndependent (f : File) (d : Moment) (e : Evidence) :
    select {f with trust := e} d = select f d ∧
    mandate {f with trust := e} = mandate f ∧
    entrusted {f with trust := e} d = entrusted f d := ⟨rfl, rfl, rfl⟩

end Dogma.Foreign.PersonalInstruction
