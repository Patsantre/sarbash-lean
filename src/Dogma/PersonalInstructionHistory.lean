import Dogma.PersonalInstructionOffer
import Dogma.PersonalArt

set_option autoImplicit false
namespace Dogma.Foreign.PersonalInstruction
open Actor PersonalOffer



def Transfer (f : File) : Prop :=
  ∃ z ∈ f.frame.directions, Instruction f.debt f.frame.proposal z ∧ AuthorityAt f z.time

theorem transfer_iff (f) (r : Ready f) (m : Mandate f) :
    Entrusted f f.offered ↔ Transfer f := by
  constructor
  · rintro ⟨_, _, _, z, hz, _, i, a⟩
    exact ⟨z, hz, i, a⟩
  · rintro ⟨z, hz, i, a⟩
    exact ⟨m, r.2.2.1, r.2.1, z, hz, i.2.2.2.2.2.1, i, a⟩



theorem transition (f before) (r : Ready f) (m : Mandate f)
    (early : ∀ z ∈ f.frame.directions, before.earlier z.time = true) :
    Source.essence ∈ select f before ∧
    (Source.essence ∈ (tender f).selectPerson ↔ ¬ Transfer f) ∧
    (must .listed (tender f) = true ↔ Transfer f ∧ ∀ c ∈ f.clauses, ¬ Named f c) := by
  have prior : ¬ Entrusted f before := by
    rintro ⟨_, _, _, z, hz, d, _⟩
    have e := early z hz
    simp only [Moment.before_iff, Moment.through_iff] at e d
    omega
  refine ⟨(source_iff ..).mpr (.inr ⟨rfl, .inr ⟨m, prior⟩⟩), ?_, ?_⟩
  · change Source.essence ∈ select f f.offered ↔ _
    rw [source_iff, ← transfer_iff f r m]
    constructor
    · rintro (⟨c, _, _, eq⟩ | ⟨_, a | ⟨_, n⟩⟩)
      · cases ho : c.origin <;> simp [ho, Authority.source] at eq
      · obtain ⟨k, e, _⟩ := m.2.2
        obtain ⟨_, j, p, _⟩ := a
        rw [e] at p
        contradiction
      · exact n
    · exact fun n => .inr ⟨rfl, .inr ⟨m, n⟩⟩
  · rw [replacement f r m, transfer_iff f r m]

theorem selected_iff (f) : (tender f).selectPerson.isEmpty = false ↔ Personal f f.offered := by
  change (select f f.offered).isEmpty = false ↔ _
  rw [← personal_iff]
  cases select f f.offered <;> simp [List.isEmpty, exists_or]



def remains (f : File) (z : Result) :=
  z.due.isSome && !(tender f).selectPerson.isEmpty

def outstanding (f : File) : Option Bool := (read f).map (remains f)

theorem outstanding_iff (f z) (h : read f = some z) :
    outstanding f = some true ↔ Personal f f.offered ∧ z.seen ≠ some .accept := by
  have e := (joint _ _ h).2.2.2.2
  have due : z.due.isSome = true ↔ z.seen ≠ some .accept := by
    cases a : z.seen with
    | none => rw [a] at e; rw [show z = _ from e]; simp
    | some c =>
      rw [a] at e
      cases c with
      | accept => rw [show z = _ from e]; simp
      | decline => rcases e with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  rw [outstanding, h]
  change some (z.due.isSome && !(tender f).selectPerson.isEmpty) = some true ↔ _
  simp only [Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true', due, selected_iff, and_comm]


structure Finding where
  compulsory : Bool
  mayDecline : Bool
  response : Result
  stillPersonal : Bool
  deriving DecidableEq, Repr

def assess (f : File) : Option Finding :=
  (read f).map fun z =>
    ⟨must .listed (tender f), decide (Choice.decline ∈ options .listed (tender f)), z, remains f z⟩

def Conclusion (f : File) (a : Finding) : Prop :=
  Ready f ∧ (Basis f ∨ Personal f f.offered) ∧ available (tender f) f.cut f.replies = true ∧
  Observed f a.response.seen ∧ Effect f a.response.seen a.response ∧
  (a.compulsory = true ↔ Basis f ∧ ¬ Personal f f.offered) ∧
  (a.mayDecline = true ↔ Personal f f.offered) ∧
  (a.stillPersonal = true ↔ Personal f f.offered ∧ a.response.seen ≠ some .accept)

theorem assess_iff (f a) : assess f = some a ↔ Conclusion f a := by
  have left (z) (ok : read f = some z) :
      remains f z = true ↔ Personal f f.offered ∧ z.seen ≠ some .accept := by
    rw [← outstanding_iff f z ok, outstanding, ok]
    exact ⟨congrArg some, Option.some.inj⟩
  have agree {b c : Bool} {p : Prop} (u : b = true ↔ p) (v : c = true ↔ p) : b = c := by
    have hv := u.trans v.symm
    cases b <;> cases c <;> simp at hv ⊢
  have right (r : Ready f) :
      decide (Choice.decline ∈ options .listed (tender f)) = true ↔ Personal f f.offered := by
    rw [decide_eq_true_eq, (choices f r).1]
  rw [assess, Option.map_eq_some']
  constructor
  · rintro ⟨z, ok, rfl⟩
    obtain ⟨r, b, valid, _⟩ := (read_iff ..).mp ok
    obtain ⟨_, _, _, seen, e⟩ := joint f z ok
    exact ⟨r, b, valid, seen, e, must_iff f r, right r, left z ok⟩
  · obtain ⟨u, w, z, s⟩ := a
    rintro ⟨r, b, valid, seen, e, duty, decline, owed⟩
    have ok := (read_iff f z).mpr ⟨r, b, valid, z.seen, seen, e⟩
    refine ⟨z, ok, ?_⟩
    rw [Finding.mk.injEq]
    exact ⟨agree (must_iff f r) duty, agree (right r) decline, rfl, agree (left z ok) owed⟩



def illustration (f : File) (k : Key) :=
  let detail := Example.Example.mandate k (f.trust == .yes)
    (Evidence.ofOption (some (entrusted f f.offered)))
  let s := Example.Selection.mk f.debt f.debt.creditor f.debt.debtor f.third detail
  mandate f && inFull (tender f) && Example.story s (tender f)

theorem illustration_iff (f k) :
    illustration f k = true ↔
    Ready f ∧ Commissioned f.frame ∧ Mandate f ∧ f.debt.object = .service k ∧
    f.trust = .yes ∧ ¬ Entrusted f f.offered := by
  have ex : (Evidence.ofOption (some (entrusted f f.offered)) == .no) = true ↔
      ¬ Entrusted f f.offered := by
    rw [← entrusted_iff]
    cases entrusted f f.offered <;> decide
  have eq : (tender f).frame.principal = f.debt := rfl
  have actor : (tender f).frame.proposal.what.giver = f.third := rfl
  have order : (tender f).frame.assigned = true ↔ Commissioned f.frame := assigned_iff ..
  simp only [illustration, Example.story, Example.fits, Bool.and_eq_true,
    Bool.not_eq_true', eq, actor, ex, order, selected_iff, beq_iff_eq, mandate_iff,
    PersonalOffer.scope_iff, and_assoc, true_and]
  constructor
  · rintro ⟨m, u, a, t, n, o, _, e⟩
    exact ⟨((fullScope f).mp ⟨u, e⟩).1, o, m, a, t, n⟩
  · rintro ⟨r, o, m, a, t, n⟩
    have p : Personal f f.offered := .inr (.inr ⟨m, n⟩)
    obtain ⟨u, e⟩ := (fullScope f).mpr ⟨r, .inr p⟩
    exact ⟨m, u, a, t, n, o, p, e⟩



def histories (f : File) (g : Grant) (issued : Evidence) : List File :=
  issued.options.map fun b => if b then {f with grants := g :: f.grants} else f

def Compatible (f : File) (g : Grant) (issued : Evidence) (x : File) : Prop :=
  ((issued = .no ∨ issued = .unknown) ∧ x = f) ∨
  ((issued = .yes ∨ issued = .unknown) ∧ x = {f with grants := g :: f.grants})

theorem histories_iff (f g issued x) :
    x ∈ histories f g issued ↔ Compatible f g issued x := by
  cases issued <;> simp [histories, Evidence.options, Evidence.allows, Compatible,
    List.filter, eq_comm]

theorem possible_iff (f g issued a) :
    some a ∈ (histories f g issued).map assess ↔
    ∃ x, Compatible f g issued x ∧ Conclusion x a := by
  simp only [List.mem_map, histories_iff, assess_iff]

end Dogma.Foreign.PersonalInstruction
