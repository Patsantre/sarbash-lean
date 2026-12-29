import Dogma.NamedRows
import Dogma.CommonCost



set_option autoImplicit false
namespace Dogma.Plural.ShareBack
open Passive

inductive Kind where
  | loan (principal : Nat) (terms : Key)
  | give (object : Nat)
  | work (result : Nat)
  | serve (service : Nat)
  deriving Repr, DecidableEq

abbrev Duties := List (Person × Kind)
inductive Pact where
  | price (amounts : Table)
  | personal (items : Duties)
  deriving Repr, DecidableEq

structure Accord where
  which : Key
  forDeal : Deal
  time : Moment
  payer : Person
  allAgreed : Bool
  pact : Pact
  deriving Repr, DecidableEq

inductive Terms where
  | ordinary
  | set (a : Accord)
  | unknown
  deriving Repr, DecidableEq

inductive Result where
  | outsideSingle
  | missing
  | termsUnknown
  | otherExpense
  | conflictingExpense
  | costs (parts : Table)
  | duties (items : Duties)
  deriving Repr, DecidableEq

def rightParties (f : File) (p : Person) (items : Duties) :=
  items.map Prod.fst == f.group.payers.ids.filter (fun x => x != p) &&
    items.all (fun i => match i.2 with
       | .loan n _ => decide (0 < n)
       | _ => true)

def concerns (f : File) (p : Person) (a : Accord) :=
  a.which == f.key && a.forDeal == f.deal && a.payer == p && a.allAgreed

def agreed (f : File) (p : Person) (t : Moment) (a : Accord) :=
  concerns f p a && a.time.through t

def effective (f : File) (p : Person) (t : Moment) : Terms → Option Terms
  | .set a =>
    if concerns f p a then some (if a.time.through t then .set a else .ordinary) else none
  | u => some u

theorem default_iff (f : File) (p : Person) (t : Moment) (u : Terms) :
    effective f p t u = some .ordinary ↔ u = .ordinary ∨ ∃ a, u = .set a ∧
      a.which = f.key ∧ a.forDeal = f.deal ∧ a.payer = p ∧ a.allAgreed = true ∧
      a.time.through t = false := by
  cases u with
  | set a => cases h : a.time.through t <;> simp [effective,concerns,h,and_assoc]
  | _ => simp [effective]

theorem effective_iff (f : File) (p : Person) (t : Moment) (u : Terms) (a : Accord) :
    effective f p t u = some (.set a) ↔
      u = .set a ∧ agreed f p t a = true := by
  cases u with
  | set b =>
    by_cases h : b = a
    · subst b
      cases k : a.time.through t <;> simp [effective,agreed,k]
    · cases k : b.time.through t <;> simp [effective,h,k]
  | _ => simp [effective]

def usually (f : File) (p : Person) (u : Terms) : Option Result :=
  match u with
  | .unknown => some .termsUnknown
  | .ordinary => (bill f p none).map Result.costs
  | .set a =>
    match a.pact with
    | .price xs => do
      let ys ← Named.arrange f.group.payers.ids xs
      (bill f p (some ys)).map Result.costs
    | .personal ds => do
      let ys ← Named.arrange (f.group.payers.ids.filter (fun x => x != p)) ds
      if rightParties f p ys then some (.duties ys) else none

def consequence (f : File) (p : Person) (t : Moment) (u : Terms) :=
  (effective f p t u).bind (usually f p)

theorem usually_cash (f : File) (p : Person) (u : Terms) (xs : Table) :
    usually f p u = some (.costs xs) ↔
      (u = .ordinary ∧ bill f p none = some xs) ∨
      ∃ a ys zs, u = .set a ∧ a.pact = .price ys ∧ Named.Same f.group.payers.ids ys zs ∧
        bill f p (some zs) = some xs := by
  have eq (o : Option Table) : o.map Result.costs = some (.costs xs) ↔ o = some xs := by
    cases o <;> simp
  cases u with
  | set a =>
    cases h : a.pact <;>
      simp [usually,h,bind,Option.bind_eq_some,eq,Named.arrange_iff]
  | _ => simp [usually,eq]

theorem cash_iff (f : File) (p : Person) (t : Moment) (u : Terms) (xs : Table) :
    consequence f p t u = some (.costs xs) ↔
      (effective f p t u = some .ordinary ∧ bill f p none = some xs) ∨
      ∃ a ys zs, u = .set a ∧ agreed f p t a = true ∧ a.pact = .price ys ∧
        Named.Same f.group.payers.ids ys zs ∧ bill f p (some zs) = some xs := by
  simp only [consequence,Option.bind_eq_some,usually_cash]
  constructor
  · rintro ⟨v,h,(⟨rfl,w⟩|⟨a,ys,zs,rfl,b,d,e⟩)⟩
    · exact .inl ⟨h,w⟩
    · exact .inr ⟨a,ys,zs,((effective_iff ..).mp h).1,((effective_iff ..).mp h).2,b,d,e⟩
  · rintro (⟨h,w⟩|⟨a,ys,zs,rfl,k,b,d,e⟩)
    · exact ⟨.ordinary,h,.inl ⟨rfl,w⟩⟩
    · exact ⟨.set a,(effective_iff ..).mpr ⟨rfl,k⟩,.inr ⟨a,ys,zs,rfl,b,d,e⟩⟩

theorem kinds (f : File) (p : Person) (t : Moment) (a : Accord) (xs : Duties) :
    consequence f p t (.set a) = some (.duties xs) ↔
      agreed f p t a = true ∧ ∃ ys, a.pact = .personal ys ∧
        Named.Same (f.group.payers.ids.filter (fun x => x != p)) ys xs ∧ rightParties f p xs = true := by
  have no (o : Option Table) : o.map Result.costs ≠ some (.duties xs) := by cases o <;> simp
  cases h : a.pact <;> cases k : concerns f p a <;> cases v : a.time.through t <;>
    simp [consequence,effective,h,k,v,agreed,usually,no,bind,Option.bind_eq_some,Named.arrange_iff]
  all_goals
    constructor
    · rintro ⟨ys,w,m⟩; split at m
      · cases m; exact ⟨w,by assumption⟩
      · contradiction
    · rintro ⟨w,m⟩; exact ⟨xs,w,by simp [m]⟩

def calculate (b : Debt) (p : Person) (t : Moment) (es : List Step)
    (expense : Evidence) (u : Terms) := do
  let z ← report b t es
  if !single b z p then some Result.outsideSingle
  else match expense with
    | .yes => consequence b.file p t u
    | .no => some .otherExpense
    | .conflict => some .conflictingExpense
    | .unknown => some .missing

theorem calculate_iff (b : Debt) (p : Person) (t : Moment) (es : List Step)
    (expense : Evidence) (u : Terms) (xs : Table) :
    calculate b p t es expense u = some (.costs xs) ↔
      Trace.Admissible es ∧ Ready b ∧ p ∈ b.file.group.payers.ids ∧
      b.file.face ≤ received b (Trace.snapshot es b.file.deal t) ∧
      sum (others p (process b (start b) (Trace.snapshot es b.file.deal t)).credits) = 0 ∧
      expense = .yes ∧ consequence b.file p t u = some (.costs xs) := by
  have h := single_iff b (Trace.snapshot es b.file.deal t) p
  have k : ∀ q : Prop, (Ready b ∧ p ∈ b.file.group.payers.ids ∧
      b.file.face ≤ received b (Trace.snapshot es b.file.deal t) ∧
      sum (others p (process b (start b) (Trace.snapshot es b.file.deal t)).credits) = 0) ∧ q ↔
      Ready b ∧ p ∈ b.file.group.payers.ids ∧
      b.file.face ≤ received b (Trace.snapshot es b.file.deal t) ∧
      sum (others p (process b (start b) (Trace.snapshot es b.file.deal t)).credits) = 0 ∧ q := by
    intro q; simp [and_assoc]
  rw [←k,←h,←Trace.ordered_iff]
  cases g : ready b <;> cases a : Trace.ordered es <;>
    cases d : single b (process b (start b) (Trace.snapshot es b.file.deal t)) p <;>
    cases expense <;> simp [calculate,report,bind,Option.bind,g,a,d]
  all_goals simp [single,g] at d

theorem expenseStates (b : Debt) (p : Person) (t : Moment) (es : List Step) (u : Terms)
    (z : Book) (r : report b t es = some z) (s : single b z p = true) :
    calculate b p t es .no u = some .otherExpense ∧
    calculate b p t es .conflict u = some .conflictingExpense ∧
    calculate b p t es .unknown u = some .missing ∧
    calculate b p t es .yes .unknown = some .termsUnknown := by
  simp [calculate,r,s,consequence,effective,usually,bind,Option.bind]

end Dogma.Plural.ShareBack
