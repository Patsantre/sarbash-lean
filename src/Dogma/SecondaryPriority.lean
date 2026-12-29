import Dogma.SecondaryOwner



set_option autoImplicit false
namespace Dogma.Secondary.Special.Priority

inductive Source where | code | statute | regulation | contract
  deriving Repr, DecidableEq
inductive Topic where | procedure | amount | recourse | information
  deriving Repr, DecidableEq

structure Scope where
  deal : Deal
  debt : Key
  obligation : Key
  creditor : Person
  debtor : Person
  additional : Person
  deriving Repr, DecidableEq

def matter (a : Relation) : Scope :=
  let b := a.debt
  ⟨b.deal,b.key,b.source,b.creditor,b.debtor,a.additional⟩

inductive Procedure where
  | grant (key : Key)
  | assets (key : Key)
  | other (key : Key)
  deriving Repr, DecidableEq

structure Norm where
  id : Key
  rule : Procedure
  source : Source
  scope : Scope
  topic : Topic
  start : Moment
  finish : Moment
  governs : Evidence
  deriving Repr, DecidableEq

structure Review where
  a : Relation
  date : Moment
  norms : List Norm
  complete : Evidence
  deriving Repr, DecidableEq

def law (s : Source) := s==.code || s==.statute


def applies (r : Review) (n : Norm) :=
  law n.source && n.scope==matter r.a && n.topic==.procedure &&
  n.start.through r.date && r.date.through n.finish

def Covers (r : Review) (n : Norm) :=
  (n.source=.code ∨ n.source=.statute) ∧ n.scope=matter r.a ∧ n.topic=.procedure ∧
  n.start.through r.date=true ∧ r.date.through n.finish=true

theorem text (r n) : applies r n=true ↔ Covers r n := by
  simp [applies,Covers,law,and_assoc]

def known (r : Review) :=
  r.complete==.yes && Many.distinct (r.norms.map Norm.id) &&
    r.norms.all (fun n => n.start.through n.finish &&
      (!applies r n || n.governs==.yes || n.governs==.no))

def Complete (r : Review) :=
  r.complete=.yes ∧ Many.Distinct (r.norms.map Norm.id) ∧
    ∀ n∈r.norms,n.start.through n.finish=true ∧
      (Covers r n → n.governs=.yes ∨ n.governs=.no)

theorem determined (r) : known r=true ↔ Complete r := by
  have g (x : Bool) (e : Evidence) :
      (!x || e==.yes || e==.no)=true ↔ (x=true → e=.yes ∨ e=.no) := by
    cases x <;> cases e <;> decide
  simp only [known,Complete,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,List.all_eq_true,
    g,text,and_assoc]

def others (r : Review) := r.norms.filter fun n => applies r n && n.governs==.yes
def Displaces (r : Review) (n : Norm) :=
  n∈r.norms ∧ Covers r n ∧ n.governs=.yes

theorem inList (r n) : n∈others r ↔ Displaces r n := by
  simp [others,Displaces,text,List.mem_filter]

inductive Route where
  | ordinary
  | special (n : Norm)
  deriving Repr, DecidableEq

def select (r : Review) :=
  if known r then
    match others r with
    | [] => some Route.ordinary
    | [n] => some (Route.special n)
    | _ => none
  else none

theorem usual (r) : select r=some .ordinary ↔
    Complete r ∧ ¬∃ n,Displaces r n := by
  cases q : known r with
  | false => simp [select,q,←determined]
  | true =>
    simp only [select,←determined,q,if_true,true_and,←inList]
    cases others r with
    | nil => simp
    | cons n ns =>
      have j : ∃ t,t∈n::ns := ⟨n,by simp⟩
      cases ns <;> simp_all

theorem alone (r n) : select r=some (.special n) ↔
    Complete r ∧ others r=[n] := by
  cases k : known r with
  | false => simp [select,k,←determined]
  | true =>
    cases g : others r with
    | nil => simp [select,←determined,k,g]
    | cons m xs => cases xs <;> simp [select,←determined,k,g]

theorem authorized {r n} (h : select r=some (.special n)) :
    Displaces r n ∧ ∀ m,Displaces r m → m=n := by
  simp [←inList,((alone ..).mp h).2]

theorem ambiguous {r x y} (a : Displaces r x) (b : Displaces r y) (g : x≠y) :
    select r=none := by
  cases h : select r with
  | none => rfl
  | some k =>
    cases k with
    | ordinary => exact (((usual ..).mp h).2 ⟨x,a⟩).elim
    | special n =>
      have m := (authorized h).2
      exact (g ((m x a).trans (m y b).symm)).elim


def consult {α : Type} (r : Review) (general : α) (special : Norm → α) :=
  (select r).map fun k => (k,match k with
    | .ordinary => general
    | .special n => special n)

theorem fallback {α : Type} (r) (g : α) (f : Norm → α) (e : α) :
    consult r g f=some (.ordinary,e) ↔ Complete r ∧ (¬∃ n,Displaces r n) ∧ g=e := by
  rw [←and_assoc,←usual]
  cases q : select r with
  | none => simp [consult,q]
  | some k => cases k <;> simp [consult,q]

theorem overrideRule {α : Type} (r n) (g : α) (f : Norm → α) (e : α) :
    consult r g f=some (.special n,e) ↔ Complete r ∧ others r=[n] ∧ f n=e := by
  rw [←and_assoc,←alone]
  cases q : select r with
  | none => simp [consult,q]
  | some k =>
    cases k with
    | ordinary => simp [consult,q]
    | special z => simp [consult,q];rintro rfl;rfl

theorem noReturn {α : Type} (r n) (g g' : α) (f : Norm → α)
    (h : select r=some (.special n)) :
    consult r g f=some (.special n,f n) ∧ consult r g f=consult r g' f := by
  simp [consult,h]
end Dogma.Secondary.Special.Priority
