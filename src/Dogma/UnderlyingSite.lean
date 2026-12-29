import Dogma.UnderlyingGroundReview
import Dogma.Quality
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000
namespace Dogma.Backing.UnderlyingGround.OnSite
open Main




structure Record where
  matter : Dossier
  job : Nat
  rules : List Standard.Rule
  reading : Standard.Reading
  offer : Quality.Event

def order (r : Record) : Quality.Order :=
  ⟨r.matter.file.bond,r.matter.file.due,r.rules⟩

def ready (r : Record) :=
  let f := r.matter.file
  f.events.isEmpty && r.matter.scope == .full && f.bond.object == .work r.job &&
  f.bond.direct r.offer.act && f.bond.units == r.offer.act.what.units &&
  f.start.through r.offer.act.time && r.offer.act.time.through f.cut

def Proper (r : Record) :=
  let f := r.matter.file
  f.events = [] ∧ r.matter.scope = .full ∧ f.bond.object = .work r.job ∧
  Qualifies f.bond r.offer.act ∧ f.bond.units = r.offer.act.what.units ∧
  f.start.through r.offer.act.time = true ∧ r.offer.act.time.through f.cut = true

theorem ready_iff (r) : ready r = true ↔ Proper r := by
  have h (xs : List (Item Delivery)) : xs.isEmpty = true ↔ xs = [] := by
    cases xs <;> simp [List.isEmpty]
  simp [Proper,ready,h,direct_iff,and_assoc]

inductive Effect where
  | outside
  | offered
  | review
  | performed
  deriving DecidableEq, Repr

def effect (r : Record) : Effect :=
  if ready r then
    if r.offer.received then
      if (Quality.inspect r.reading (order r) r.offer).finished then .performed else .review
    else .offered
  else .outside

theorem performed (r) : effect r = .performed ↔
    Proper r ∧ Quality.Exact r.reading (order r) r.offer ∧ r.offer.received = true := by
  cases k : ready r <;> cases e : r.offer.received <;>
    simp [effect,←ready_iff,k,e,Quality.complete_iff]

theorem offered (r) : effect r = .offered ↔ Proper r ∧ r.offer.received = false := by
  cases k : ready r <;> cases e : r.offer.received <;>
    simp [effect,←ready_iff,k,e]
  split <;> simp

theorem review (r) : effect r = .review ↔
    Proper r ∧ ¬Quality.Exact r.reading (order r) r.offer ∧ r.offer.received = true := by
  cases k : ready r <;> cases e : r.offer.received <;>
    simp [effect,←ready_iff,k,e,Quality.complete_iff]

theorem outside (r) : effect r = .outside ↔ ¬ Proper r := by
  cases k : ready r <;> cases e : r.offer.received <;> simp [effect,←ready_iff,k,e]
  split <;> simp

def posted (r : Record) : Dossier :=
  {r.matter with file:={r.matter.file with events:=[r.offer.act]}}

def book (r : Record) : Option Dossier :=
  match effect r with
  | .performed => some (posted r)
  | .offered => some r.matter
  | .outside | .review => none

def Recorded (r : Record) (d : Dossier) :=
  Proper r ∧ ((r.offer.received = false ∧ r.matter = d) ∨
    (Quality.Exact r.reading (order r) r.offer ∧ r.offer.received = true ∧ posted r = d))

theorem book_iff (r d) : book r = some d ↔ Recorded r d := by
  have k : book r = some d ↔
      (effect r = .offered ∧ r.matter = d) ∨ (effect r = .performed ∧ posted r = d) := by
    cases h : effect r <;> simp [book,h]
  rw [k,performed,offered]
  simp only [Recorded,and_assoc,and_or_left]

def run (r : Record) (y : Protection) :=
  (book r).map fun d => inspect d y

theorem row_iff (r y p a) :
    (∃ rows, run r y = some rows ∧ (p,a) ∈ rows) ↔
      ∃ d, Recorded r d ∧ Explained d p ∧ entry d.file y = a := by
  simp only [run,Option.map_eq_some',←book_iff,←inspect_iff]
  constructor
  · rintro ⟨_,⟨d,x,rfl⟩,h⟩
    exact ⟨_,x,h⟩
  · rintro ⟨d,x,h⟩
    exact ⟨_,⟨d,x,rfl⟩,h⟩

theorem unchanged (r y z) :
    (run r y).map (List.map Prod.fst) = (run r z).map (List.map Prod.fst) := by
  cases h : book r <;> simp [run,h,projection]

end Dogma.Backing.UnderlyingGround.OnSite
