import Dogma.Negative


set_option autoImplicit false
namespace Dogma.Injury.Restraint.Again
open Redress
inductive Reading where | present | history deriving DecidableEq, Repr
structure Episode where
  id : Key
  dutyAt : Bond
  lot : Lot
  deriving DecidableEq, Repr
structure Suit where
  terms : Terms
  events : List Episode
  asked : Demand
  filed : Moment
  heard : Moment
  deriving DecidableEq, Repr

def gate (x : Suit) :=
  let t := x.terms
  Many.distinct (x.events.map Episode.id) && x.filed.through x.heard &&
  t.start.through x.filed && x.filed.earlier t.stop &&
  t.compatible==Evidence.yes && (duty t).matches x.asked

def now (v : Rule) (x : Suit) (e : Episode) :=
  injunction v x.terms e.lot x.filed x.heard

def thenBreach (v : Rule) (x : Suit) (e : Episode) :=
  verdict v x.terms e.lot x.filed x.heard

def qualifies (v : Rule) (r : Reading) (x : Suit) (e : Episode) :=
  e.dutyAt==duty x.terms &&
    (now v x e==Evidence.yes || (r==Reading.history && thenBreach v x e==Evidence.yes))

def reasons (v r) (x : Suit) :=
  if gate x then x.events.filter (qualifies v r x) else []

theorem why (v r x e) : e ∈ reasons v r x ↔
    Many.Distinct (x.events.map Episode.id) ∧ x.filed.through x.heard=true ∧
    x.terms.start.through x.filed=true ∧ x.filed.earlier x.terms.stop=true ∧
    x.terms.compatible=.yes ∧ x.asked=(duty x.terms).answer ∧
    e ∈ x.events ∧ e.dutyAt=duty x.terms ∧
    (now v x e=.yes ∨ r=.history ∧ thenBreach v x e=.yes) := by
  have eq : (duty x.terms).matches x.asked=true ↔ x.asked=(duty x.terms).answer := by
    cases x.asked
    simp [Bond.matches,Bond.answer,and_assoc]
    exact and_congr eq_comm (and_congr eq_comm (and_congr eq_comm (and_congr eq_comm eq_comm)))
  simp only [reasons,Price.on,gate,Bool.and_eq_true,eq,Many.distinct_iff,List.mem_filter,
    qualifies,Bool.or_eq_true,beq_iff_eq,and_assoc]

theorem ordinary (v x e) : e ∈ reasons v .present x ↔
    gate x=true ∧ e ∈ x.events ∧ e.dutyAt=duty x.terms ∧
      prohibit v x.terms e.lot x.filed x.heard x.asked=true := by
  have h : gate x=true → (duty x.terms).matches x.asked=true := fun a => (Bool.and_eq_true .. |>.mp a).2
  simp [reasons,Price.on,List.mem_filter,qualifies,now,prohibit,and_assoc]
  intro a _ _
  exact ⟨fun k => ⟨((led ..).mp k).1,h a,k⟩,fun k => k.2.2⟩

theorem contrast (v x e) :
    e ∈ reasons v .history x ∧ e ∉ reasons v .present x ↔
    gate x=true ∧ e ∈ x.events ∧ e.dutyAt=duty x.terms ∧
      thenBreach v x e=.yes ∧ now v x e≠.yes := by
  have w (r) : e ∈ reasons v r x ↔ gate x=true ∧ e ∈ x.events ∧ e.dutyAt=duty x.terms ∧
      (now v x e=.yes ∨ r=.history ∧ thenBreach v x e=.yes) := by
    simp only [reasons,Price.on,List.mem_filter,qualifies,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,and_assoc]
  rw [w,w]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,q⟩
    have m : now v x e≠.yes := fun z => q ⟨a,b,c,Or.inl z⟩
    exact ⟨a,b,c,(d.resolve_left m).2,m⟩
  · rintro ⟨a,b,c,d,m⟩
    exact ⟨⟨a,b,c,Or.inr ⟨rfl,d⟩⟩,fun z => m (z.2.2.2.resolve_right (by simp))⟩

theorem protective (v r x e) (noneYet : actual x.terms e.lot=false) :
    e ∈ reasons v r x ↔ gate x=true ∧ e ∈ x.events ∧ e.dutyAt=duty x.terms ∧
      now v x e=.yes := by
  have no : thenBreach v x e≠.yes := by
    intro k
    have a := ((sold ..).mp k).2.2.1
    rw [noneYet] at a;contradiction
  simp [reasons,Price.on,List.mem_filter,qualifies,no,and_assoc]
end Dogma.Injury.Restraint.Again
