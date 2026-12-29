import Dogma.TrancheSelection
import Dogma.SeriesChannels
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Repeat.Slice.Resolution
open Life Life.Ledger Revision Integrated Common Series Series.Dates
open Series.Dates.Calendar (Scope)

structure Request where
  atDays : Calendar.Input
  sources : Scope
  order : Order
  method : Selection
  uniform : Option Path

structure Award where
  result : Series.Answer
  amounts : Finding
  allocation : Example
  schedules : List (List Page)

inductive Error where
  | outsideCosts | journal | series | noTable | noAllocation
  | evenings (issue : Calendar.Issue) | noCommon

def complete (q : Request) (d : Series.Answer) (a : Finding) (x : Example) : Except Error Award :=
  match Public.allEvenings q.atDays with
  | .error k => Except.error (Error.evenings k)
  | .ok ts =>
    let ys := ts.filter (Calendar.meets q.uniform)
    if ys.isEmpty then .error .noCommon else .ok (Award.mk d a x ys)

def permitted (q : Request) : Except Error Award :=
  if Calendar.allowedScope q.sources q.atDays then
    match Public.slices q.atDays.source strict q.atDays.file q.order with
    | .error _ => .error Error.journal
    | .ok (.error _) => .error .series
    | .ok (.ok (_,none)) => .error .noTable
    | .ok (.ok (d,some a)) =>
      match choose q.method a with
      | none => .error .noAllocation
      | some x => complete q d a x
  else .error .outsideCosts

def Schedules (q : Request) :=
  (Calendar.all q.atDays (Calendar.dates q.atDays)).filter (Calendar.meets q.uniform)

theorem complete_iff (q d a x u) :
    complete q d a x=.ok u ↔ Calendar.Valid q.atDays ∧ Schedules q≠[] ∧
    u=⟨d,a,x,Schedules q⟩ := by
  cases e : Public.allEvenings q.atDays with
  | error r =>
    have no : ¬(Calendar.Valid q.atDays ∧ Schedules q≠[]) := by
      rintro ⟨v,ne⟩
      have ex : Calendar.all q.atDays (Calendar.dates q.atDays)≠[] := by
        intro h;apply ne;simp [Schedules,h]
      have ok := (Public.allEvenings_iff ..).mpr ⟨v,ex,rfl⟩
      rw [e] at ok
      contradiction
    exact iff_of_false (by simp [complete,e]) (fun h => no ⟨h.1,h.2.1⟩)
  | ok ts =>
    obtain ⟨v,_,rfl⟩ := (Public.allEvenings_iff ..).mp e
    unfold complete
    rw [e]
    change (if (Schedules q).isEmpty then Except.error Error.noCommon else .ok (Award.mk d a x (Schedules q))) = .ok u ↔ _
    cases y : Schedules q <;> simp [List.isEmpty,y,v,eq_comm]

theorem permitted_iff (q u) :
    permitted q=.ok u ↔
    Calendar.Scoped q.sources q.atDays ∧
    Public.slices q.atDays.source strict q.atDays.file q.order=.ok (.ok (u.result,some u.amounts)) ∧
    choose q.method u.amounts=some u.allocation ∧ Calendar.Valid q.atDays ∧
    Schedules q≠[] ∧ u.schedules=Schedules q := by
  cases u with
  | mk d a x ts =>
    rw [←Calendar.scoped_iff]
    cases sc : Calendar.allowedScope q.sources q.atDays
    · simp [permitted,sc]
    cases p : Public.slices q.atDays.source strict q.atDays.file q.order with
    | error => simp [permitted,sc,p]
    | ok y =>
      cases y with
      | error => simp [permitted,sc,p]
      | ok y =>
        obtain ⟨d',_|a'⟩ := y
        · simp [permitted,sc,p]
        cases c : choose q.method a' with
        | none =>
          simp [permitted,p,sc,c]
          intro _ eq;rw [←eq,c];simp
        | some x' =>
          simp only [permitted,sc,if_true,p,c,complete_iff,Award.mk.injEq,true_and,
            Except.ok.injEq,Prod.mk.injEq,Option.some.injEq]
          constructor
          · rintro ⟨v,s,rfl,rfl,rfl,rfl⟩
            exact ⟨⟨rfl,rfl⟩,c,v,s,rfl⟩
          rintro ⟨⟨rfl,rfl⟩,k,v,s,rfl⟩
          rw [c] at k
          cases k
          exact ⟨v,s,rfl,rfl,rfl,rfl⟩

theorem schedules_iff (q u) (ok : permitted q=.ok u) (t : List Page) :
    t ∈ u.schedules ↔ Calendar.Coherent q.atDays (Calendar.dates q.atDays) t ∧
      Calendar.CanUse q.atDays q.uniform t := by
  obtain ⟨_,_,_,v,_,e⟩ := (permitted_iff ..).mp ok
  rw [e,Schedules,List.mem_filter,Calendar.all_iff]
  exact and_congr_right (fun h => Calendar.meets_iff _ _ v h _)
end Dogma.Repeat.Slice.Resolution
