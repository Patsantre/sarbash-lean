import Dogma.SeriesDates
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Repeat.Common.Series.Dates
open Life Life.Ledger Revision Integrated

inductive Problem where
  | order (day next : Day)
  | journal (day : Day) (reason : Integrated.Error)
  | series (day : Day) (reason : Fault)
  | noReading (day : Day)
  | notHeld (earlier : Day)

def failure (i f d) :=
  match today i f d with
  | .error e => Problem.journal d e
  | .ok (.error e) => .series d e
  | .ok (.ok a) => if a.readings.isEmpty then .noReading d else .notHeld d




def pointOfFailure (i : Integrated.Request) (f : File) : List Day → Option Problem
  | [] => none
  | d::ds =>
    match pointOfFailure i f ds with
    | some e => some e
    | none =>
      match ds with
      | [] => if (solutions i f [d]).isEmpty then some (failure i f d) else none
      | n::ns =>
        if d≥n then some (.order d n)
        else if (solutions i f (d::n::ns)).isEmpty then some (failure i f d) else none

theorem shorter (i f d ds xs) (h : xs ∈ solutions i f (d::ds)) :
    ∃ t ∈ solutions i f ds, ∃ c, xs=c::t := by
  have p := (solutions_iff ..).mp h
  cases p with
  | cons _ _ _ q => exact ⟨_,(solutions_iff ..).mpr q,_,rfl⟩

theorem noEarlier (i f d n ns) (ge : n≤d) : solutions i f (d::n::ns)=[] := by
  cases k : solutions i f (d::n::ns) with
  | nil => rfl
  | cons x xs =>
    have h : x ∈ solutions i f (d::n::ns) := by rw [k];exact .head _
    cases (solutions_iff ..).mp h with
    | cons _ _ a b =>
      cases b with
      | cons _ _ _ _ => exact False.elim (Nat.not_lt.mpr ge (a _ (.head _)).1)

theorem nonempty (i f ds) :
    pointOfFailure i f ds=none ↔ solutions i f ds≠[] := by
  induction ds with
  | nil => simp [solutions,pointOfFailure]
  | cons d ds ih =>
    cases key : pointOfFailure i f ds with
    | some p =>
      have empty : solutions i f ds=[] := by
        cases g : solutions i f ds with
        | nil => rfl
        | cons y ys => exact False.elim (by have v := ih.mpr (by rw [g];simp);rw [key] at v;contradiction)
      have stop : solutions i f (d::ds)=[] := by
        cases g : solutions i f (d::ds) with
        | nil => rfl
        | cons y ys =>
          obtain ⟨t,m,_⟩ := shorter i f d ds y (by rw [g];exact .head _)
          rw [empty] at m
          contradiction
      simp [pointOfFailure,key,stop]
    | none =>
      rw [pointOfFailure,key]
      cases ds with
      | nil => cases v : solutions i f [d] <;> simp [v,List.isEmpty]
      | cons n ns =>
        by_cases ord : d≥n
        · simp [ord,noEarlier _ _ _ _ _ ord]
        cases v : solutions i f (d::n::ns) <;> simp [ord,v,List.isEmpty]

end Dogma.Repeat.Common.Series.Dates
namespace Dogma.Public
open Life Life.Ledger Revision Integrated Repeat.Common.Series

def checkDates (i : Integrated.Request) (f : File) (days : List Day) :=
  match Dates.pointOfFailure i f (days++[i.base.story.raw.asOf]) with
  | some e => Except.error e
  | none => Except.ok (evenings i f days)

theorem checkDates_iff (i f ds schedules) :
    checkDates i f ds=.ok schedules ↔ schedules=evenings i f ds ∧ schedules≠[] := by
  have v : Dates.pointOfFailure i f (ds++[i.base.story.raw.asOf])=none ↔ evenings i f ds≠[] :=
    Dates.nonempty ..
  cases e : Dates.pointOfFailure i f (ds++[i.base.story.raw.asOf]) with
  | none =>
    have non := v.mp e
    simp only [checkDates,e,Except.ok.injEq]
    exact ⟨fun h => ⟨h.symm,h ▸ non⟩,fun h => h.1.symm⟩
  | some p =>
    simp only [checkDates,e]
    constructor
    · intro h;contradiction
    rintro ⟨rfl,present⟩
    have w := v.mpr present
    rw [e] at w
    contradiction

theorem dates_exact (i f ds schedules) (ok : checkDates i f ds=.ok schedules) :
    schedules≠[] ∧ ∀ xs, xs ∈ schedules ↔ Dates.Agreed i f (ds++[i.base.story.raw.asOf]) xs := by
  obtain ⟨rfl,p⟩ := (checkDates_iff ..).mp ok
  exact ⟨p,evenings_iff i f ds⟩
end Dogma.Public
