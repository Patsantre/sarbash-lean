import Dogma.SeriesHolding
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Common.Series.Dates
open Life Life.Ledger Revision Integrated



def onDay (i : Integrated.Request) (d : Day) :=
  let h := i.base.story
  {i with base:={i.base with story:={h with raw:={h.raw with asOf:=d}}}}

def availableOn (i : Integrated.Request) (d : Day) (c : Pair.Cost) :=
  i.base.story.raw.events.any fun e => e.id==c.source && decide (e.day≤d)

def present (i : Integrated.Request) (f : File) (d : Day) :=
  if d=i.base.story.raw.asOf then f
  else {f with costs:=f.costs.filter (availableOn i d)}

theorem visible (i f d c) (early : d≠i.base.story.raw.asOf) :
    c ∈ (present i f d).costs ↔ c ∈ f.costs ∧
    ∃ e ∈ i.base.story.raw.events, e.id=c.source ∧ e.day≤d := by
  simp [present,early,List.mem_filter,availableOn,List.any_eq_true,Bool.and_eq_true]

def today (i : Integrated.Request) (f : File) (d : Day) :=
  Public.series (onDay i d) strict (present i f d)

def localVersions (i : Integrated.Request) (f : File) (d : Day) : List Version :=
  match today i f d with
  | .ok (.ok ok) => ok.readings
  | _ => []

theorem thisDay (i f d u) : u ∈ localVersions i f d ↔
    ∃ a, today i f d=.ok (.ok a) ∧ u ∈ a.readings := by
  cases h : today i f d with
  | error x => simp [localVersions,h]
  | ok r => cases r <;> simp [localVersions,h]

theorem finalDay (i : Integrated.Request) (f : File) :
    today i f i.base.story.raw.asOf=Public.series i strict f := by
  simp only [today,present,if_true]
  rfl

abbrev Page := Day × Version

def compatible (f : File) (d : Day) (v : Version) (later : Page) :=
  decide (d<later.1) && carries f v later.2

def solutions (i : Integrated.Request) (f : File) : List Day → List (List Page)
  | [] => [[]]
  | d::ds =>
    let later := solutions i f ds
    (localVersions i f d).bind fun v =>
      (later.filter (fun tail => tail.all (compatible f d v))).map (fun tail => (d,v)::tail)

inductive Agreed (i : Integrated.Request) (f : File) : List Day → List Page → Prop where
  | nil : Agreed i f [] []
  | cons {d ds v rest} {a : Answer}
    (night : today i f d=.ok (.ok a)) (here : v ∈ a.readings)
    (links : ∀ q ∈ rest, d<q.1 ∧ ∀ x ∈ v.course, ∃ y ∈ q.2.course, Extends f x y)
    (later : Agreed i f ds rest) : Agreed i f (d::ds) ((d,v)::rest)

theorem solutions_iff (i f ds xs) :
    xs ∈ solutions i f ds ↔ Agreed i f ds xs := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => .nil,fun _ => .head _⟩
    | cons => simp [solutions]; intro h; cases h
  | cons d ds ih =>
    rw [solutions]
    simp only [Joint.collect,List.mem_map,List.mem_filter,List.all_eq_true,compatible,
      Bool.and_eq_true,decide_eq_true_eq,carries_iff,ih,thisDay]
    constructor
    · rintro ⟨v,⟨a,ok,p⟩,tail,⟨last,meets⟩,rfl⟩
      exact .cons ok p meets last
    intro h
    cases h with
    | cons a p g last => exact ⟨_,⟨_,a,p⟩,_,⟨last,g⟩,rfl⟩

theorem pages (i f ds xs) (ok : Agreed i f ds xs) :
    xs.map Prod.fst=ds ∧ ∀ q ∈ xs, q.2 ∈ localVersions i f q.1 := by
  induction ok with
  | nil => simp
  | cons night mem _ _ ih =>
    refine ⟨by simp [ih.1],?_⟩
    intro q m
    rcases List.mem_cons.mp m with rfl|tail
    · exact (thisDay ..).mpr ⟨_,night,mem⟩
    exact ih.2 q tail

theorem stable (i f ds xs) (ok : Agreed i f ds xs) (a b : Page)
    (ma : a ∈ xs) (mb : b ∈ xs) (before : a.1<b.1) :
    carries f a.2 b.2=true := by
  induction ok with
  | nil => cases ma
  | cons _ _ forward _ ih =>
    rcases List.mem_cons.mp ma with rfl|ta <;> rcases List.mem_cons.mp mb with rfl|tb
    · exact False.elim (Nat.lt_irrefl _ before)
    · exact (carries_iff ..).mpr (forward _ tb).2
    · exact False.elim (Nat.lt_asymm (forward _ ta).1 before)
    exact ih ta tb

end Dogma.Repeat.Common.Series.Dates

namespace Dogma.Public
open Life Life.Ledger Revision Integrated Repeat.Common.Series
def evenings (i : Integrated.Request) (f : File) (first : List Day) :=
  Dates.solutions i f (first++[i.base.story.raw.asOf])

theorem evenings_iff (i f first xs) :
    xs ∈ evenings i f first ↔ Dates.Agreed i f (first++[i.base.story.raw.asOf]) xs :=
  Dates.solutions_iff ..

theorem onTwoDates (i f first xs) (h : xs ∈ evenings i f first)
    (a b : Dates.Page) (u : a ∈ xs) (v : b ∈ xs) (before : a.1<b.1)
    (x : Repeat.Common.Series.Entry) (m : x ∈ a.2.course) (p : Path)
    (pick : picked f x=some p) :
    ∃ y ∈ b.2.course, origin x=origin y ∧ picked f y=some p ∧
      x.history.cash.fromCreditor≤y.history.cash.fromCreditor ∧
      x.history.cash.fromDebtor≤y.history.cash.fromDebtor ∧
      x.history.returned≤y.history.returned ∧
      ∀ k ∈ x.history.actual.payments, k ∈ y.history.actual.payments :=
  Dates.choice f _ _ (Dates.stable _ _ _ _ ((evenings_iff ..).mp h) _ _ u v before) _ m p pick

end Dogma.Public
