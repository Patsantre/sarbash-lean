import Dogma.SeriesCalendar
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series.Dates.Calendar
open Life Life.Ledger Revision Integrated

def days (first : Day) : Nat → List Day
  | 0 => [first]
  | n+1 => first::days (first+1) n

theorem days_iff (first n d : Nat) : d ∈ days first n ↔ first≤d ∧ d≤first+n := by
  induction n generalizing first with
  | zero => simp [days];omega
  | succ n ih => simp only [days,List.mem_cons,ih];omega

def dates (i : Input) := days i.first (last i-i.first)
theorem dates_iff (i d) (ok : Valid i) : d ∈ dates i ↔ i.first≤d ∧ d≤last i := by
  rw [dates,days_iff,Nat.add_sub_of_le ok.1]

def daily (i : Input) (d : Day) :=
  Public.series (request i d) strict (present i.source i.file d)
def choices (i : Input) (d : Day) :=
  match daily i d with
  | .ok (.ok a) => a.readings
  | _ => []

theorem choices_iff (i d x) : x ∈ choices i d ↔
    ∃ a, daily i d=.ok (.ok a) ∧ x ∈ a.readings := by
  cases e : daily i d with
  | error _ => simp [choices,e]
  | ok u => cases u <;> simp [choices,e]

theorem endDay (i) (ok : Valid i) :
    daily i (last i)=Public.series i.source strict i.file := by
  rw [daily,sameFinal i ok]
  simp [present,last]

def join (i : Input) (d : Day) (later : List (List Page)) :=
  (choices i d).bind fun v =>
    (later.filter (fun tail => tail.all (compatible i.file d v))).map (fun tail => (d,v)::tail)

def all (i : Input) : List Day → List (List Page)
  | [] => [[]]
  | d::ds => join i d (all i ds)

inductive Coherent (i : Input) : List Day → List Page → Prop where
  | nil : Coherent i [] []
  | cons {d ds v rest} {a : Answer}
      (night : daily i d=.ok (.ok a)) (here : v ∈ a.readings)
      (links : ∀ q ∈ rest, d<q.1 ∧ ∀ x ∈ v.course, ∃ y ∈ q.2.course, Extends i.file x y)
      (later : Coherent i ds rest) : Coherent i (d::ds) ((d,v)::rest)

theorem all_iff (i ds xs) : xs ∈ all i ds ↔ Coherent i ds xs := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => .nil,fun _ => .head _⟩
    | cons => simp [all];intro h;cases h
  | cons d ds ih =>
    rw [all,join]
    simp only [Joint.collect,List.mem_map,List.mem_filter,List.all_eq_true,compatible,
      Bool.and_eq_true,decide_eq_true_eq,carries_iff,ih,choices_iff]
    constructor
    · rintro ⟨v,⟨a,ok,p⟩,tail,⟨k,m⟩,rfl⟩
      exact .cons ok p m k
    intro h
    cases h with
    | cons e a k s => exact ⟨_,⟨_,e,a⟩,_,⟨s,k⟩,rfl⟩

theorem preserved (i ds xs) (h : Coherent i ds xs) :
    xs.map Prod.fst=ds ∧ (∀ q ∈ xs, q.2 ∈ choices i q.1) ∧
    ∀ a ∈ xs, ∀ b ∈ xs, a.1<b.1 → carries i.file a.2 b.2=true := by
  induction h with
  | nil => simp
  | cons e p g _ ih =>
    refine ⟨by simp [ih.1],?_,?_⟩
    · intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact (choices_iff ..).mpr ⟨_,e,p⟩
      · exact ih.2.1 _ m
    intro a u b v lt
    rcases List.mem_cons.mp u with rfl|ma <;> rcases List.mem_cons.mp v with rfl|mb
    · exact False.elim (Nat.lt_irrefl _ lt)
    · exact (carries_iff ..).mpr (g _ mb).2
    · exact False.elim (Nat.lt_asymm (g _ ma).1 lt)
    exact ih.2.2 a ma b mb lt

theorem fixed (i ds) (h : ∀ d ∈ ds, active i d=i.source.base.offers) :
    all i ds=solutions i.source i.file ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have eq : request i d=onDay i.source d := by rw [request,h d (.head _)];rfl
    have k : choices i d=localVersions i.source i.file d := by
      simp only [choices,daily,eq,localVersions,today]
      cases Public.series (onDay i.source d) strict (present i.source i.file d) with
      | error _ => rfl
      | ok x => cases x <;> rfl
    rw [all,solutions,ih (fun u p => h u (.tail _ p)),join,k]
end Dogma.Repeat.Common.Series.Dates.Calendar
