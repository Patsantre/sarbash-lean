import Dogma.VoluntaryBonusReturn





set_option autoImplicit false
namespace Dogma.Conditions.NoCoercion
open VoluntaryBonus





inductive Burden where
  | claim (payee : Person) (units : Nat)
  | expense (ordinary onRefusal : Nat)
  | lapse (right : Key)
  deriving DecidableEq, Repr



structure Rider where
  source : Key
  target : Bond
  onlyIn : Option Bool
  effect : Burden
  deriving DecidableEq, Repr




inductive Route where
  | principal (bonus : Bond)
  | term (clause : Clause)
  | extra (rule : Rider)
  deriving DecidableEq, Repr

structure Docket where
  sources : List Rider
  filed : Option (List Route)
  deriving DecidableEq, Repr


def code : Route → Key
  | .principal _ => 0
  | .term c => 2 * c.number + 1
  | .extra r => 2 * r.source + 2

def Declared (f : File) (ds : List Rider) : Route → Prop
  | .principal b => b = f.music.bonus
  | .term c => c ∈ f.clauses
  | .extra r => r ∈ ds

def enumerate (f : File) (ds : List Rider) : List Route :=
  .principal f.music.bonus :: (f.clauses.map Route.term ++ ds.map Route.extra)

theorem enumerate_iff (f : File) (ds : List Rider) (r : Route) :
    r ∈ enumerate f ds ↔ Declared f ds r := by
  cases r <;> simp [enumerate, Declared, Joint.append]

def Covered (f : File) (d : Docket) :=
  EventKeys.Unique (d.sources.map Rider.source) ∧
  ∃ rs, d.filed = some rs ∧ EventKeys.Unique (rs.map code) ∧
    ∀ r, r ∈ rs ↔ Declared f d.sources r



def check (f : File) (d : Docket) :=
  let expected := enumerate f d.sources
  match d.filed with
  | none => false
  | some rs => EventKeys.distinct (d.sources.map Rider.source) &&
      EventKeys.distinct (rs.map code) &&
      expected.all (fun r => decide (r ∈ rs)) &&
      rs.all (fun r => decide (r ∈ expected))

theorem check_iff (f : File) (d : Docket) : check f d = true ↔ Covered f d := by
  unfold check Covered
  cases d.filed with
  | none => simp
  | some rs =>
    simp only [Bool.and_eq_true, EventKeys.distinct_iff, List.all_eq_true,
      decide_eq_true_eq, enumerate_iff, Option.some.injEq]
    constructor
    · rintro ⟨⟨⟨a,b⟩,u⟩,v⟩
      exact ⟨a,rs,rfl,b,fun r => ⟨v r,u r⟩⟩
    · rintro ⟨a,_,rfl,b,h⟩
      exact ⟨⟨⟨a,b⟩,fun r => (h r).mpr⟩,fun r => (h r).mp⟩

def Valid (f : File) (d : Docket) := (∃ n, History f n) ∧ Covered f d

def validInput (f : File) (d : Docket) := ready f && check f d

theorem validInput_iff (f : File) (d : Docket) : validInput f d = true ↔ Valid f d := by
  rw [validInput, Bool.and_eq_true, check_iff]
  exact and_congr ⟨fun h => ⟨_,(ready_iff ..).mp ⟨h,rfl⟩⟩,
    fun ⟨_,h⟩ => ((ready_iff ..).mpr h).1⟩ Iff.rfl

def Adverse (b : Bond) : Burden → Prop
  | .claim k n => k ≠ b.debtor ∧ 0 < n
  | .expense a z => a < z
  | .lapse _ => True

def Applies (f : File) (x : Bool) (r : Rider) :=
  r.target = f.music.bonus ∧ (r.onlyIn = none ∨ r.onlyIn = some x) ∧
  Adverse f.music.bonus r.effect




def Arises (f : File) (ds : List Rider) (x : Bool) (r : Route) :=
  Declared f ds r ∧ x ∈ f.pass ∧
  match r with
  | .principal _ => f.step = .approval
  | .term c => f.step = .approval ∨ c.trigger = .refusal
  | .extra a => Applies f x a

def hurts (b : Bond) : Burden → Bool
  | .claim k n => k != b.debtor && n != 0
  | .expense a z => z - a != 0
  | .lapse _ => true

theorem hurts_iff (b : Bond) (u : Burden) : hurts b u = true ↔ Adverse b u := by
  cases u <;> simp [hurts,Adverse] <;> omega

def activated (f : File) (x : Bool) : Route → Bool
  | .principal _ => decide (0 < principal f x false)
  | .term c => fires f x c
  | .extra a => event f x (Music.liked f.music f.cut) && a.target == f.music.bonus &&
      (a.onlyIn == none || a.onlyIn == some x) && hurts f.music.bonus a.effect

theorem activated_iff {f : File} {n : Nat} (h : History f n)
    (ds : List Rider) (x : Bool) (r : Route) :
    (Declared f ds r ∧ activated f x r = true) ↔ Arises f ds x r := by
  cases r with
  | principal b =>
    have a : 0 < principal f x false ↔ x ∈ f.pass ∧ f.step = .approval := by
      have t : accrues f x (Music.liked f.music f.cut) false = true ↔
          x ∈ f.pass ∧ f.step = .approval := by simp [accrues_iff,h.approved]
      rw [← t,principal,h.amount]
      cases accrues f x (Music.liked f.music f.cut) false <;> simp [h.positive]
    simp [activated,Arises,a]
  | term c => simp only [activated,Arises,h.fires_iff]
  | extra a =>
    simp only [activated,Arises,event,h.approved,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,beq_iff_eq,hurts_iff,Applies,true_and,and_assoc]



def live (f : File) (d : Docket) (x : Bool) :=
  (d.filed.getD []).filter (activated f x)



def effects (f : File) (d : Docket) (x : Bool) : Option (List Route) :=
  if validInput f d then some (live f d x) else none

theorem live_iff {f : File} {d : Docket} (h : Valid f d) (x : Bool) (r : Route) :
    r ∈ live f d x ↔ Arises f d.sources x r := by
  obtain ⟨⟨_,hist⟩,_,rs,eq,_,full⟩ := h
  simp only [live,eq,Option.getD,List.mem_filter,full,activated_iff hist]

theorem effects_iff (f : File) (d : Docket) (x : Bool) (r : Route) :
    (∃ rs, effects f d x = some rs ∧ r ∈ rs) ↔ Valid f d ∧ Arises f d.sources x r := by
  unfold effects
  split
  · next a =>
    have h := (validInput_iff ..).mp a
    simp [h,live_iff h]
  · next a => simp [mt (validInput_iff ..).mpr a]



theorem effects_exact (f : File) (d : Docket) (x : Bool) :
    (∃ rs, effects f d x = some rs ∧ ∀ r, r ∈ rs ↔ Arises f d.sources x r) ↔ Valid f d := by
  constructor
  · rintro ⟨rs,q,_⟩
    unfold effects at q
    split at q
    · exact (validInput_iff ..).mp (by assumption)
    · contradiction
  · intro h
    exact ⟨_,by rw [effects,if_pos ((validInput_iff ..).mpr h)],live_iff h x⟩




inductive Channel where
  | bonus | otherClaim | consequence | unspecified
  deriving DecidableEq, Repr

def channel : Route → Channel
  | .principal _ => .bonus
  | .term c => match c.measure with
    | .penalty | .interest | .damages => .otherClaim
    | .suspension | .termination | .security => .consequence
    | .other _ => .unspecified
  | .extra r => match r.effect with
    | .claim .. => .otherClaim
    | .expense .. | .lapse _ => .consequence

def select (f : File) (d : Docket) (x : Bool) (c : Channel) :=
  (effects f d x).map (fun rs => rs.filter (fun r => channel r == c))

theorem select_iff (f : File) (d : Docket) (x : Bool) (c : Channel) (r : Route) :
    (∃ rs, select f d x c = some rs ∧ r ∈ rs) ↔
      Valid f d ∧ Arises f d.sources x r ∧ channel r = c := by
  rw [← and_assoc, ← effects_iff]
  unfold select
  cases effects f d x <;> simp [List.mem_filter]


def query (f : File) (d : Docket) (x : Bool) (r : Route) : Option Bool :=
  if decide (r ∈ d.filed.getD []) then
    (effects f d x).map (fun rs => decide (r ∈ rs))
  else none

theorem query_iff (f : File) (d : Docket) (x : Bool) (r : Route) (b : Bool) :
    query f d x r = some b ↔ Valid f d ∧ Declared f d.sources r ∧
      (b = true ↔ Arises f d.sources x r) := by
  by_cases h : Valid f d
  · have mem : r ∈ d.filed.getD [] ↔ Declared f d.sources r := by
      obtain ⟨_,_,rs,e,_,u⟩ := h
      rw [e]
      exact u r
    cases b <;> simp [query,effects,(validInput_iff ..).mpr h,h,mem,live_iff h]
  · simp [query,effects,validInput_iff,h]

theorem query_none_iff (f : File) (d : Docket) (x : Bool) (r : Route) :
    query f d x r = none ↔ ¬ (Valid f d ∧ Declared f d.sources r) := by
  constructor
  · rintro eq ⟨v,m⟩
    have q := (query_iff f d x r (activated f x r)).mpr
      ⟨v,m,by
        obtain ⟨⟨_,h⟩,_⟩ := v
        rw [← activated_iff h, and_iff_right m]⟩
    rw [eq] at q
    contradiction
  · intro h
    cases e : query f d x r with
    | none => rfl
    | some b =>
      obtain ⟨v,m,_⟩ := (query_iff ..).mp e
      exact False.elim (h ⟨v,m⟩)

end Dogma.Conditions.NoCoercion
