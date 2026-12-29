import Dogma.NoCoercionInventory



set_option autoImplicit false
namespace Dogma.Conditions.NoCoercion
open VoluntaryBonus

def free (f : File) (d : Docket) : Option Bool :=
  if validInput f d then
    some (power f == some (.absolute f.music.bonus.debtor) &&
      worlds.all (fun x => (live f d x).isEmpty))
  else none

def Clear (f : File) (ds : List Rider) :=
  (∀ x, x ∈ f.pass) ∧ ∀ x r, ¬Arises f ds x r

def NoExtra (f : File) (ds : List Rider) :=
  ∀ x a, a ∈ ds → ¬Applies f x a

variable {f : File} {d : Docket} {n : Nat}

theorem free_none_iff (g : File) (p : Docket) :
    free g p = none ↔ ¬Valid g p := by simp [free,validInput_iff]

theorem empty_iff (h : Valid f d) (x : Bool) :
    (live f d x).isEmpty = true ↔ ∀ r, ¬Arises f d.sources x r := by
  simp only [← live_iff h x]
  cases live f d x with
  | nil => simp [List.isEmpty]
  | cons a t => exact ⟨fun bad => by contradiction,
      fun e => False.elim (e a (List.Mem.head _))⟩

theorem free_iff (g : File) (p : Docket) :
    free g p = some true ↔ Valid g p ∧ Clear g p.sources := by
  unfold free
  split
  · next a =>
    have v := (validInput_iff ..).mp a
    obtain ⟨_,h⟩ := v.1
    have u : (∀ x ∈ worlds, ∀ r, ¬Arises g p.sources x r) ↔
        ∀ x r, ¬Arises g p.sources x r :=
      ⟨fun t x => t x (exhaustive x),fun t x _ => t x⟩
    simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      power_iff, h.1, distinct_parties g h.2.1, empty_iff v, u, v, Clear, true_and]
  · next a => simp [mt (validInput_iff ..).mpr a]

theorem free_some_iff (g : File) (p : Docket) (b : Bool) :
    free g p = some b ↔ Valid g p ∧ (b = true ↔ Clear g p.sources) := by
  have yes := free_iff g p
  have missing := free_none_iff g p
  cases e : free g p with
  | none => simp [(free_none_iff ..).mp e]
  | some c =>
    have v : Valid g p := by
      by_cases h : Valid g p
      · exact h
      · rw [missing.mpr h] at e
        contradiction
    rw [e, Option.some.injEq, and_iff_right v] at yes
    rw [and_iff_right v,← yes]
    cases b <;> cases c <;> decide




theorem all_negative_iff (g : File) (p : Docket) :
    free g p = some true ↔
      power g = some (.absolute g.music.bonus.debtor) ∧
      ∀ x r, Declared g p.sources r → query g p x r = some false := by
  rw [free_iff,power_iff]
  constructor
  · rintro ⟨v,all,quiet⟩
    obtain ⟨_,h⟩ := v.1
    refine ⟨⟨h.1,distinct_parties _ h.2.1,all⟩,?_⟩
    intro x r m
    exact (query_iff ..).mpr ⟨v,m,by simp [quiet x r]⟩
  · rintro ⟨⟨_,_,all⟩,quiet⟩
    have v := ((query_iff ..).mp (quiet true (.principal g.music.bonus) rfl)).1
    refine ⟨v,all,?_⟩
    intro x r harm
    have bad := ((query_iff ..).mp (quiet x r harm.1)).2.2.mpr harm
    contradiction

theorem blocked_iff (g : File) (p : Docket) :
    free g p = some false ↔ Valid g p ∧
      ((∃ x, x ∉ g.pass) ∨ ∃ x r, Arises g p.sources x r) := by
  have why : ¬Clear g p.sources ↔ (∃ x, x ∉ g.pass) ∨ ∃ x r, Arises g p.sources x r := by
    by_cases h : ∀ x, x ∈ g.pass
    · have empty : ¬∃ x, x ∉ g.pass := fun ⟨x,no⟩ => no (h x)
      simp [Clear,h,empty]
    · have bad : ∃ x, x ∉ g.pass := by simpa using h
      simp [Clear,h,bad]
  rw [← why]
  have cases' : free g p = some false ↔
      free g p ≠ none ∧ free g p ≠ some true := by
    cases free g p with
    | none => simp
    | some b => cases b <;> decide
  rw [cases']
  simp only [Ne,free_none_iff,free_iff,Classical.not_not]
  exact ⟨fun ⟨v,e⟩ => ⟨v,fun c => e ⟨v,c⟩⟩,
    fun ⟨v,e⟩ => ⟨v,fun c => e c.2⟩⟩




theorem clear_iff (h : History f n) (ds : List Rider) :
    Clear f ds ↔ SafeRefusal f n ∧ NoExtra f ds := by
  rw [h.safe_iff,lastWord_iff]
  constructor
  · rintro ⟨all,zero⟩
    refine ⟨⟨⟨all,?_⟩,?_⟩,?_⟩
    · cases s : f.step with
      | instruction => rfl
      | approval =>
        exact False.elim (zero false (.principal f.music.bonus) ⟨rfl,all false,s⟩)
    · intro c m
      cases t : c.trigger with
      | breach => rfl
      | refusal => exact False.elim (zero true (.term c) ⟨m,all true,Or.inr t⟩)
    · exact fun x a m ap => zero x (.extra a) ⟨m,all x,ap⟩
  · rintro ⟨⟨⟨all,s⟩,needs⟩,quiet⟩
    refine ⟨all,?_⟩
    rintro x r ⟨m,_,t⟩
    cases r with
    | principal b => simp [s] at t
    | term c => simp [s,needs c m] at t
    | extra a => exact quiet x a m t

theorem bridge (g : File) (p : Docket) :
    free g p = some true ↔
      recognize g = some true ∧ Covered g p ∧ NoExtra g p.sources := by
  rw [free_iff,refusal_iff]
  constructor
  · rintro ⟨⟨⟨n,h⟩,v⟩,c⟩
    obtain ⟨s,z⟩ := (clear_iff h _).mp c
    exact ⟨⟨n,h,s⟩,v,z⟩
  · rintro ⟨⟨n,h,s⟩,v,z⟩
    exact ⟨⟨⟨n,h⟩,v⟩,(clear_iff h _).mpr ⟨s,z⟩⟩



theorem principal_iff (v : Valid f d) (k : Nat) (pos : 0 < k) :
    Music.collectible (reading f.step) f.music f.cut = some k ↔
      rest f = k ∧ query f d f.outside (.principal f.music.bonus) = some true := by
  obtain ⟨n,h⟩ := v.1
  have amount : Music.collectible (reading f.step) f.music f.cut =
      some (if f.step = .approval then n else 0) := music_bridge h.output
  rw [amount,query_iff,h.amount]
  cases s : f.step <;>
    simp [Arises,Declared,h.current,v,Nat.ne_of_lt pos,s]



theorem indirect_iff (v : Valid f d) (old : recognize f = some true) :
    free f d = some false ↔ ∃ x a, a ∈ d.sources ∧ Applies f x a := by
  obtain ⟨_,_,last,needs⟩ := (recognize_iff f).mp old
  obtain ⟨all,s⟩ := (lastWord_iff f).mp last
  rw [blocked_iff]
  constructor
  · rintro ⟨_,bad⟩
    rcases bad with ⟨x,no⟩ | ⟨x,r,m,_,t⟩
    · exact False.elim (no (all x))
    · cases r with
      | principal b => simp [s] at t
      | term c => simp [s,needs c m] at t
      | extra a => exact ⟨x,a,m,t⟩
  · rintro ⟨x,a,m,t⟩
    exact ⟨v,Or.inr ⟨x,.extra a,m,all x,t⟩⟩



theorem expense_iff (v : Valid f d) (old : recognize f = some true)
    (source a z : Nat) (x : Bool)
    (one : d.sources = [⟨source,f.music.bonus,some x,.expense a z⟩]) :
    (free f d = some false ↔ a < z) ∧
    (free f d = some true ↔ z ≤ a) ∧
    Music.collectible (reading f.step) f.music f.cut = some 0 := by
  obtain ⟨_,h,last,_⟩ := (recognize_iff f).mp old
  have step := ((lastWord_iff f).mp last).2
  refine ⟨?_,?_,?_⟩
  · rw [indirect_iff v old,one]
    simp [Applies,Adverse,eq_comm]
  · rw [bridge,one]
    simp [old,show Covered f d from v.2,NoExtra,Applies,Adverse,eq_comm]
  · rw [step]
    exact (Music.never_forced ..).mpr h.2.1



theorem one_more (v : Valid f d) (x : Bool) (pass : x ∈ f.pass) (src a : Nat)
    (m : (⟨src,f.music.bonus,some x,.expense a (a+1)⟩ : Rider) ∈ d.sources) :
    free f d = some false ∧
    ∃ rs, select f d x .consequence = some rs ∧
      .extra ⟨src,f.music.bonus,some x,.expense a (a+1)⟩ ∈ rs := by
  let r := Route.extra ⟨src,f.music.bonus,some x,.expense a (a+1)⟩
  have t : Arises f d.sources x r := ⟨m,pass,rfl,Or.inr rfl,Nat.lt_succ_self a⟩
  exact ⟨(blocked_iff ..).mpr ⟨v,Or.inr ⟨x,r,t⟩⟩,(select_iff ..).mpr ⟨v,t,rfl⟩⟩



def unrestricted (g : File) (p : Docket) : Evidence :=
  match free g p with
  | none => .unknown
  | some localOK => Evidence.conclude Evidence.unknown.options (fun more => localOK && !more)

theorem open_boundary (g : File) (p : Docket) :
    (unrestricted g p = .unknown ↔ free g p ≠ some false) ∧
    (unrestricted g p = .no ↔ free g p = some false) ∧ unrestricted g p ≠ .yes := by
  unfold unrestricted
  cases free g p with
  | none => decide
  | some b => cases b <;> decide




def Extended (g : File) (p : Docket) (extra : Bool → Key → Prop) :=
  Clear g p.sources ∧ ∀ x k, ¬extra x k

theorem extensions_iff (v : Valid f d) (b : Bool) :
    (unrestricted f d).allows b = true ↔
      ∃ extra, (b = true ↔ Extended f d extra) := by
  cases b with
  | false =>
    constructor
    · intro _
      exact ⟨fun _ k => k = 1, ⟨fun eq => by contradiction,
        fun t => False.elim (t.2 true 1 rfl)⟩⟩
    · intro _
      unfold unrestricted
      cases free f d with
      | none => rfl
      | some c => cases c <;> rfl
  | true =>
    have iff : (unrestricted f d).allows true = true ↔ free f d = some true := by
      have known := mt (free_none_iff f d).mp (fun a => a v)
      unfold unrestricted
      cases eq : free f d with
      | none => exact False.elim (known eq)
      | some c => cases c <;> decide
    rw [iff,free_iff]
    constructor
    · rintro ⟨_,clear⟩
      exact ⟨fun _ _ => False,⟨fun _ => ⟨clear,fun _ _ r => r⟩,fun _ => rfl⟩⟩
    · rintro ⟨_,both⟩
      exact ⟨v,(both.mp rfl).1⟩

end Dogma.Conditions.NoCoercion
