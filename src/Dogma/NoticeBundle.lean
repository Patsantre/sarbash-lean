import Dogma.RepeatBasis




set_option autoImplicit false
namespace Dogma.Repeat.Immediate.Bundle

structure Rated where
  original : Message
  post : Bool
  delivery : Bool
  deriving DecidableEq, Repr

def Choices (t : Moment) (m : Message) (y : Rated) :=
  y.original=m ∧ (timely t m .dispatch).allows y.post=true ∧
    (timely t m .delivery).allows y.delivery=true

def complete (t : Moment) (m : Message) :=
  (timely t m .dispatch).options.bind fun a =>
    (timely t m .delivery).options.map fun b => Rated.mk m a b

theorem choices_iff (t m y) : y ∈ complete t m ↔ Choices t m y := by
  obtain ⟨x,u,v⟩ := y
  simp only [complete,Joint.collect,List.mem_map,Evidence.option_iff,Rated.mk.injEq,Choices]
  constructor
  · rintro ⟨a,g,b,k,rfl,rfl,rfl⟩;exact ⟨rfl,g,k⟩
  · rintro ⟨rfl,g,k⟩;exact ⟨u,g,v,k,rfl,rfl,rfl⟩

inductive Aligned (t : Moment) : List Message → List Rated → Prop where
  | nil : Aligned t [] []
  | cons {m ms y ys} : Choices t m y → Aligned t ms ys → Aligned t (m::ms) (y::ys)

def versions (t : Moment) : List Message → List (List Rated)
  | [] => [[]]
  | m::ms => (complete t m).bind fun y => (versions t ms).map (List.cons y)

theorem aligned_iff (t ms ys) : ys ∈ versions t ms ↔ Aligned t ms ys := by
  induction ms generalizing ys with
  | nil =>
    simp [versions]
    exact ⟨fun h => h.symm ▸ Aligned.nil,fun h => by cases h;rfl⟩
  | cons m ms ih =>
    simp only [versions,Joint.collect,choices_iff,List.mem_map,ih]
    constructor
    · rintro ⟨y,o,tail,p,rfl⟩;exact .cons o p
    · intro h;cases h with
      | cons a b => exact ⟨_,a,_,b,rfl⟩

theorem original {t ms ys} (h : Aligned t ms ys) : ys.map Rated.original=ms := by
  induction h with
  | nil => rfl
  | cons c _ ih => simp only [List.map,c.1,ih]

theorem consistent {t ms ys} (h : Aligned t ms ys) (y : Rated) (m : y ∈ ys) :
    Choices t y.original y := by
  induction h with
  | nil => cases m
  | cons c _ ih =>
    rcases List.mem_cons.mp m with rfl|b
    · rw [c.1]; exact c
    · exact ih b

def event (t k : Moment) (v : Trigger) (y : Rated) :=
  (act t y.original v).any fun x => x.time.earlier k
def grade (v : Trigger) (y : Rated) := match v with
  | .dispatch => y.post
  | .delivery => y.delivery
def occurred (t k : Moment) (v : Trigger) (ys : List Rated) := ys.any (event t k v)
def prompt (t k : Moment) (v : Trigger) (ys : List Rated) :=
  ys.any fun y => event t k v y && grade v y

theorem action (t k v ys) : occurred t k v ys=true ↔
    ∃ y ∈ ys, ∃ x, act t y.original v=some x ∧ x.time.earlier k=true := by
  have e (y) : event t k v y=true ↔
      ∃ x, act t y.original v=some x ∧ x.time.earlier k=true := by
    unfold event;cases act t y.original v <;> simp [Option.any]
  simp [occurred,List.any_eq_true,e]

theorem proved (t k v ys) : prompt t k v ys=true ↔
    ∃ y ∈ ys, grade v y=true ∧ ∃ x, act t y.original v=some x ∧ x.time.earlier k=true := by
  have e (y) : event t k v y=true ↔
      ∃ x, act t y.original v=some x ∧ x.time.earlier k=true := by
    unfold event;cases act t y.original v <;> simp [Option.any]
  simp only [prompt,List.any_eq_true,Bool.and_eq_true,e]
  constructor <;> rintro ⟨y,p,a,b⟩ <;> exact ⟨y,p,b,a⟩

theorem supplied {t ms ys} (h : Aligned t ms ys) (y) (hy : y ∈ ys) (v) :
    (timely t y.original v).allows (grade v y)=true := by
  have a := consistent h y hy
  cases v
  · exact a.2.1
  · exact a.2.2

theorem missed {s : Packet} {ys} (a : Aligned s.asOf (known s.asOf s.mail) ys) (k v)
    (h : s.outcome v=.missed) : prompt s.asOf k v ys=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  obtain ⟨y,p,g,_⟩ := (proved ..).mp b
  have m := List.mem_map_of_mem Rated.original p
  rw [original a] at m
  obtain ⟨m1,m2⟩ := List.mem_filter.mp m
  have u := supplied a y p v
  rw [g,((failure ..).mp h).2.2 _ m1 m2] at u
  contradiction

end Dogma.Repeat.Immediate.Bundle
