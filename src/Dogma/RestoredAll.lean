import Dogma.RestitutionPower




set_option autoImplicit false
namespace Dogma.One.History.RestoredAll

inductive Status where
  | void | invalidated | contested | notEstablished
  deriving Repr, DecidableEq

structure File where
  d : Deal
  first : Person
  second : Person
  status : Status
  inKind : Option Bool
  events : List (Item Delivery)
  cut : Moment
  deriving Repr, DecidableEq

def visible (f : File) := f.events.filter fun x => x.time.through f.cut
def belongs (f : File) (x : Item Delivery) :=
  x.deal == f.d &&
  ((x.what.giver == f.first && x.what.recipient == f.second) ||
    (x.what.giver == f.second && x.what.recipient == f.first)) &&
  decide (0 < x.what.units)
def goods (f : File) := (visible f).filter (belongs f)

def ready (f : File) :=
  f.first != f.second && Trace.ordered (visible f) &&
  (f.status == .void || f.status == .invalidated) && f.inKind == some true

def Entitled (f : File) :=
  f.first ≠ f.second ∧ Trace.Admissible (visible f) ∧
    (f.status = .void ∨ f.status = .invalidated) ∧ f.inKind = some true

def Given (f : File) (x : Item Delivery) :=
  x ∈ f.events ∧ x.time.through f.cut = true ∧ x.deal = f.d ∧
    (x.what.giver = f.first ∧ x.what.recipient = f.second ∨
     x.what.giver = f.second ∧ x.what.recipient = f.first) ∧ 0 < x.what.units

def initial (f : File) : Option (List Bond) :=
  if ready f then some ((goods f).map Gain.restore) else none

theorem ready_iff (f) : ready f = true ↔ Entitled f := by
  simp [ready,Entitled,Trace.ordered_iff,and_assoc]

theorem given_iff (f x) : x ∈ goods f ↔ Given f x := by
  simp [goods,visible,belongs,List.mem_filter,Given,and_assoc]

theorem noAssumption (f) : (initial f).isSome = true ↔ Entitled f := by
  cases h : ready f <;> simp [initial,h,←ready_iff]

theorem restore_iff (f b) :
    (∃ bs, initial f = some bs ∧ b ∈ bs) ↔
    Entitled f ∧ ∃ x, Given f x ∧
      b = ⟨x.uid,x.deal,x.uid,.restitution,x.what.recipient,x.what.giver,
        .doAct,x.what.object,x.what.units⟩ := by
  by_cases h : ready f = true
  · simp [initial,h,List.mem_map,given_iff,←ready_iff,Gain.restore,eq_comm (a:=b)]
  · simp [initial,h,←ready_iff]

theorem order (f : File) (x : Item Delivery) (h : Entitled f) (g : Given f x) :
    Power.Source ⟨f.d,x,some true,some x⟩ f.cut ∧
    Gain.restore x ∈ Gain.restitute f.d true (goods f) := by
  have gx := (given_iff f x).mpr g
  obtain ⟨_,a,b,c,d⟩ := g
  have m : x.what.giver ≠ x.what.recipient := by
    rcases c with ⟨r,s⟩|⟨r,s⟩
    · rw [r,s]; exact h.1
    · rw [r,s]; exact Ne.symm h.1
  refine ⟨⟨rfl,rfl,b,a,m,d⟩,(Gain.restitution_iff ..).mpr ?_⟩
  exact ⟨x,gx,rfl,b,m,d,by simp [Gain.restore,b]⟩

theorem unique (f bs b c) (h : initial f = some bs)
    (hb : b ∈ bs) (hc : c ∈ bs) (i : b.source=c.source) : b=c := by
  obtain ⟨e,x,g,rfl⟩ := (restore_iff f b).mp ⟨bs,h,hb⟩
  obtain ⟨_,y,j,rfl⟩ := (restore_iff f c).mp ⟨bs,h,hc⟩
  have z : x=y := Trace.unique_id e.2.1
    (List.mem_filter.mpr ⟨g.1,g.2.1⟩) (List.mem_filter.mpr ⟨j.1,j.2.1⟩) i
  rw [z]

theorem count (f bs) (h : initial f = some bs) : bs.length = (goods f).length := by
  unfold initial at h
  split at h
  · cases h; simp
  · contradiction


theorem once (f bs) (h : initial f = some bs) (u v : List Bond) (b : Bond)
    (w : bs = u ++ b :: v) : ∀ c ∈ v, b.source ≠ c.source := by
  have a := (noAssumption f).mp (by rw [h]; rfl)
  have p := Trace.ordered_subset a.2.1 (belongs f)
  unfold initial at h
  rw [if_pos ((ready_iff f).mpr a)] at h
  have k : (goods f).map Gain.restore = u ++ b :: v := (Option.some.inj h).trans w
  suffices ∀ xs, Trace.Admissible xs → ∀ ys, xs.map Gain.restore = ys ++ b :: v →
      ∀ c ∈ v, b.source ≠ c.source from this _ p _ k
  intro xs adm
  induction adm with
  | nil =>
    intro ys z
    cases ys <;> simp at z
  | cons x rest _ ne ih =>
    intro ys z
    cases ys with
    | nil =>
      simp only [List.map,List.nil_append,List.cons.injEq] at z
      obtain ⟨rfl,rfl⟩ := z
      intro c hc
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
      exact (ne y hy).1
    | cons y ys =>
      simp only [List.map,List.cons_append,List.cons.injEq] at z
      exact ih ys z.2

end Dogma.One.History.RestoredAll
