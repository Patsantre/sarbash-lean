import Dogma.PluralRequests
import Dogma.PluralReceipt



set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Plural.External.Schedule.Sharing
open Active Inside

inductive Form where | divisible | ideal
  deriving Repr,DecidableEq

def basis (r : Inside.Demand) := watch r.x r.d r.receiver (Portion.receiver r.receiver)
def actual (r : Inside.Demand) (n : Nat) (z : View) :=
  credited r.x r.d r.receiver (Portion.receiver r.receiver) n z

def condition (f : Form) (r : Inside.Demand) (n : Nat) (z : View) (a : Nat) :=
  toAll r.x.c && decide (0<a) &&
    match f with
    | .ideal => wholeThing (group r.x.c) && a==n
    | .divisible => !wholeThing (group r.x.c) &&
      (r.whenPaid==.soFar || left r.x r.d r.receiver n z==0)

def Eligible (f : Form) (r : Inside.Demand) (n : Nat) (z : View) (a : Nat) :=
  a=actual r n z ∧ toAll r.x.c=true ∧ 0<a ∧
    match f with
    | .ideal => wholeThing (group r.x.c)=true ∧ a=n
    | .divisible => wholeThing (group r.x.c)=false ∧
      (r.whenPaid=.soFar ∨ n≤value (picked z.chosen) (entries r.x r.d r.receiver))

def table (f : Form) (r : Inside.Demand) (n : Nat) (z : View) :=
  let a := actual r n z
  if condition f r n z a then Division.plan (forAmount r a) r.method r.stakes r.agreement else none

theorem planned (f r n z u) : table f r n z=some u ↔ ∃ a,Eligible f r n z a ∧
    Division.Planned (forAmount r a) r.method r.stakes r.agreement u := by
  have h : condition f r n z (actual r n z)=true ↔ Eligible f r n z (actual r n z) := by
    cases f <;> simp [condition,Eligible,left,Nat.sub_eq_zero_iff_le,and_assoc]
  have e : table f r n z=some u ↔ Eligible f r n z (actual r n z) ∧
      Division.Planned (forAmount r (actual r n z)) r.method r.stakes r.agreement u := by
    simp only [table,←h,←Division.plan_iff]
    cases condition f r n z (actual r n z) <;> simp
  rw [e]
  exact ⟨fun b => ⟨_,b⟩,fun ⟨a,g,p⟩ => by have k := g.1;subst a;exact ⟨g,p⟩⟩

theorem conserved (f r n z u) (g : table f r n z=some u) :
    0<u.scale ∧ u.rows.map Prod.fst=(file r.x.c).group.holders.ids ∧
    Many.Distinct (u.rows.map Prod.fst) ∧ sum u.rows=actual r n z*u.scale ∧
    actual r n z≤n ∧
    actual r n z+credited r.x r.d r.receiver (fun w => !(Portion.receiver r.receiver w)) n z+
      left r.x r.d r.receiver n z=n := by
  obtain ⟨a,h,b⟩ := (planned ..).mp g
  obtain ⟨pos,m,s,d⟩ := Division.specification b
  rw [h.1] at s
  exact ⟨pos,m,d,s,(Portion.bound ..).1,conservation ..⟩

def share (f : Form) (r : Inside.Demand) (p : Person) (n : Nat) (z : View) : Option Ratio := do
  let u ← table f r n z
  let a ← find u.rows p
  some ⟨a,r.x.c.scale*u.scale⟩

def part (f : Form) (r : Inside.Demand) (p : Person) :=
  measuredAt r.x r.d r.receiver (share f r p)
def reimburse (f : Form) (r : Inside.Demand) (p : Person) :=
  if p=r.receiver then none else part f r p

theorem item (f r p n z y) : share f r p n z=some y ↔
    ∃ u,table f r n z=some u ∧ (p,y.total)∈u.rows ∧ y.count=r.x.c.scale*u.scale := by
  simp only [share,bind,Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨u,h,a,g,rfl⟩
    exact ⟨u,h,(find_iff _ _ _ (conserved _ _ _ _ _ h).2.2.1).mp g,rfl⟩
  · rintro ⟨u,h,m,b⟩
    exact ⟨u,h,_,(find_iff _ _ _ (conserved _ _ _ _ _ h).2.2.1).mpr m,by rw [←b]⟩

theorem due (f r p y) : reimburse f r p=some y ↔ p≠r.receiver ∧
    ∃ n,ticks r.x.c r.d r.receiver=some n ∧ Valid r.x ∧
      ∀ z,World r.x z → ∃ u,table f r n z=some u ∧
        (p,y.total)∈u.rows ∧ y.count=r.x.c.scale*u.scale := by
  by_cases h : p=r.receiver <;> simp [reimburse,h,part,measured_iff,item]

theorem ordinary (f r p n z y) (s : source r.method r.stakes r.agreement=some none) :
    share f r p n z=some y ↔ Eligible f r n z y.total ∧ p∈(file r.x.c).group.holders.ids ∧
      y.count=r.x.c.scale*(file r.x.c).group.holders.ids.length := by
  rw [item]
  constructor
  · rintro ⟨u,h,m,b⟩
    obtain ⟨a,e,_,⟨_,rfl⟩|⟨_,_,g,_⟩⟩ := (planned ..).mp h
    · simp [Division.ordinary,equalTable,forAmount] at m
      obtain ⟨_,i,rfl,q⟩ := m
      rw [←q]
      exact ⟨e,i,b⟩
    simp [s] at g
  · rintro ⟨a,m,b⟩
    have c : Frame (file r.x.c) := ((JointDuty.determined_iff ..).mp a.2.1).1
    have d : Frame (forAmount r y.total) := ⟨c.1,c.2.1,c.2.2.1,a.2.2.1⟩
    exact ⟨_,(planned ..).mpr ⟨_,a,d,Or.inl ⟨s,rfl⟩⟩,
      by simp [Division.ordinary,equalTable,forAmount,m],b⟩

theorem equalShare (f r p y) (s : source r.method r.stakes r.agreement=some none) :
    reimburse f r p=some y ↔ p≠r.receiver ∧
    ∃ n,ticks r.x.c r.d r.receiver=some n ∧ Valid r.x ∧
      ∀ z,World r.x z → Eligible f r n z y.total ∧ p∈(file r.x.c).group.holders.ids ∧
        y.count=r.x.c.scale*(file r.x.c).group.holders.ids.length := by
  simp only [due,←item,ordinary _ _ _ _ _ _ s]
end Dogma.Plural.External.Schedule.Sharing
