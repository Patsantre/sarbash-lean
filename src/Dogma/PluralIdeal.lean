import Dogma.PluralReceipt



set_option autoImplicit false
namespace Dogma.Plural.External.Inside.Ideal
open Active

def eligible (r : Demand) (a : Nat) :=
  basis r=some a ∧ toAll r.x.c=true ∧ wholeThing (group r.x.c)=true ∧
    0<a ∧ ticks r.x.c r.d r.receiver=some a

def ready (r : Demand) (a : Nat) :=
  toAll r.x.c && wholeThing (group r.x.c) && decide (0<a) && ticks r.x.c r.d r.receiver==some a

def list (r : Demand) : Option Division.Sheet := do
  let a ← basis r
  if ready r a then Division.plan (forAmount r a) r.method r.stakes r.agreement else none

theorem fromReceipt (r u) : list r=some u ↔
    ∃ a,eligible r a ∧ Division.Planned (forAmount r a) r.method r.stakes r.agreement u := by
  simp only [list,bind,Option.bind_eq_some,←Division.plan_iff]
  apply exists_congr;intro a
  have t : eligible r a ↔ basis r=some a ∧ ready r a=true := by
    simp [eligible,ready,and_assoc]
  rw [t]
  cases ready r a <;> simp [and_assoc]

theorem entire (r a) (h : eligible r a) :
    satisfied r.x r.d r.receiver=true ∧
    ∀ v,Respects r.x (entries r.x r.d r.receiver) v →
      Portion.amount (Portion.receiver r.receiver) v a (entries r.x r.d r.receiver)=a := by
  obtain ⟨u,_,_,_,e⟩ := h
  obtain ⟨q,n,y,b⟩ := (Portion.characterized ..).mp u
  obtain rfl := Option.some.inj (y.symm.trans e)
  exact ⟨(sufficient ..).mpr ⟨q,n,y,(Portion.noExtra _ _ _ _ _ _ u y).2⟩,b⟩

theorem lawful (r u) (h : list r=some u) :
    ∃ a, eligible r a ∧ 0<u.scale ∧ u.rows.map Prod.fst=(file r.x.c).group.holders.ids ∧
      sum u.rows=a*u.scale ∧ Many.Distinct (u.rows.map Prod.fst) := by
  obtain ⟨z,e,g⟩ := (fromReceipt ..).mp h
  exact ⟨z,e,Division.specification g⟩

def share (r : Demand) (who : Person) : Option Ratio := do
  let table ← list r
  let n ← find table.rows who
  some ⟨n,r.x.c.scale*table.scale⟩

theorem item (r who y) : share r who=some y ↔
    ∃ u,list r=some u ∧ (who,y.total)∈u.rows ∧ y.count=r.x.c.scale*u.scale := by
  simp only [share,bind,Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨u,h,n,a,rfl⟩
    obtain ⟨_,_,_,_,_,q⟩ := lawful _ _ h
    exact ⟨u,h,(find_iff _ _ _ q).mp a,rfl⟩
  · rintro ⟨u,h,m,b⟩
    obtain ⟨_,_,_,_,_,q⟩ := lawful _ _ h
    exact ⟨u,h,_,(find_iff _ _ _ q).mpr m,by rw [←b]⟩

theorem equal (r who y) (k : source r.method r.stakes r.agreement=some none) :
    share r who=some y ↔ ∃ z,eligible r z ∧ who∈(file r.x.c).group.holders.ids ∧
     y.total=z ∧ y.count=r.x.c.scale*(file r.x.c).group.holders.ids.length := by
  rw [item]
  constructor
  · rintro ⟨u,h,m,n⟩
    obtain ⟨z,a,_,⟨_,rfl⟩|⟨_,_,g,_⟩⟩ := (fromReceipt ..).mp h
    · simp [Division.ordinary,equalTable,forAmount] at m
      obtain ⟨_,i,rfl,q⟩ := m
      exact ⟨z,a,i,q.symm,n⟩
    · simp [k] at g
  · rintro ⟨z,a,m,w,n⟩
    have f : Frame (file r.x.c) := ((JointDuty.determined_iff ..).mp a.2.1).1
    have f' : Frame (forAmount r z) := ⟨f.1,f.2.1,f.2.2.1,a.2.2.2.1⟩
    exact ⟨_,(fromReceipt ..).mpr ⟨z,a,f',Or.inl ⟨k,rfl⟩⟩,
      by simp [Division.ordinary,equalTable,forAmount,m,w],n⟩

theorem noRepeat (r : Demand) (j : Person) (x : fromAll r.x.c=true)
    (a : about r.x.c r.d r.receiver=true) (b : about r.x.c j r.receiver=true) :
    list r=list {r with d:=j} := by
  have e := Portion.samePool r.x r.d j r.receiver (Portion.receiver r.receiver) x a b
  simp only [list,basis,ready,forAmount,e,(samePayers _ _ _ _ x a b).2]

theorem noCut (r u) (yes : list r=some u) : Inside.sheet r=none := by
  obtain ⟨_,⟨a,_,whole,_⟩,_⟩ := (fromReceipt ..).mp yes
  simp [Inside.sheet,a,Inside.ready,whole]



def reimburse (r : Demand) (who : Person) :=
  if who=r.receiver then none else share r who

theorem due (r who y) : reimburse r who=some y ↔ who≠r.receiver ∧
    ∃ u,list r=some u ∧ (who,y.total)∈u.rows ∧ y.count=r.x.c.scale*u.scale := by
  by_cases t : who=r.receiver <;> simp [reimburse,t,item]

theorem equalDuty (r who y) (k : source r.method r.stakes r.agreement=some none) :
    reimburse r who=some y ↔ who≠r.receiver ∧
      eligible r y.total ∧ who∈(file r.x.c).group.holders.ids ∧
      y.count=r.x.c.scale*(file r.x.c).group.holders.ids.length := by
  by_cases t : who=r.receiver <;> simp [reimburse,t,equal _ _ _ k,and_assoc]
  constructor
  · rintro ⟨a,h,p,rfl,q⟩; exact ⟨h,p,q⟩
  · exact fun ⟨h,p,q⟩ => ⟨_,h,p,rfl,q⟩

end Dogma.Plural.External.Inside.Ideal
