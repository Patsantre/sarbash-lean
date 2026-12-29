import Dogma.PluralProjection
import Dogma.ActiveDivisionShares
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Plural.External.Inside
open Active




inductive When where | entire | soFar
  deriving Repr,DecidableEq

structure Demand where
  x : History
  d : Person
  receiver : Person
  whenPaid : When
  method : Method := .agreedOnly
  stakes : Table := []
  agreement : Arrangement
  deriving Repr,DecidableEq

def forHim (p : Person) (es : List Line) := es.filter fun e => e.source.what.recipient==p
def got (p : Person) (z : Statement) := total (forHim p z.credited)

def basis (r : Demand) :=
  Portion.read r.x r.d r.receiver (Portion.receiver r.receiver)

theorem previously (r z) (h : account r.x r.d r.receiver=some z) :
    basis r=some (got r.receiver z) := Portion.byStatement _ _ _ _ _ h

def ready (r : Demand) (a : Nat) :=
  toAll r.x.c && !wholeThing (group r.x.c) && decide (0<a) &&
    (r.whenPaid==.soFar || satisfied r.x r.d r.receiver)

def eligible (r : Demand) (a : Nat) :=
  basis r=some a ∧ toAll r.x.c=true ∧ wholeThing (group r.x.c)=false ∧
    0<a ∧ (r.whenPaid=.soFar ∨ satisfied r.x r.d r.receiver=true)

def forAmount (r : Demand) (a : Nat) := {file r.x.c with face:=a}

def sheet (r : Demand) : Option Division.Sheet := do
  let a ← basis r
  if ready r a then
    Division.plan (forAmount r a) r.method r.stakes r.agreement
  else none

theorem distributed (r u) : sheet r=some u ↔
    ∃ a,eligible r a ∧ Division.Planned (forAmount r a) r.method r.stakes r.agreement u := by
  simp only [sheet,bind,Option.bind_eq_some,←Division.plan_iff]
  apply exists_congr;intro a
  have t : eligible r a ↔ basis r=some a ∧ ready r a=true := by
    simp [eligible,ready,and_assoc]
  rw [t]
  cases ready r a <;> simp [and_assoc]

theorem follows (r u) (p : sheet r=some u) :
    ∃ a,eligible r a ∧ 0<u.scale ∧ u.rows.map Prod.fst=(file r.x.c).group.holders.ids ∧
       sum u.rows=a*u.scale ∧ Many.Distinct (u.rows.map Prod.fst) := by
  obtain ⟨a,e,h⟩ := (distributed ..).mp p
  exact ⟨a,e,Division.specification h⟩

theorem conserved (r u n) (p : sheet r=some u) (t : ticks r.x.c r.d r.receiver=some n) :
    ∃ a,a≤n ∧ sum u.rows=a*u.scale ∧
      ∀ v,Respects r.x (entries r.x r.d r.receiver) v →
        Portion.amount (Portion.receiver r.receiver) v n (entries r.x r.d r.receiver)=a := by
  obtain ⟨a,e,_,_,s,_⟩ := follows _ _ p
  obtain ⟨_,b,w,j⟩ := (Portion.characterized ..).mp e.1
  obtain rfl := Option.some.inj (w.symm.trans t)
  exact ⟨a,(Portion.noExtra _ _ _ _ _ _ e.1 w).1,s,j⟩

def part (r : Demand) (p : Person) : Option Ratio := do
  let y ← sheet r
  let n ← find y.rows p
  some ⟨n,r.x.c.scale*y.scale⟩

def reimburse (r : Demand) (p : Person) :=
  if p=r.receiver then none else part r p

theorem allocated (r p y) : part r p=some y ↔
    ∃ z,sheet r=some z ∧ (p,y.total)∈z.rows ∧ y.count=r.x.c.scale*z.scale := by
  have e (z) (g : sheet r=some z) : find z.rows p=some y.total ↔ (p,y.total)∈z.rows := by
    obtain ⟨_,_,_,_,_,w⟩ := follows _ _ g
    exact find_iff _ _ _ w
  simp only [part,bind,Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨z,h,n,x,rfl⟩
    obtain ⟨_,_,_,_,_,w⟩ := follows _ _ h
    exact ⟨z,h,(find_iff _ _ _ w).mp x,rfl⟩
  · rintro ⟨z,h,m,q⟩
    exact ⟨z,h,_,(e z h).mpr m,by rw [←q]⟩

theorem due (r p y) : reimburse r p=some y ↔ p≠r.receiver ∧ part r p=some y := by
  by_cases h : p=r.receiver <;> simp [reimburse,h]

theorem frame (r z) (h : eligible r z) : Frame (forAmount r z) := by
  have f : Frame (file r.x.c) := ((JointDuty.determined_iff ..).mp h.2.1).1
  exact ⟨f.1,f.2.1,f.2.2.1,h.2.2.2.1⟩

theorem ordinary (r p y) (k : source r.method r.stakes r.agreement=some none) :
    part r p=some y ↔ ∃ z,eligible r z ∧ p∈(file r.x.c).group.holders.ids ∧
     y.total=z ∧ y.count=r.x.c.scale*(file r.x.c).group.holders.ids.length := by
  rw [allocated]
  constructor
  · rintro ⟨u,h,m,n⟩
    obtain ⟨z,a,_,⟨_,rfl⟩|⟨_,_,g,_⟩⟩ := (distributed ..).mp h
    · simp [Division.ordinary,equalTable,forAmount] at m
      obtain ⟨_,i,rfl,q⟩ := m
      exact ⟨z,a,i,q.symm,n⟩
    · simp [k] at g
  · rintro ⟨z,a,m,w,n⟩
    exact ⟨_,(distributed ..).mpr ⟨z,a,frame _ _ a,Or.inl ⟨k,rfl⟩⟩,
      by simp [Division.ordinary,equalTable,forAmount,m,w],n⟩

theorem noDouble (r : Demand) (j : Person) (p : fromAll r.x.c=true)
    (a : about r.x.c r.d r.receiver=true) (b : about r.x.c j r.receiver=true) :
    sheet r=sheet {r with d:=j} := by
  have e := Portion.samePool r.x r.d j r.receiver (Portion.receiver r.receiver) p a b
  have f := (sameDue _ _ _ _ p a b).2
  simp only [sheet,basis,ready,forAmount,e,f]

theorem actuallyHim (p) (z : Statement) (e) : e∈forHim p z.credited ↔
    e∈z.credited ∧ e.source.what.recipient=p := by
  simp [forHim,List.mem_filter]

theorem allHis (p) (z : Statement) (h : ∀ e∈z.credited,e.source.what.recipient=p) :
    got p z=total z.credited := by
  have eq (es : List Line) (a : ∀ e∈es,e.source.what.recipient=p) : forHim p es=es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have i := ih (fun w m => a w (by simp [m]))
      unfold forHim at *
      simp [a e (by simp),i]
  rw [got,eq _ h]

theorem noExcess (x d p z) (h : account x d p=some z)
    (t : ∀ e∈z.credited,e.source.what.recipient=p) :
    got p z+z.balance=z.cap ∧ got p z+z.uncredited=gross (entries x d p) := by
  rw [allHis _ _ t]
  obtain ⟨a,b,_⟩ := reconciled _ _ _ _ h
  exact ⟨(Nat.add_comm ..).trans a,b⟩

end Dogma.Plural.External.Inside
