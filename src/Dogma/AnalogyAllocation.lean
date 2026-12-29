import Dogma.LastStep



set_option autoImplicit false
namespace Dogma.Priority.LastStep.Allocation
structure Matter where
  original : Bond
  issue : Key
  newKey : Key
  service : Key
  currency : Key
  quantity : Nat
  expense : Nat
  deriving DecidableEq, Repr

inductive Way where
  | provide | collect | sellerCost | buyerCost
  deriving DecidableEq, Repr

def choices := [Way.provide,.collect,.sellerCost,.buyerCost]

def duty (m : Matter) (a : Way) : Bond :=
  let b := m.original
  let z := {b with key:=m.newKey, basis:=.derived b.key, object:=.service m.service, units:=m.quantity, conduct:=.doAct}
  match a with
  | .provide => z
  | .collect => {z with debtor:=b.creditor, creditor:=b.debtor}
  | .sellerCost => {z with object:=.money m.currency, units:=m.expense}
  | .buyerCost => {z with debtor:=b.creditor, creditor:=b.debtor, object:=.money m.currency, units:=m.expense}

structure Reason where
  source : Matter
  position : Bond
  factor : Factor
  view : Evidence
  deriving DecidableEq, Repr

def relevant (m : Matter) (b : Bond) (f : Factor) (r : Reason) :=
  r.source==m && r.position==b && r.factor==f

def supported (m : Matter) (b : Bond) (rs : List Reason) :=
  [Factor.foundations,.meaning,.faith,.reason,.fairness].all fun f =>
    let hits := rs.filter (relevant m b f)
    !hits.isEmpty && hits.all (fun z => z.view==.yes)

def Grounds (m : Matter) (b : Bond) (rs : List Reason) :=
  ∀ f, (∃ z ∈ rs, z.source=m ∧ z.position=b ∧ z.factor=f) ∧
        ∀ z ∈ rs, z.source=m → z.position=b → z.factor=f → z.view=.yes

theorem support (m b rs) : supported m b rs=true ↔ Grounds m b rs := by
  have eq (f) : (!(rs.filter (relevant m b f)).isEmpty &&
       (rs.filter (relevant m b f)).all (fun z => z.view==.yes))=true ↔
       (∃ z ∈ rs, z.source=m ∧ z.position=b ∧ z.factor=f) ∧
       ∀ z ∈ rs, z.source=m → z.position=b → z.factor=f → z.view=.yes := by
    let xs := rs.filter (relevant m b f)
    have ne : (!xs.isEmpty)=true ↔ ∃ x, x ∈ xs := by
      cases xs with
      | nil => simp [List.isEmpty]
      | cons x ys => exact ⟨fun _ => ⟨x,by simp⟩,fun _ => rfl⟩
    rw [Bool.and_eq_true,ne]
    simp [xs,List.mem_filter,relevant,List.all_eq_true,and_assoc]
  rw [supported,List.all_eq_true]
  exact ⟨fun h f => (eq f).mp (h f (by cases f <;> simp)),fun h f _ => (eq f).mpr (h f)⟩

def earlier (d : File) : File :=
  {d with law:=fun i => {d.law i with principles:=.unknown}}

def start (d : File) (m : Matter) :=
  d.duty==m.original && d.kind==.supply && d.duty.conduct==.doAct &&
    d.duty.debtor != d.duty.creditor && d.duty.key != m.newKey &&
    decide (0<m.quantity) && decide (0<m.expense) &&
    consult (earlier d) (.other m.issue)==.reached .principles .unknown

theorem door (d m) : start d m=true ↔
    d.duty=m.original ∧ d.kind=.supply ∧ d.duty.conduct=.doAct ∧
    d.duty.debtor≠d.duty.creditor ∧ d.duty.key≠m.newKey ∧
    0<m.quantity ∧ 0<m.expense ∧ ordinary (d.law (.other m.issue)) ∧
    (d.law (.other m.issue)).similar=.missing := by
  cases k : d.kind with
  | named => simp [start,k]
  | supply =>
    have e : (earlier d).kind=.supply := k
    simp only [start,Bool.and_eq_true,beq_iff_eq,principles_iff _ _ _ e]
    simp [earlier,k,ordinary,GapsAbove,and_assoc]
end Dogma.Priority.LastStep.Allocation
