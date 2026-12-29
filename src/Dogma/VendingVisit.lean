import Dogma.Vending






set_option autoImplicit false
namespace Dogma.Timing.Vending.Visit

inductive Place where
  | machine (number : Key)
  | elsewhere
  deriving Repr, DecidableEq

structure Terms where
  order : Sale
  selected : Place
  paidAt : Place
  collectAt : Place
  stocked : Evidence
  booking : Bool
  specialPreparation : Bool
  expressMinutes : Option Nat
  deriving Repr, DecidableEq

def walkUp (a : Terms) (f : File) : Bool :=
  a.order == f.sale && a.selected == .machine f.sale.machineId &&
  a.paidAt == a.selected && a.collectAt == a.selected &&
  a.stocked == .yes && !a.booking && !a.specialPreparation && a.expressMinutes.isNone

def Ordinary (a : Terms) (f : File) :=
  a.order = f.sale ∧ a.selected = .machine f.sale.machineId ∧
  a.paidAt = .machine f.sale.machineId ∧ a.collectAt = .machine f.sale.machineId ∧
  a.stocked = .yes ∧ a.booking = false ∧ a.specialPreparation = false ∧ a.expressMinutes = none

theorem ordinary_iff (a f) : walkUp a f = true ↔ Ordinary a f := by
  have opt : a.expressMinutes.isNone = true ↔ a.expressMinutes = none := by
    cases a.expressMinutes <;> simp
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [walkUp,Ordinary,Bool.and_eq_true,beq_iff_eq,neg,opt,and_assoc]
  constructor <;> rintro ⟨b,c,p,q,s,r,t,e⟩ <;> exact ⟨b,c,by rw [p,c],by rw [q,c],s,r,t,e⟩

def Issued (f : File) (t : Moment) :=
  ∃ e ∈ f.outputs, e.time.through t = true ∧ Given f e

def Miss (f : File) (t : Moment) (k : Nat) :=
  f.payment.time.day + k < t.day ∧
    ∀ e ∈ f.outputs, e.time.through t = true → Given f e → f.payment.time.day + k < e.time.day

def Record (f : File) (t : Moment) :=
  f.complete = true ∧ f.sale.seller ≠ f.sale.buyer ∧ 0 < f.sale.price ∧
  f.payment.deal = f.sale.deal ∧ f.payment.what.sale = f.sale ∧
  f.payment.what.paid = f.sale.price ∧ f.payment.what.credited = true ∧
  f.payment.time.through t = true ∧ Trace.Admissible (seen f t) ∧
  ∀ e ∈ seen f t, e.uid ≠ f.payment.uid ∧ e.time ≠ f.payment.time

theorem ready_iff (f t k) : ready f t k = true ↔ Record f t ∧ 0 < k := by
  simp [ready,Record,Trace.ordered_iff,List.all_eq_true,and_assoc,and_left_comm,and_comm]

theorem check_iff (f t k z) : check f t (some k) = some z ↔
    Record f t ∧ 0 < k ∧ (z.delivered = true ↔ Issued f t) ∧ (z.missed = true ↔ Miss f t k) := by
  constructor
  · intro h
    have g := findings _ _ _ _ h
    have e : ready f t k = true := by
      simp only [check,Option.bind] at h
      split at h
      · assumption
      contradiction
    exact ⟨((ready_iff ..).mp e).1,((ready_iff ..).mp e).2,g⟩
  · rintro ⟨r,kp,u,v⟩
    have q : check f t (some k) = some (finding f t k) := by
      simp [check,(ready_iff ..).mpr ⟨r,kp⟩]
    obtain ⟨a,b⟩ := findings _ _ _ _ q
    have eq (x y : Bool) (h : x = true ↔ y = true) : x = y := by
      cases x <;> cases y <;> simp_all
    have x := eq _ _ (a.trans u.symm)
    have y := eq _ _ (b.trans v.symm)
    rw [q]
    have mk (p q : Finding) (i : p.delivered = q.delivered) (j : p.missed = q.missed) : p = q := by
      cases p; cases q; simp_all
    rw [mk _ _ x y]

def through : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) :: through n

def limits := through 29

theorem period (k) : k ∈ limits ↔ 0 < k ∧ k < 30 := by
  have aux (m : Nat) : k ∈ through m ↔ 0 < k ∧ k ≤ m := by
    induction m with
    | zero => simp [through]; omega
    | succ m ih => rw [through,List.mem_cons,ih]; omega
  rw [limits,aux]
  omega

def values : Option Finding → List Finding
  | none => []
  | some x => [x]

theorem in_values (x z) : z ∈ values x ↔ x = some z := by
  cases x <;> simp [values,eq_comm]

def answers (a : Terms) (f : File) (t : Moment) :=
  if walkUp a f then limits.bind fun k => values (check f t (some k)) else []

def Permitted (a : Terms) (f : File) (t : Moment) (z : Finding) :=
  Ordinary a f ∧ Record f t ∧ (z.delivered = true ↔ Issued f t) ∧
    ∃ k, 0 < k ∧ k < 30 ∧ (z.missed = true ↔ Miss f t k)

theorem exact (a f t z) : z ∈ answers a f t ↔ Permitted a f t z := by
  by_cases h : walkUp a f = true
  · simp only [answers,if_pos h,Joint.collect,in_values,period,check_iff,Permitted,
      (ordinary_iff ..).mp h,true_and]
    constructor
    · rintro ⟨k,⟨n,p⟩,r,_,u,v⟩
      exact ⟨r,u,k,n,p,v⟩
    · rintro ⟨r,u,k,n,p,v⟩
      exact ⟨k,⟨n,p⟩,r,n,u,v⟩
  · simp [answers,Permitted,← ordinary_iff,h]

theorem exists_iff (a f t) :
    (∃ z, z ∈ answers a f t) ↔ Ordinary a f ∧ Record f t := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨s,r,_⟩ := (exact ..).mp h
    exact ⟨s,r⟩
  · rintro ⟨s,r⟩
    have h : check f t (some 1) = some (finding f t 1) := by
      simp [check,(ready_iff ..).mpr ⟨r,(by decide : 0 < 1)⟩]
    obtain ⟨_,_,u,v⟩ := (check_iff ..).mp h
    exact ⟨_,(exact ..).mpr ⟨s,r,u,1,by decide,by decide,v⟩⟩

theorem half (a f t) (r : Record f t) (s : Ordinary a f)
    (h : f.payment.time.day + 30 ≤ t.day) (n : ¬Issued f t) (z) :
    z ∈ answers a f t ↔ z = ⟨false,true⟩ := by
  have m (k) (u : k < 30) : Miss f t k :=
    ⟨by omega,fun e i w g => (n ⟨e,i,w,g⟩).elim⟩
  rw [exact]
  constructor
  · rintro ⟨_,_,p,k,_,u,q⟩
    have j := q.mpr (m k u)
    have i : z.delivered = false := by simpa using (mt p.mp n)
    cases z
    simp_all only [Finding.mk.injEq,and_self]
  · rintro rfl
    exact ⟨s,r,by simp [n],1,by decide,by decide,by simp [m 1 (by decide)]⟩

end Dogma.Timing.Vending.Visit
