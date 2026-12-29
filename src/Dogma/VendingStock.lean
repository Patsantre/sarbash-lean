import Dogma.VendingTimeAnswer




set_option autoImplicit false
namespace Dogma.Timing.Vending.Visit.Duty.Boundary.Stock

inductive Reading where
  | provenStock
  | purchase
  deriving Repr, DecidableEq

def WalkIn (a : Terms) (f : File) :=
  a.order=f.sale ∧ a.selected=.machine f.sale.machineId ∧
  a.paidAt=.machine f.sale.machineId ∧ a.collectAt=.machine f.sale.machineId ∧
  a.booking=false ∧ a.specialPreparation=false ∧ a.expressMinutes=none

def Applies (v : Reading) (a : Terms) (f : File) :=
  WalkIn a f ∧ (v=.provenStock → a.stocked=.yes)

def offer (v : Reading) (a : Terms) (f : File) :=
  a.order==f.sale && a.selected== .machine f.sale.machineId &&
  a.paidAt==a.selected && a.collectAt==a.selected &&
  !a.booking && !a.specialPreparation && a.expressMinutes.isNone &&
  (v== .purchase || a.stocked== .yes)

theorem scope (v a f) : offer v a f=true ↔ Applies v a f := by
  have opt : a.expressMinutes.isNone = true ↔ a.expressMinutes = none := by
    cases a.expressMinutes <;> simp
  have neg (x : Bool) : (!x)=true ↔ x=false := by cases x <;> decide
  have gate : (v== .purchase || a.stocked== .yes)=true ↔ (v=.provenStock → a.stocked=.yes) := by
    cases v <;> simp
  simp only [offer,Applies,WalkIn,Bool.and_eq_true,gate,beq_iff_eq,neg,opt,and_assoc]
  constructor <;> rintro ⟨h,k,r,s,e,u,i,j⟩ <;> exact ⟨h,k,by rw [r,k],by rw [s,k],e,u,i,j⟩

def answer (v : Reading) (a : Terms) (f : File) (t : Moment) :
    Option (Award × Option Observation) :=
  if offer v a f && entitled f t then
    some (⟨a.order,.fewMinutesAfter f.payment.uid f.payment.time⟩,
      if ready f t 1 then some (assess f t) else none)
  else none

theorem ordered (v a f t d y) : answer v a f t=some (d,y) ↔
    Applies v a f ∧ Paid f t ∧ d.sale=f.sale ∧
    d.term=.fewMinutesAfter f.payment.uid f.payment.time ∧
    (if ready f t 1 then some (assess f t) else none)=y := by
  unfold answer
  split
  · next h =>
    obtain ⟨i,k⟩ := (Bool.and_eq_true ..).mp h
    have p := (scope ..).mp i
    cases d
    simp only [p,(paid_iff ..).mp k,p.1.1,true_and,Option.some.injEq,
      Prod.mk.injEq,Award.mk.injEq,and_assoc]
    exact ⟨fun ⟨x,y,z⟩ => ⟨x.symm,y.symm,z⟩,fun ⟨x,y,z⟩ => ⟨x.symm,y.symm,z⟩⟩
  · next h =>
    exact ⟨fun i => by contradiction,fun ⟨i,j,_⟩ => (h ((Bool.and_eq_true ..).mpr
      ⟨(scope ..).mpr i,(paid_iff ..).mpr j⟩)).elim⟩

theorem missing (v a f t) : answer v a f t=none ↔ ¬ (Applies v a f ∧ Paid f t) := by
  simp [answer,scope,paid_iff]

theorem limited (v a f t d) : answer v a f t=some (d,none) ↔
    Applies v a f ∧ Paid f t ∧ d.sale=f.sale ∧
    d.term=.fewMinutesAfter f.payment.uid f.payment.time ∧ ¬ Record f t := by
  rw [ordered]
  simp [ready_iff,and_assoc]

theorem seen (v a f t d z) : answer v a f t=some (d,some z) ↔
    Applies v a f ∧ Record f t ∧ d.sale=f.sale ∧
    d.term=.fewMinutesAfter f.payment.uid f.payment.time ∧
    (z.issued=true ↔ Issued f t) ∧ Supports f t z.delay := by
  rw [ordered]
  by_cases r : Record f t
  · have g : ready f t 1=true := (ready_iff ..).mpr ⟨r,by decide⟩
    simp [g,r,known f t r,verdict r,and_assoc]
  · simp [ready_iff,r]

theorem original (a f t) : answer .provenStock a f t=consult a f t := by
  have eq : offer .provenStock a f=walkUp a f := by
    apply Bool.eq_iff_iff.mpr
    rw [scope,ordinary_iff]
    simp only [Applies,WalkIn,Ordinary,true_implies,and_assoc,and_comm,and_left_comm]
  unfold answer consult require
  rw [eq]
  split <;> rfl

theorem separate (a f t) : answer .purchase a f t ≠ consult a f t ↔
    WalkIn a f ∧ Paid f t ∧ a.stocked ≠ .yes := by
  by_cases h : a.stocked=.yes
  · have same : offer .purchase a f = offer .provenStock a f := by simp [offer,h]
    rw [← original]
    simp [answer,h,same]
  have blocked : consult a f t=none := (outside ..).mpr (fun u => h u.1.2.2.2.2.1)
  rw [blocked,Ne,missing]
  simp [Applies,h]

theorem stockFree (a f t s) : answer .purchase {a with stocked:=s} f t = answer .purchase a f t := by
  simp [answer,offer]

theorem thirty {a f t} (s : WalkIn a f) (r : Record f t)
    (h : f.payment.time.day+30 ≤ t.day) (n : ¬ Issued f t) :
    answer .purchase a f t = some (⟨f.sale,.fewMinutesAfter f.payment.uid f.payment.time⟩,
      some ⟨false,.late⟩) := by
  refine (seen ..).mpr ⟨⟨s,by simp⟩,r,rfl,rfl,by simp [n],(high ..).mpr ?_⟩
  exact ⟨by omega,fun e p u v => (n ⟨e,p,u,v⟩).elim⟩

end Dogma.Timing.Vending.Visit.Duty.Boundary.Stock
