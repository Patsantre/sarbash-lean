import Dogma.ImpedimentCredit
import Dogma.TreasuryTests
import Dogma.WindupLiquidity
import Dogma.MortalPool
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Dogma.Impediment.OffsetPrice.Tests
open Price Trials

def smaller (n : Nat) : Sale := {one n 5 with counter:={price with units:=120}}

theorem twoPrices :
    (one 12 5).counter.units=120000 ∧ (smaller 12).counter.units=120 ∧
    uncertain (smaller 12) lost t buyer harm=some (1,13) ∧
    award (smaller 12) lost t buyer harm 0=some 13 ∧
    award (smaller 12) lost t buyer harm 7=some 6 ∧
    award (smaller 12) lost t buyer harm 12=some 1 ∧
    award (smaller 12) lost t buyer harm 13=none ∧
    receipts (smaller 121) lost=⟨120,0,1⟩ ∧
    receipts (one 121 5) lost=⟨121,119879,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.OffsetPrice.Tests

namespace Dogma.Edict.Revival
theorem fixedOutput (v r f c s u b a)
    (h : output v r f c s=some (b,a,.fixed)) (later : s.through u=true) :
    output v r f c u=some (b,a,.fixed) := by
  obtain ⟨i,j,k,l,m,n,d⟩ := (answer ..).mp h
  obtain ⟨e,g,p⟩ := Prod.mk.inj d |>.imp_right Prod.mk.inj
  have after : c.through u=true := by
    rw [Moment.through_iff] at i later ⊢
    omega
  have done := stable v r f c s u p later
  have stays : finality v r f c u=.fixed := by
    rw [final_iff] at p ⊢
    cases y : eligible r f c s with
    | true => simp [mayMatter,learned y later]
    | false =>
      cases z : eligible r f c u
      · simpa only [mayMatter,y,z] using p
      · simp [mayMatter,z]
  exact (answer ..).mpr ⟨after,j,k,l,m,n,by rw [done,stays,e,←e,g]⟩
end Dogma.Edict.Revival

namespace Dogma.Edict.Treasury
inductive Problem where
  | conflictingOrder | shipment | outside | alreadyClosed
  deriving DecidableEq, Repr



def diagnose (a : Claim) (t : Moment) :=
  let f := a.caseFile
  let g := orderOf a
  let es := positions a t
  if !Revival.coherent f.events then some Problem.conflictingOrder
  else if !acceptable f.debt f.due (restrictions a t) es then some .shipment
  else if !g.scope.covers a.index then some .outside
  else if !Redress.Delay.openAt (calendar f.debt f.due es) a.index g.starts
    then some .alreadyClosed else none

theorem validHistory (a t) : diagnose a t=none ↔ history a t=true := by
  simp only [diagnose,history,Bool.and_eq_true]
  repeat' split
  all_goals simp_all

theorem diagnostic (v a t u y xs state) :
    consider v a t u y xs=.incompatibleDelivery state ↔
    diagnose a t≠none ∧ state=decided a t t := by
  rw [Ne,validHistory]
  cases h : history a t <;> simp [consider,h,eq_comm]

namespace Tests
open Export
def noIndex := {prior with shippedGoods:=[],index:=6}
theorem emptyList :
    ask noIndex=.incompatibleDelivery .restored ∧
    diagnose noIndex (day 20)=some .outside ∧
    diagnose refused (day 20)=some .shipment ∧
    diagnose prior (day 20)=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Edict.Treasury

namespace Dogma.Mortal.Pool
theorem risk (f a c s d l m p xs z) (h : check f a c s d l m p xs=some z) :
    z.creditor+z.unpaid+(a.value-a.consumed)=z.came.units+z.openPool ∧
    z.came.units-(a.value-a.consumed)≤z.creditor+z.unpaid ∧
    (z.openPool=0 → z.creditor+z.unpaid=z.came.units-(a.value-a.consumed)) := by
  have u := posted _ _ _ _ _ _ _ _ _ _ h
  omega
end Dogma.Mortal.Pool

namespace Dogma.Windup
theorem previouslyPaid (q p u) (h : asset q p u=true) (debt : 0<q.obligation.units) :
    ∃ e ∈ q.settled, Qualifies q.obligation e ∧ e.time.earlier p.transfer.time=true := by
  obtain ⟨r,_,_,_,d,_⟩ := (distributed ..).mp h
  cases k : q.settled with
  | nil =>
    simp [atClose,balance,k,volume,settle] at d
    omega
  | cons e es =>
    have m : e ∈ q.settled := by rw [k]; simp
    exact ⟨e,by simp,(r.2.2 e m).1,((surplus _ _ _ h).1 e m).1⟩

namespace Tests
theorem noInventedDebt :
    asset {enough with obligation:={enough.obligation with units:=0},settled:=[]}
      {transfer 7 with cash:=4} 1=true ∧
    asset {enough with settled:=[]} {transfer 7 with cash:=4} 1=false := by
  exact ⟨rfl,rfl⟩
end Tests
end Dogma.Windup
