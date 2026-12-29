import Dogma.FactoryRangePlan





set_option autoImplicit false
namespace Dogma.Injury.Production.FactoryRange
open Plan
open Supply (File good full resources assess)



def actual (f : File) := solve f.seen f.pact f.equipment f.job


def forecast (f : File) (d : Moment) :=
  evaluate f.job f.seen f.pact (resources f) [] (full f) d f.ordinary

def amount : Assessment → Option Nat
  | .supported n => some n
  | _ => none



def loss (f : File) : Option Nat :=
  match actual f with
  | .ready _ => none
  | .shortage d =>
    if good f && f.missing == Supply.Need.machine && volume f.duty d f.delivery == 0 &&
        assess f d == Assessment.prevented d then amount (forecast f d)
    else none

def Minimum (f : File) (n : Nat) : Prop :=
  Value.reaches f.ordinary n ∧ ∀ k, Value.reaches f.ordinary k → n ≤ k

def Terms (f : File) : Prop :=
  good f = true ∧ f.missing = .machine ∧ full f = true ∧ f.tradeKnown.through f.seen = true

def Without (f : File) : Prop := ∀ cs, ¬ Covers f.seen f.pact f.equipment f.job cs
def With (f : File) : Prop := ∃ cs, Covers f.seen f.pact (resources f) f.job cs


def Absent (f : File) : Prop :=
  ∀ d, during f.job d = true → Received f.duty d f.delivery 0

theorem window (f : File) (g : good f = true) :
    f.due = f.job.start ∧ f.job.start.earlier f.job.stop = true ∧
      f.job.stop.through f.seen = true := by
  simp only [good,Bool.and_eq_true,beq_iff_eq,and_assoc] at g
  obtain ⟨_,_,_,_,a,b,c,_⟩ := g
  exact ⟨a,b,c⟩

theorem continuous (f : File) (g : good f = true) (m : f.missing = .machine) :
    Covers f.seen f.pact (resources f) f.job [] := by
  rw [resources,m]
  exact (covered ..).mp (Supply.first f g)

theorem forecast_iff (f d n) :
    forecast f d = .supported n ↔ Covers f.seen f.pact (resources f) f.job [] ∧
      Minimum f n := Plan.positive ..

theorem locate (f : File) (d : Moment) (g : good f = true)
    (h : gap f.seen f.pact f.equipment f.job d = true) :
    ∃ t, actual f = .shortage t ∧ gap f.seen f.pact f.equipment f.job t = true ∧
      t.through d = true := by
  obtain ⟨_,a,b⟩ := window _ g
  obtain ⟨t,e⟩ := (impossible _ _ _ _ a b).mpr (excludes _ _ _ _ _ h)
  have first := (earliest _ _ _ _ t a b).mp e
  exact ⟨t,e,first.1,first.2 d h⟩

theorem selected (f : File) (n : Nat) :
    loss f = some n ↔ good f = true ∧ f.missing = .machine ∧
      ∃ d, actual f = .shortage d ∧ Received f.duty d f.delivery 0 ∧
        assess f d = .prevented d ∧ forecast f d = .supported n := by
  have project (r : Assessment) : amount r = some n ↔ r = .supported n := by
    cases r <;> simp [amount]
  cases a : actual f <;>
    simp [loss,a,Defects.if_result,Bool.and_eq_true,received_iff,project,and_assoc]


theorem atGap (f : File) (n : Nat) :
    loss f = some n ↔ good f = true ∧ f.missing = .machine ∧
      ∃ d, Received f.duty d f.delivery 0 ∧
        assess f d = .prevented d ∧ forecast f d = .supported n := by
  rw [selected]
  constructor
  · rintro ⟨g,m,d,_,r,p,q⟩
    exact ⟨g,m,d,r,p,q⟩
  · rintro ⟨g,m,d,r,p,q⟩
    obtain ⟨known,all,h⟩ := (Supply.blocked ..).mp p
    obtain ⟨t,e,ht,td⟩ := locate _ _ g h
    have v := cut_monotone f.duty f.delivery t d td
    rw [(received_iff ..).mpr r] at v
    exact ⟨g,m,t,e,(received_iff ..).mp (Nat.eq_zero_of_le_zero v),
      (Supply.blocked ..).mpr ⟨known,all,ht⟩,
      (forecast_iff ..).mpr ((forecast_iff ..).mp q)⟩

theorem deficit (f : File) (d : Moment) (n : Nat)
    (gapAt : gap f.seen f.pact f.equipment f.job d = true)
    (receipt : Received f.duty d f.delivery 0) :
    loss f = some n ↔ Terms f ∧ Minimum f n := by
  rw [atGap]
  constructor
  · rintro ⟨g,m,t,_,a,b⟩
    obtain ⟨k,c,_⟩ := (Supply.blocked ..).mp a
    exact ⟨⟨g,m,c,k⟩,((forecast_iff ..).mp b).2⟩
  · rintro ⟨⟨g,m,c,k⟩,v⟩
    exact ⟨g,m,d,receipt,(Supply.blocked ..).mpr ⟨k,c,gapAt⟩,
      (forecast_iff ..).mpr ⟨continuous _ g m,v⟩⟩



theorem contrast (f : File) (n : Nat) (absent : Absent f) :
    loss f = some n ↔ Terms f ∧ Without f ∧ With f ∧ Minimum f n := by
  constructor
  · intro h
    obtain ⟨g,m,d,_,p,q⟩ := (atGap ..).mp h
    obtain ⟨known,all,atD⟩ := (Supply.blocked ..).mp p
    obtain ⟨yes,v⟩ := (forecast_iff ..).mp q
    exact ⟨⟨g,m,all,known⟩,excludes _ _ _ _ d atD,⟨[],yes⟩,v⟩
  · rintro ⟨terms,no,_,v⟩
    obtain ⟨_,a,b⟩ := window _ terms.1
    obtain ⟨d,h⟩ := (gap_iff _ _ _ _ a b).mpr no
    have inside : during f.job d = true := by
      simp only [gap,Bool.and_eq_true] at h
      exact h.1.1
    exact (deficit f d n h (absent d inside)).mpr ⟨terms,v⟩



theorem net (f : File) (n : Nat) (pos : 0 < n) :
    Minimum f n ↔ f.ordinary.expectedRevenue + f.ordinary.actualCosts =
      f.ordinary.expectedCosts + f.ordinary.actualRevenue + n := by
  unfold Minimum
  rw [← Value.exact]
  unfold Obligations.Damages.Trading.shortfall
  omega

theorem twelve (f : File) (absent : Absent f) :
    loss f = some 12 ↔ Terms f ∧ Without f ∧ With f ∧
      f.ordinary.expectedRevenue + f.ordinary.actualCosts =
        f.ordinary.expectedCosts + f.ordinary.actualRevenue + 12 := by
  rw [contrast _ _ absent,net _ _ (by decide)]

theorem twelveAt (f : File) (d : Moment)
    (h : gap f.seen f.pact f.equipment f.job d = true)
    (r : Received f.duty d f.delivery 0) :
    loss f = some 12 ↔ Terms f ∧ f.ordinary.expectedRevenue + f.ordinary.actualCosts =
      f.ordinary.expectedCosts + f.ordinary.actualRevenue + 12 := by
  rw [deficit _ d _ h r,net _ _ (by decide)]



theorem consequence (f n) (p : loss f = some n) :
    Received f.duty f.due f.delivery 0 ∧ Without f ∧ With f := by
  obtain ⟨g,_,d,r,h,q⟩ := (atGap ..).mp p
  have atD := ((Supply.blocked ..).mp h).2.2
  have start : f.due.through d = true := by
    rw [(window f g).1]
    simp only [gap,during,Bool.and_eq_true] at atD
    exact atD.1.1.1
  have v := cut_monotone f.duty f.delivery _ _ start
  rw [(received_iff ..).mpr r] at v
  exact ⟨(received_iff ..).mp (Nat.eq_zero_of_le_zero v),
    excludes _ _ _ _ _ atD,⟨[],((forecast_iff ..).mp q).1⟩⟩




theorem initial (f : File) (n : Nat) (m : f.missing = .machine) :
    Supply.loss f = some n ↔ loss f = some n ∧
      gap f.seen f.pact f.equipment f.job f.job.start = true ∧
      Covers f.seen f.pact (resources f) f.job f.switches := by
  rw [Supply.occasion]
  simp only [Supply.difference,m,Supply.lacks,Bool.and_eq_true]
  constructor
  · rintro ⟨g,r,⟨c,h⟩,k,graph,v⟩
    rw [(window f g).1] at r
    exact ⟨(deficit _ _ _ h r).mpr ⟨⟨g,m,c,k⟩,v⟩,h,graph⟩
  · rintro ⟨found,h,graph⟩
    obtain ⟨g,_,d,_,p,q⟩ := (atGap ..).mp found
    obtain ⟨k,c,_⟩ := (Supply.blocked ..).mp p
    exact ⟨g,(consequence _ _ found).1,⟨c,h⟩,k,graph,((forecast_iff ..).mp q).2⟩

theorem alternative (f : File) (ms)
    (p : Covers f.seen f.pact f.equipment f.job ms) : loss f = none := by
  cases h : loss f with
  | none => rfl
  | some n => exact False.elim ((consequence _ _ h).2.1 ms p)

theorem onTime (f : File) (k : Nat) (r : Received f.duty f.due f.delivery k)
    (p : 0 < k) : loss f = none := by
  cases h : loss f with
  | none => rfl
  | some n =>
    have v := (received_iff ..).mpr (consequence _ _ h).1
    rw [(received_iff ..).mpr r] at v
    omega

end Dogma.Injury.Production.FactoryRange
