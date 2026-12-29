import Dogma.LinkedResidue



set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.Quantity
open DemandTime
inductive CountFrom where
  | reasonable
  | demand (mode : Clock)
  deriving Repr, DecidableEq

def datesFor (c : CountFrom) (x : Exchange) :=
  match x.agreedLast with
  | some d => [d]
  | none =>
    match c with
    | .reasonable => [x.reasonableLast]
    | .demand k => deadlines x.advance.claim k blank x.advance.cut x.calls

def Origin (c : CountFrom) (x : Exchange) (d : Nat) :=
  x.agreedLast=some d ∨ x.agreedLast=none ∧
    ((c=.reasonable ∧ d=x.reasonableLast) ∨
     (∃ k m,c=.demand k ∧ Begun x.advance.claim k blank x.advance.cut x.calls m ∧
       m.day+7=d))

theorem origin_iff (c x d) : d∈datesFor c x ↔ Origin c x d := by
  cases a : x.agreedLast with
  | none =>
    cases c <;> simp [datesFor,Origin,a,deadlines_iff]
    rfl
  | some z => simp [datesFor,Origin,a,eq_comm]

def substituteDate (c : CountFrom) (x : Exchange) :=
  {x with agreedLast:=(datesFor c x).head?,calls:=[]}

theorem sameDays (c x) : dates .independent (substituteDate c x)=datesFor c x := by
  have small : (datesFor c x).length≤1 := by
    cases h : x.agreedLast with
    | some => simp [datesFor,h]
    | none =>
      cases c with
      | reasonable => simp [datesFor,h]
      | demand k => simpa [datesFor,h] using atMostOne x.advance.claim k blank x.advance.cut x.calls
  unfold dates substituteDate
  cases h : datesFor c x with
  | nil => rfl
  | cons a xs =>
    rw [h] at small
    cases xs
    · rfl
    · simp at small

theorem deadline (c x d) : Limit .independent (substituteDate c x) d ↔ Origin c x d := by
  rw [← dates_iff,sameDays,origin_iff]

theorem expired (c x) : due .independent (substituteDate c x)=true ↔
    ∃ d, Origin c x d ∧ d<x.advance.cut.day := by
  simp only [←deadline,substituteDate]
  cases h : (datesFor c x).head?
  · simp [due,Limit,←begin_iff,h,deadlines,firstStart,beginAt,times]
  · simp [due,Limit,h]

def compareAt (c : CountFrom) (f : Contract) (e : Quality.Event) (sites : List Standard.Rule)
    (a : Timing.Fixed.Reply) (v : Reading) (d : Defence) (w : Way) (n : Nat) (h : Consequence) :=
  let t := e.act.time
  let x := substituteDate c (snapshot f t)
  if admissibleAt f e a then
    some (Findings.mk ((scheduled f t).bind id) (response f e sites a)
      (choose d v .independent x w n && decide (n≤remains f e)) (damages .independent x h))
  else none

theorem sameRecord (c f e sites a v d w n h z) :
    compareAt c f e sites a v d w n h=some z ↔
      admissibleAt f e a=true ∧ scheduled f e.act.time=some z.period ∧
      response f e sites a=z.offer ∧
      (choose d v .independent (substituteDate c (snapshot f e.act.time)) w n &&
        decide (n≤remains f e))=z.available ∧
      damages .independent (substituteDate c (snapshot f e.act.time)) h=z.losses := by
  cases q : admissibleAt f e a
  · simp [compareAt,q]
  · have p := q
    simp only [admissibleAt,Bool.and_eq_true] at p
    have k := p.1.1.1.1
    cases z
    simp [compareAt,q,scheduled,k]

theorem timeOfLoss (c f e sites a v d w n h z) (g : compareAt c f e sites a v d w n h=some z)
    (yes : z.losses=true) :
    ∃ k, Origin c (snapshot f e.act.time) k ∧ k<e.act.time.day := by
  rw [← (sameRecord .. |>.mp g).2.2.2.2,damages_iff] at yes
  obtain ⟨_,⟨_,k,x,y,_⟩,_⟩ := yes
  exact ⟨k,(deadline ..).mp x,y⟩
end Dogma.ExchangeTime.Linked.Quantity
