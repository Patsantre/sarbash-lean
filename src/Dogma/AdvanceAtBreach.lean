import Dogma.ExchangeProbe
import Dogma.SupplyCourt


set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.ExchangeTime
open DemandTime DefaultTime

theorem fixedLoss (u) (x : Exchange) (h n) (k : x.agreedLast=some n) :
    damages u x h=true ↔ Connected x ∧ Trace.Admissible x.advance.paid ∧
      n<x.advance.cut.day ∧ volume x.advance.claim ⟨n+1,0⟩ (dueTape x n)<x.advance.claim.units ∧
      ¬(Mora (boundary x n) ∧ x.advance.noOtherWay=true) ∧
      h.answerable=true ∧ h.caused=true ∧ 0<h.loss := by
  simp [damages_iff,DelayAtLimit,Limit,k,← received_iff,and_assoc]



theorem preserved (u) (x : Exchange) (h) (d : Nat) (e : Item Delivery)
    (ord : Trace.ordered (x.advance.paid++[e])=true)
    (p : x.agreedLast=some d) (l : d<e.time.day) (g : damages u x h=true) :
    damages u {x with advance:={x.advance with paid:=x.advance.paid++[e]}} h=true := by
  obtain ⟨a,_,c,f,b,r⟩ := (fixedLoss _ _ _ _ p).mp g
  have endDay (ys : List (Item Delivery)) :
      (ys++[e]).filter (fun z => decide (z.time.day≤d))=
      ys.filter (fun z => decide (z.time.day≤d)) := by
    induction ys with
    | nil => simp [Nat.not_le.mpr l]
    | cons a as ih => simp [List.filter,ih]
  refine (fixedLoss u {x with advance:={x.advance with paid:=x.advance.paid++[e]}} h d p).mpr ⟨a,(Trace.ordered_iff ..).mp ord,c,?_,?_,r⟩
  · simpa [dueTape,endDay] using f
  · simpa [boundary,dueTape,endDay] using b

def remit (n d p k : Nat) : Item Delivery := ⟨k,2,⟨d,p⟩,⟨7,10,20,.money 1,n⟩⟩
def fact (t : Moment) (xs : List (Item Delivery)) :=
  {twoSides 100 with advance:={base with paid:=xs,cut:=t}}
def actual (t : Moment) (xs : List (Item Delivery)) :=
  let a := fact t xs
  (damages .explanation a harm,may .with328 .explanation a .decline 100,period a 2)

theorem stillDue :
    let one := [remit 100 7 2 1]
    actual ⟨7,1⟩ one=(true,true,none) ∧
    actual ⟨7,2⟩ one=(true,false,some ⟨8,9⟩) ∧
    actual ⟨7,2⟩ [remit 99 5 8 1,remit 1 6 0 2]=(true,false,some ⟨7,8⟩) ∧
    actual ⟨7,2⟩ [remit 99 5 8 1,remit 1 5 9 2]=(false,false,some ⟨6,7⟩) ∧
    damages .independent (fact ⟨7,2⟩ one) harm=false ∧
    damages .independent {fact ⟨9,2⟩ [remit 100 9 1 5] with calls:=pair} harm=true ∧
    damages .independent {fact ⟨9,2⟩ [remit 100 8 8 5] with calls:=pair} harm=false ∧
    damages .independent {fact ⟨7,2⟩ one with agreedLast:=some 6} harm=true ∧
    damages .explanation {fact ⟨7,2⟩ one with agreedLast:=some 7} harm=false ∧
    damages .explanation (fact ⟨7,2⟩ one) {harm with caused:=false}=false := by
  intro one
  repeat' first | apply And.intro | rfl
end Dogma.ExchangeTime

namespace Dogma.Redress.Release.Court.Dependent
open Exchange.Batch




def window (o : Order) (xs : Entries) (atBreach : Moment) (days : Nat) :=
  Advance.waiting o.cash atBreach (paidBefore o xs atBreach) days
def fromPrice (o : Order) (r : Exchange.Batch.Rule) (xs : Entries) (s : Nature.Suit)
    (x : File) (t : Moment) (a : Reading) (v : Direction) (days : Nat) :=
  if o.sequence == .advance && o.awaitWhole then
    (window o xs x.incident.event days).map fun w =>
      let d : Moment := ⟨w.last+1,0⟩
      unified {o with due:=d} r xs {s with due:=d} x t a v
  else none

theorem dated (o r xs s x t a v days z) :
    fromPrice o r xs s x t a v days=some z ↔
      o.sequence=.advance ∧ o.awaitWhole=true ∧ 0<days ∧
      ∃ e, Advance.Trigger o.cash x.incident.event (paidBefore o xs x.incident.event) e ∧
        let d := Moment.mk (e.time.day+days+1) 0
        unified {o with due:=d} r xs {s with due:=d} x t a v=z := by
  simp only [fromPrice]
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp only [h.1,h.2,true_and,Option.map_eq_some',window,Advance.period_iff]
    constructor
    · rintro ⟨w,⟨p,e,q,_,k⟩,g⟩
      exact ⟨p,e,q,by rw [k] at g; exact g⟩
    · rintro ⟨p,e,q,g⟩
      exact ⟨⟨e.time.day+1,e.time.day+days⟩,⟨p,e,q,rfl,rfl⟩,g⟩
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨fun q => by contradiction,fun q => (h ⟨q.1,q.2.1⟩).elim⟩

open Missing
def onDay (n : Nat) (amount : Nat) :=
  let x := {file with incident:={file.incident with event:=⟨n,1⟩}}
  fromPrice prepaid {} ((advanceAt 0).take 2 ++ [⟨30,7,⟨4,2⟩,⟨12,0,1,.money 1,amount⟩⟩])
    suit x ⟨5,1⟩ .economic .distinct 1
theorem agreedPeriod :
    onDay 3 0=some .conflict ∧ onDay 3 1=some .conflict ∧ onDay 4 1=some .yes ∧
    onDay 4 6=some .no ∧
    fromPrice prepaid {} (advanceAt 3) suit file ⟨5,1⟩ .economic .distinct 1=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Release.Court.Dependent
