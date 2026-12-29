import Dogma.ExchangeTime


set_option autoImplicit false
namespace Dogma.ExchangeTime
open DemandTime DefaultTime

structure Consequence where
  answerable : Bool
  loss : Nat
  caused : Bool
  penaltyLaw : Bool
  penaltyClause : Bool
  deriving DecidableEq, Repr

def dates (u : Basis) (x : Exchange) :=
  match x.agreedLast with
  | some n => [n]
  | none => if u == Basis.explanation then [x.reasonableLast]
            else deadlines x.advance.claim .presentation blank x.advance.cut x.calls

def Limit (u : Basis) (x : Exchange) (n : Nat) :=
  x.agreedLast=some n ∨ x.agreedLast=none ∧
    ((u=.explanation ∧ n=x.reasonableLast) ∨
     (u=.independent ∧ ∃ t, Begun x.advance.claim .presentation blank x.advance.cut x.calls t ∧ t.day+7=n))

theorem dates_iff (u x n) : n ∈ dates u x ↔ Limit u x n := by
  cases u <;> cases k : x.agreedLast <;>
    simp [dates,Limit,k,deadlines_iff] <;> first | rfl | apply eq_comm



def dueTape (x : Exchange) (n : Nat) :=
  x.advance.paid.filter (fun e => decide (e.time.day≤n))
def late (u : Basis) (x : Exchange) :=
  Trace.ordered x.advance.paid && (dates u x).any (fun n =>
    decide (n<x.advance.cut.day ∧ volume x.advance.claim ⟨n+1,0⟩ (dueTape x n) < x.advance.claim.units))
def Missed (u : Basis) (x : Exchange) :=
  Trace.Admissible x.advance.paid ∧ ∃ n, Limit u x n ∧ n<x.advance.cut.day ∧
    ∃ m, Received x.advance.claim ⟨n+1,0⟩ (dueTape x n) m ∧ m<x.advance.claim.units

theorem late_iff (u x) : late u x=true ↔ Missed u x := by
  simp [late,Missed,Trace.ordered_iff,List.any_eq_true,dates_iff,← received_iff,and_assoc]



def boundary (x : Exchange) (n : Nat) : Case :=
  {x.advance with cut:=⟨n+1,0⟩,paid:=dueTape x n}

def prevents (c : Case) := creditorLate c && c.noOtherWay

def delay (u : Basis) (x : Exchange) :=
  Trace.ordered x.advance.paid && (dates u x).any (fun n =>
    decide (n<x.advance.cut.day ∧ volume x.advance.claim ⟨n+1,0⟩ (dueTape x n) < x.advance.claim.units) &&
      !prevents (boundary x n))

def DelayAtLimit (u : Basis) (x : Exchange) :=
  Trace.Admissible x.advance.paid ∧ ∃ n, Limit u x n ∧ n<x.advance.cut.day ∧
    (∃ m, Received x.advance.claim ⟨n+1,0⟩ (dueTape x n) m ∧ m<x.advance.claim.units) ∧
    ¬(Mora (boundary x n) ∧ x.advance.noOtherWay=true)

theorem delay_iff (u x) : delay u x=true ↔ DelayAtLimit u x := by
  simp only [delay,DelayAtLimit,Trace.ordered_iff,List.any_eq_true,dates_iff,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← received_iff,and_assoc]
  simp [prevents,← creditor_iff,boundary,not_and]

theorem missedFirst (u x) (h : delay u x=true) : late u x=true := by
  obtain ⟨a,n,p,t,m,_⟩ := (delay_iff ..).mp h
  exact (late_iff ..).mpr ⟨a,n,p,t,m⟩

def damages (u : Basis) (x : Exchange) (h : Consequence) :=
  joined x && delay u x && h.answerable && h.caused && decide (0 < h.loss)

theorem damages_iff (u : Basis) (x : Exchange) (h : Consequence) :
    damages u x h = true ↔ Connected x ∧ DelayAtLimit u x ∧
    h.answerable = true ∧ h.caused = true ∧ 0 < h.loss := by
  simp [damages,joined_iff,delay_iff,and_assoc]

def penalty (v : Reading) (u : Basis) (x : Exchange) (h : Consequence) :=
  joined x && delay u x && h.answerable &&
    (v == .isolated531 || h.penaltyLaw || h.penaltyClause)

theorem penalty_iff (v : Reading) (u : Basis) (x : Exchange) (h : Consequence) :
    penalty v u x h = true ↔ Connected x ∧ DelayAtLimit u x ∧
    h.answerable = true ∧ (v = .isolated531 ∨ h.penaltyLaw = true ∨ h.penaltyClause = true) := by
  simp [penalty,joined_iff,delay_iff,and_assoc,or_assoc]

def payments (n : Nat) : List (Item Delivery) :=
  if n = 0 then [] else [⟨7,2,⟨3,1⟩,⟨7,10,20,.money 1,n⟩⟩]

def twoSides (n : Nat) : Exchange :=
  ⟨⟨8,2,5,.agreement,20,10,.doAct,.work 1,100⟩,
    {base with paid:=payments n},[],none,5,true,true,false,true,.ordinary⟩

def harm : Consequence := ⟨true,5,true,false,false⟩

theorem directions :
    due .explanation (twoSides 0) = true ∧
    due .independent (twoSides 0) = false ∧
    due .independent {twoSides 0 with calls:=pair} = true ∧
    due .independent {twoSides 0 with agreedLast:=some 9} = false ∧
    may .with328 .independent {twoSides 0 with agreedLast:=some 10,obvious:=true}
      .decline 100 = true ∧
    period (twoSides 100) 5 = some ⟨4,8⟩ ∧ period (twoSides 40) 5 = none ∧
    period {twoSides 100 with reciprocal:=false} 5 = some ⟨4,8⟩ ∧
    period {twoSides 100 with principal:={b with key:=8}} 5 = none := by decide

theorem partial_amount :
    may .with328 .explanation (twoSides 40) .decline 60 = true ∧
    may .with328 .explanation (twoSides 40) .stop 60 = true ∧
    may .with328 .explanation (twoSides 40) .decline 61 = false ∧
    may .isolated531 .explanation (twoSides 40) .decline 100 = true ∧
    may .with328 .explanation {twoSides 40 with reciprocal:=false} .decline 60 = false ∧
    may .with328 .explanation {twoSides 40 with change:=.waitUntilFull} .stop 100 = true ∧
    may .with328 .explanation {twoSides 40 with change:=.waitUntilFull} .decline 100 = false ∧
    may .with328 .explanation {twoSides 40 with change:=.excluded} .stop 1 = false ∧
    may .with328 .explanation {twoSides 40 with matched:=false} .decline 1 = false ∧
    may .with328 .explanation (twoSides 100) .stop 1 = false := by decide

theorem moneyClaims :
    damages .explanation (twoSides 0) harm = true ∧
    damages .explanation {twoSides 0 with change:=.excluded} harm = true ∧
    damages .explanation (twoSides 0) {harm with caused:=false} = false ∧
    penalty .isolated531 .explanation (twoSides 0) harm = true ∧
    penalty .with328 .explanation (twoSides 0) harm = false ∧
    penalty .with328 .explanation (twoSides 0) {harm with penaltyLaw:=true} = true ∧
    penalty .with328 .explanation (twoSides 0)
      {harm with answerable:=false,penaltyLaw:=true} = false := by decide
end Dogma.ExchangeTime
