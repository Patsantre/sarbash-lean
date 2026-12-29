import Dogma.GuaranteeCourse



set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling
inductive Blame where | absence | intent | burden | unsettled deriving DecidableEq, Repr
inductive Source where | undertaking | joint deriving DecidableEq, Repr
inductive Reach where | literal | broad deriving DecidableEq, Repr
inductive Wording where | allLoss | moneyOnly deriving DecidableEq, Repr
structure Record where
  breach : Bool
  money : Bool
  delay : Bool
  penaltyAgreed : Bool
  exception : Bool
  interest : Nat
  loss : Nat
  other : Nat
def accrued (x : Record) :=
  if x.breach && x.money && x.delay && (!x.penaltyAgreed || x.exception) then x.interest else 0
def damages (r : Wording) (x : Record) :=
  if x.breach && (x.money || r==Wording.allLoss) then x.loss else 0
def total (r : Wording) (x : Record) :=
  accrued x + (damages r x - accrued x) + (if x.breach then x.other else 0)

theorem accrued_iff (x : Record) (n : Nat) (h : 0<n) :
    accrued x=n ↔ x.breach=true ∧ x.money=true ∧ x.delay=true ∧
      (x.penaltyAgreed=false ∨ x.exception=true) ∧ x.interest=n := by
  cases a : x.breach <;> cases m : x.money <;> cases d : x.delay <;>
    cases p : x.penaltyAgreed <;> cases e : x.exception <;> simp [accrued,a,m,d,p,e] <;> omega
theorem single (r x) : total r x=max (accrued x) (damages r x) + (if x.breach then x.other else 0) := by
  unfold total
  omega
theorem proper (r x) (ok : Record.breach x=false) : total r x=0 := by
  simp [total,damages,accrued,ok]

def award (v : Reach) (form : Source) (fault : Blame) (cap : Option Nat) (n : Nat) :=
  match cap with
  | none => some n
  | some k =>
    if n≤k then some n
    else if form=Source.undertaking ∧ v=Reach.literal then some k
    else match fault with
    | .absence => some k
    | .intent | .burden => some n
    | .unsettled => none

theorem lower_iff (v form fault cap n p) (h : p<n) :
    award v form fault cap n=some p ↔ cap=some p ∧
      (form=.undertaking ∧ v=.literal ∨ fault=.absence) := by
  cases cap with
  | none => simp [award]; omega
  | some k =>
    by_cases u : n≤k
    · simp [award,u]; omega
    · cases form <;> cases v <;> cases fault <;> simp [award,u] <;> omega
theorem unresolved (v s b c n) : award v s b c n=none ↔
    (∃ k, c=some k ∧ k<n) ∧ (s=.joint ∨ v=.broad) ∧ b=.unsettled := by
  cases c with
  | none => simp [award]
  | some k =>
    by_cases u : n≤k
    · simp [award,u]; omega
    · cases v <;> cases s <;> cases b <;> simp [award,u] <;> omega

def lateness : Record := ⟨true,true,true,false,false,120,0,0⟩
def securities : Record := ⟨true,false,true,false,false,0,8,0⟩
def demand (v : Reach) (form : Source) (b : Blame) (c : Option Nat) :=
  (award v form b c (total .allLoss lateness)).map (100+·)
theorem limit :
    demand .broad .undertaking .absence none=some 220 ∧
    demand .broad .undertaking .absence (some 100)=some 200 ∧
    demand .literal .undertaking .intent (some 10)=some 110 ∧
    demand .literal .joint .intent (some 10)=some 220 ∧
    demand .broad .undertaking .intent (some 10)=some 220 ∧
    demand .broad .undertaking .unsettled (some 10)=none ∧
    total .allLoss securities=8 ∧ total .moneyOnly securities=0 ∧
    total .moneyOnly {securities with money:=true}=8 ∧
    accrued {lateness with penaltyAgreed:=true}=0 ∧
    accrued {lateness with penaltyAgreed:=true,exception:=true}=120 ∧
    total .allLoss {lateness with loss:=160,other:=3}=163 := by
  repeat' first | apply And.intro | rfl

def prior (room conduct delay clause : Nat) :=
  let raw := total .allLoss {lateness with interest:=8,loss:=delay,other:=3}
  let b := match conduct with | 0 => Blame.absence | 1 => .intent | 2 => .burden | _ => .unsettled
  match award .broad .undertaking b (if clause=1 then some room else none) raw with
  | none => [raw,0,0,0]
  | some n => [raw,1,n,raw-n]
end Dogma.Guarantee.Ceiling
