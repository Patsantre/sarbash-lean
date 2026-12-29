import Dogma.GuaranteeRefusal



set_option autoImplicit false
namespace Dogma.Guarantee.Pause
structure Roles where
  doc : Key
  request : Key
  issuer : Person
  named : Person
  principal : Person
structure Letter where
  doc : Key
  request : Key
  sender : Person
  toParty : Person
  stated : Bool
  days : Option Nat
  time : Moment
  hold : Bool

def sent (a : Roles) (p : Person) (m : Letter) :=
  m.doc==a.doc && m.request==a.request && m.sender==a.issuer && m.toParty==p && m.stated
def refusalNote (a : Roles) (m : Letter) := sent a a.named m && !m.hold
def served (a : Roles) (s : Suspension) (bound : Moment) (p : Person) (m : Letter) :=
  sent a p m && m.hold && m.days==some s.duration && s.start.through m.time && m.time.through bound
def both (a : Roles) (s : Suspension) (bound : Moment) (ms : List Letter) :=
  ms.any (served a s bound a.named) && ms.any (served a s bound a.principal)
theorem both_iff (a s bound ms) :
    both a s bound ms=true ↔ ∀ p, p=a.named ∨ p=a.principal →
        ∃ m ∈ ms, m.doc=a.doc ∧ m.request=a.request ∧ m.sender=a.issuer ∧ m.toParty=p ∧
          m.stated=true ∧ m.hold=true ∧ m.days=some s.duration ∧
          s.start.through m.time=true ∧ m.time.through bound=true := by
  simp [both,List.any_eq_true,served,sent,and_assoc]
def payLoss (a : Roles) (why : Support) (claimant : Person)
    (causal : Option Bool) (loss credit : Nat) :=
  if (claimant != a.named && claimant != a.principal) || causal==some false || loss==0 then [0,0,0]
  else match why with
    | .yes => [0,0,0]
    | .unknown => [3,0,0]
    | .no => if causal==none then [2,0,0] else [1,claimant,loss-credit]
theorem loss_iff (a why who cause loss credit p n) :
    payLoss a why who cause loss credit=[1,p,n] ↔
    (who=a.named ∨ who=a.principal) ∧ 0<loss ∧ why=.no ∧ cause=some true ∧ who=p ∧ loss-credit=n := by
  cases why <;> cases cause with
  | none => simp [payLoss] <;> split <;> simp
  | some b =>
    cases b <;> simp [payLoss] <;>
      by_cases g : who=a.named <;> by_cases h : who=a.principal <;>
        by_cases k : loss=0 <;> simp [g,h,k] <;> omega

def parties : Roles := ⟨100,17,2,3,1⟩
def msg (p : Person) : Letter := ⟨100,17,2,p,true,some 7,start,true⟩
def issue (p t : Nat) : Letter := ⟨100,17,2,p,true,none,⟨t,1⟩,false⟩
def notified (a : Roles) (arrival bound : Moment) (m : Letter) :=
  refusalNote a m && arrival.earlier m.time && m.time.through bound
theorem notified_iff (a t bound m) : notified a t bound m=true ↔
    refusalNote a m=true ∧ t.earlier m.time=true ∧ m.time.through bound=true := by
  simp [notified,and_assoc]
def priorMsg (p t detail servedP : Nat) :=
  let refusalMessage := issue p t
  let complete := refusalNote parties refusalMessage
  let timely := notified parties ⟨32,1⟩ ⟨37,9⟩ refusalMessage
  let b := {msg 3 with days:=if detail=1 then some 7 else none}
  let xs := if servedP=1 then [b,msg 1] else [b]
  [if timely then 1 else 2,complete.toNat,
   (xs.any (served parties pause start 3)).toNat,(xs.any (served parties pause start 1)).toNat]
def priorLoss (grounds p link size : Nat) :=
  let g := support .enumerated .now start [{documentary with reasonable:=evidence grounds}]
  payLoss parties g p (evidence link) size 0

theorem two_people :
    both parties pause start [msg 1]=false ∧ both parties pause start [msg 3]=false ∧
    both parties pause start [msg 1,msg 3]=true ∧
    both parties pause start [msg 1,{msg 3 with stated:=false}]=false ∧
    both parties pause start [msg 1,{msg 3 with request:=5}]=false ∧
    both parties pause start [msg 1,{msg 3 with days:=some 6}]=false ∧
    both parties pause start [msg 1,{msg 3 with time:=⟨33,3⟩}]=false ∧
    priorMsg 3 0 1 1=[2,1,1,1] ∧ priorMsg 3 32 1 1=[2,1,1,1] ∧
    priorMsg 3 33 1 1=[1,1,1,1] ∧ priorMsg 3 38 1 1=[2,1,1,1] ∧ priorMsg 3 37 1 1=[1,1,1,1] ∧
    priorLoss 0 3 1 20=[1,3,20] ∧ priorLoss 0 1 1 7=[1,1,7] ∧
    priorLoss 0 0 1 7=[0,0,0] ∧ priorLoss 0 3 2 20=[2,0,0] ∧
    priorLoss 2 3 1 20=[3,0,0] ∧ payLoss parties .no 3 (some true) 20 6=[1,3,14] := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause
