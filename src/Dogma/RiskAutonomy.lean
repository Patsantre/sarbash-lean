import Dogma.RiskTrials


set_option autoImplicit false
namespace Dogma.Indemnify.Survival
inductive Status where | valid | invalid | unformed deriving DecidableEq, Repr
structure Resolution where
  contract : Deal
  base : Key
  outcome : Status
  recognized : Moment
  known : Moment
  deriving DecidableEq, Repr
structure Exception where
  onInvalidity : Bool
  onNonConclusion : Bool
  deriving DecidableEq, Repr
def standard : Exception := ⟨false,false⟩
def joined : Exception := ⟨true,true⟩
def effect (x : Exception) : Status → Bool
  | .valid => true
  | .invalid => !x.onInvalidity
  | .unformed => !x.onNonConclusion

def report (a : Agreement) (w : Window) (d : Resolution) :=
  d.contract==a.contract && d.base==a.main && d.recognized.through d.known &&
    d.recognized.through w.cut && d.known.through w.seen
def states (a : Agreement) (w : Window) (d : Option Resolution) : List Status :=
  match d with
  | none => [.valid,.invalid,.unformed]
  | some r => if report a w r then [r.outcome] else [.valid,.invalid,.unformed]

def result (a : Agreement) (w : Window) (d : Option Resolution) (x : Exception) :=
  Evidence.conclude (states a w d) fun k => a.ownValid && effect x k
theorem kept (a w d) : result a w d standard=.ofOption (some a.ownValid) := by
  cases d with
  | none => cases h : a.ownValid <;> simp only [result,states,h] <;> rfl
  | some r =>
    cases h : a.ownValid <;> cases v : report a w r <;> cases u : r.outcome <;>
      simp [result,states,h,v,u] <;> rfl
theorem existing (a w d x) (h : a.ownValid=false) : result a w d x=.no := by
  cases d with
  | none => simp [result,states,h]; rfl
  | some r => cases b : report a w r <;> simp [result,states,b,h] <;> rfl
theorem exceptions (a w r x) (h : report a w r=true) (g : a.ownValid=true) :
    result a w (some r) x=.no ↔
      (r.outcome=.invalid ∧ x.onInvalidity=true) ∨
      (r.outcome=.unformed ∧ x.onNonConclusion=true) := by
  cases k : r.outcome <;> simp [result,states,h,g,k,Evidence.conclude,effect]
  · cases x.onInvalidity <;> decide
  · cases x.onNonConclusion <;> decide
theorem uncertain (a w x) (h : a.ownValid=true) :
    result a w none x=.unknown ↔ x.onInvalidity=true ∨ x.onNonConclusion=true := by
  cases x with
  | mk e f => cases e <;> cases f <;> simp only [result,states,h] <;> decide

open Trials
def judgment (k : Status) : Resolution := ⟨court.contract,court.main,k,day 10,day 10⟩
def atRisk (x a d) :=
  let y := result a window d x
  match y with
  | .yes => row a
  | .no => some [0,0,0]
  | .unknown => some [2,0,0]
  | .conflict => none
def ruling : Nat → Option Resolution
  | 0 => some (judgment .valid)
  | 1 => some (judgment .invalid)
  | 2 => some (judgment .unformed)
  | _ => none
def trial (autonomy defect own : Nat) :=
  atRisk (if autonomy=1 then standard else joined) {court with ownValid:=own==1} (ruling defect)
theorem casebook :
    trial 1 1 1=some [1,80000,55000] ∧ trial 1 2 1=some [1,80000,55000] ∧
    trial 1 2 0=some [0,0,0] ∧ trial 1 3 1=some [1,80000,55000] ∧
    trial 0 3 1=some [2,0,0] ∧ trial 0 2 1=some [0,0,0] ∧
    atRisk ⟨false,true⟩ court (ruling 1)=some [1,80000,55000] ∧
    atRisk ⟨false,true⟩ court (ruling 2)=some [0,0,0] ∧
    atRisk ⟨true,false⟩ court (ruling 2)=some [1,80000,55000] ∧
    atRisk ⟨true,false⟩ court (ruling 1)=some [0,0,0] ∧
    atRisk joined court (some {judgment .invalid with base:=court.duty})=some [2,0,0] ∧
    atRisk joined court (some {judgment .invalid with known:=day 31})=some [2,0,0] ∧
    result court {window with cut:=day 9} (ruling 2) standard=.yes ∧
    result court {window with cut:=day 9} (ruling 2) joined=.unknown := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Survival
