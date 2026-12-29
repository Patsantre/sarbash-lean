import Dogma.AwardDecision
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Dogma.Injury.Selection.Awards.Examples
open Obligations.Damages.PenaltyRecovery (Remedy)
open Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair payIn)

def file (k : Remedy) (id : Nat) : Line :=
  ⟨id,4,⟨5,id⟩,.filing (filing id .filed k).what⟩
def grant (k : Remedy) (id request amount : Nat) : Line :=
  ⟨id,4,⟨5,id⟩,.award (filing id .collected k).what request amount⟩
def damages (n : Nat) := [file .damages 2, grant .damages 3 2 n]
def fee (n : Nat) := [file .penalty 2, grant .penalty 3 2 n]
def pay (id n : Nat) (ref : Option Key) (k := Remedy.damages) (who:=3) : Line :=
  let key := if k=.penalty then 8 else 9
  ⟨id,4,⟨5,id⟩,.receipt k (payIn id key who n).what ref⟩
def answer (b : Book) (k : Remedy) (n : Nat) (src := (none : Option Source))
    (v := Coverage.received) (lock := Lock.request) :=
  resolve v lock t (day 6) b (filing 9 .filed k) src (proveLoss 40) pair n

def solo (xs : List (Item Action)) (k : Remedy) (n : Nat) :=
  secured .received .request t (day 6) xs (filing 9 .filed k) none (proveLoss 40) pair [] n

theorem fullLoss :
    solo [] .damages 40=true ∧ solo [other] .penalty 15=true ∧
    solo [other,collected] .penalty 15=false ∧
    answer [file .damages 2] .penalty 15=true ∧
    answer (damages 40) .penalty 15=false ∧ answer (damages 40) .penalty 1=false ∧
    answer (damages 40) .penalty 0=true ∧
    answer (damages 39) .penalty 1=true ∧ answer (damages 39) .penalty 2=false ∧
    answer (fee 15) .damages 25=true ∧ answer (fee 15) .damages 26=false := by
  repeat' first | apply And.intro | rfl

def part := damages 10 ++ [pay 4 6 (some 3)]
def another := pay 1 6 none :: damages 10
def projection (b : Book) :=
  (amount b (paid .damages),unpaid b .damages,charged b .damages)
theorem disposition :
    projection part=(6,4,10) ∧ projection another=(6,10,16) ∧
    answer part .damages 30=true ∧ answer part .damages 31=false ∧
    answer another .damages 24=true ∧ answer another .damages 25=false ∧
    answer (part++[pay 5 4 (some 3)]) .damages 30=true ∧
    answer (part++[pay 5 5 (some 3)]) .damages 29=false ∧
    answer (damages 40++[pay 4 40 (some 3)]) .penalty 1=false ∧
    answer (damages 40++[pay 4 40 (some 3)]) .penalty 0=true := by
  repeat' first | apply And.intro | rfl

theorem documents :
    answer (part++[grant .damages 6 2 1]) .penalty 1=false ∧
    answer (damages 10++[pay 4 6 (some 2)]) .damages 30=false ∧
    answer (damages 10++[pay 4 6 (some 3) .penalty]) .damages 30=false ∧
    answer (damages 10++[pay 4 6 (some 3) .damages 8]) .damages 30=false ∧
    answer (pay 1 6 (some 3)::damages 10) .damages 30=false ∧
    answer (part++[pay 4 1 none]) .damages 1=false ∧
    answer [grant .damages 3 2 10] .penalty 1=false ∧
    answer [file .penalty 2,grant .damages 3 2 10] .penalty 1=false ∧
    answer [file .penalty 2,grant .penalty 3 2 16] .damages 1=false := by
  repeat' first | apply And.intro | rfl

theorem kinds :
    let c := term .cumulative
    answer (damages 40) .penalty 15 (some c)=true ∧
    answer (damages 40) .penalty 15 (some {c with applies:=.unknown})=false ∧
    answer (damages 40) .penalty 1 (some stated)=false ∧
    answer (damages 40) .penalty 1 (some stated) .received .recovery=false ∧
    answer (damages 40) .penalty 1 (some (term .exclusive))=false ∧
    answer (damages 40) .penalty 0 none .accrued=false ∧
    answer (damages 25) .penalty 15 none .accrued=true ∧
    answer (damages 40) .damages 0 (some stated)=true ∧
    answer (damages 39) .damages 1 (some stated)=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Selection.Awards.Examples
