import Dogma.LateElection
set_option autoImplicit false
namespace Dogma.Redress.Delay.Trials
open Fault.Trials (day file yes no)
def sale : Bond := ⟨1,0,2,.agreement,3,4,.doAct,.thing 6,2⟩
def all : Part := ⟨0,2⟩
def side (i : Nat) : Part := if i==2 then all else ⟨i,i+1⟩
def base : Calendar := ⟨sale,⟨0,9⟩,[],[]⟩
def refusalAt (sender d : Nat) : Release.Refusal := ⟨0,1,sender,3,day d,false,true⟩
def barrier (n a b : Nat) : Span := ⟨sale,⟨0,n⟩,day a,day b,true,false⟩
def history (n a b : Nat) := {base with barriers:=[barrier n a b]}
def fault (d : Nat) (careful : Bool) :=
  let z := if careful then yes else no
  {file false z z 8 with breach:=⟨sale,day d,.missing⟩}
def loss (ok : Bool) : Loss := ⟨7,0,1,4,3,day 8,ok,9,40⟩

def damages (n d start caused : Nat) :=
  let c := history n 1 3
  let p : Part := ⟨start,2⟩
  let xs := p.members.filter fun i => lateDebt c i (day d)
  let b := delayLoss c p (fault d false) (day 10) (loss (caused==1))
  [xs.length,(covers c p (day d)).toNat,(b.map Bond.units).getD 0]

def left (c : Calendar) := (all.members.filter (fun i => openAt c i (day 8))).length
def answer (c : Calendar) (p : Part) (start served sender : Nat) :=
  let x := refusalAt sender served
  let later := recordEnd .exclusion c p (day start) (day 8) x
  [(reject .exclusion c p (day start) (day 8) x).toNat,left later,later.stops.length]

def lost (d : Nat) : Casualty := ⟨sale,0,day d,true,true⟩
def period := {base with stops:=[(all,day 5)]}
def risk (u : Onset) (a : Fault.File) (d : Nat) := shifted .exclusion u period a (day 8) (lost d)

theorem accident :
    risk .liable (fault 2 false) 4=true ∧ risk .late (fault 2 false) 4=true ∧
    risk .liable (fault 2 true) 4=false ∧ risk .late (fault 2 true) 4=true ∧
    risk .liable (fault 2 false) 1=false ∧ risk .late (fault 2 false) 2=false ∧
    risk .liable (fault 2 false) 6=false ∧ risk .late (fault 2 false) 6=false ∧
    shifted .exclusion .late base (fault 2 false) (day 8) {lost 4 with accidental:=false}=false ∧
    shifted .exclusion .late base (fault 2 false) (day 8) {lost 4 with impossible:=false}=false ∧
    shifted .exclusion .late base (fault 2 false) (day 8) {lost 4 with debt:={sale with key:=2}}=false ∧
    delayLoss base all (fault 2 true) (day 8) (loss true)=none ∧
    exposure .followsLiability (some 10) 40=10 ∧ exposure .separateRisk (some 10) 40=40 ∧
    overlapCost true true 40=40 := by
  repeat' first | apply And.intro | rfl

def blink : Calendar := {base with barriers:=[⟨sale,all,⟨3,1⟩,⟨3,2⟩,true,false⟩]}
theorem affected :
    continuous .exclusion blink 0 (day 2) (day 4)=false ∧
    continuous .exclusion blink 0 (day 2) ⟨3,1⟩=true ∧
    continuous .exclusion blink 0 ⟨3,2⟩ (day 4)=true ∧
    lateDebt blink 0 ⟨3,1⟩=false ∧ lateDebt blink 0 ⟨3,2⟩=true ∧
    shifted .exclusion .late (history 2 1 3) (fault 2 false) (day 8) (lost 4)=false ∧
    shifted .sanctionsOnly .late (history 2 1 3) (fault 2 false) (day 8) (lost 4)=true ∧
    reject .exclusion (history 2 1 3) all (day 2) (day 8) (refusalAt 4 2)=false ∧
    reject .sanctionsOnly (history 2 1 3) all (day 2) (day 8) (refusalAt 4 2)=true ∧
    damages 1 2 0 1=[1,0,0] ∧ damages 1 2 1 1=[1,1,40] ∧
    damages 1 2 1 0=[1,1,0] ∧ damages 2 3 0 1=[2,1,40] ∧
    answer (history 1 1 3) (side 1) 2 2 4=[1,1,1] ∧
    answer (history 1 1 3) all 2 2 4=[0,2,0] ∧ answer (history 2 1 3) all 3 3 4=[1,0,1] := by
  repeat' first | apply And.intro | rfl

def accepted := {base with stops:=[(all,day 4)]}
def lateClaim (v : Scope) := special v accepted all (fault 2 false) (day 8) (refusalAt 4 5) (loss true)
theorem select :
    answer accepted all 2 5 4=[0,0,1] ∧ answer base all 2 5 4=[1,0,1] ∧
    answer base all 3 2 4=[0,2,0] ∧ answer base all 3 4 3=[0,2,0] ∧
    answer base all 3 9 4=[0,2,0] ∧
    reject .exclusion base all (day 2) (day 8) {refusalAt 4 4 with lossByDelay:=false}=false ∧
    lateClaim .attached=none ∧ lateClaim .autonomous=none ∧
    (total .attached accepted all (fault 2 false) (day 8) (refusalAt 4 5) (loss true)).map Bond.units=some 40 ∧
    (total .autonomous accepted all (fault 2 false) (day 8) (refusalAt 4 5) (loss true)).map Bond.units=some 40 ∧
    lateDebt {base with debt:={sale with object:=.money 1}} 0 (day 2)=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Delay.Trials
