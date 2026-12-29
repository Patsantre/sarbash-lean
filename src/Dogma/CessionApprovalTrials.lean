import Dogma.CessionConsent
set_option autoImplicit false
namespace Dogma.Cession.Votes.Trials
open Dogma.Cession.Trials Dogma.Cession.Ban.Trials

def plain : Ban.Situation := ⟨false,false,0,⟨false,false⟩,none,⟨false,false⟩⟩
def offer (n : Nat) : Bargain := ⟨3,6,true,true,n⟩
def legal (r : Right) (n : Nat) (f : Facts) := allowed r m today (offer n) f plain
def localPickup : Facts := {divisible:=true}
def farDelivery : Facts := {divisible:=true,burden:=true}
def afterAssent := {farDelivery with approvals:=oneVote 5}

theorem object :
    legal cash 60 {} = true ∧ legal cash 60 {cashPartBan:=true} = false ∧
    legal goods 60 {} = false ∧ legal goods 100 {} = true ∧
    legal goods 60 localPickup = true ∧ legal goods 60 farDelivery = false ∧
    legal goods 100 farDelivery = false ∧ legal goods 100 afterAssent = true ∧
    legal goods 60 afterAssent = false ∧ legal goods 60 {afterAssent with specialPart:=some true} = true ∧
    title goods m today (offer 60) {} .retain = .restricted ∧
    title cash m today (offer 60) {ban:=true} .retain = .restricted ∧
    title (claim 100 .bodily) m today (offer 100) {approvals:=oneVote 5} .retain = .blocked .personal := by decide

theorem evidence :
    result cash m today (offer 60) {} plain .unknown = .unknown ∧
    result cash m today (offer 60) {approvals:=oneVote 5} plain .unknown = .yes ∧
    result cash m today (offer 60) {approvals:=oneVote 5} plain .conflict = .conflict ∧
    legal cash 60 {essential:=true,approvals:=oneVote 6} = false ∧
    legal cash 60 {essential:=true,approvals:=[⟨{m with next:=8},2,m.date,false⟩]} = false ∧
    legal cash 60 {essential:=true,approvals:=[⟨m,7,m.date,false⟩]} = false ∧
    legal cash 60 {essential:=true,approvals:=[⟨m,2,⟨5,2⟩,false⟩]} = false ∧
    legal cash 60 {essential:=true,approvals:=[⟨m,2,⟨5,0⟩,false⟩]} = true := by decide

def essentials : Facts := {essential:=true}
theorem interpret :
    title cash m today (offer 60) essentials .unknown = .undetermined ∧
    title cash m today (offer 60) essentials .prevent = .restricted ∧
    title cash m today (offer 60) essentials .retain = .shifted (splitAt cash m 60) := by decide

def money (law special clause assentDay : Nat) :=
  let r := claim 90
  let f : Facts := {ban:=law==1,byLaw:=special==1,approvals:=oneVote (5*assentDay)}
  let proper := allowed r m ⟨20,0⟩ (offer 60) f {plain with ban:=clause==1}
  let n := match title r m ⟨20,0⟩ (offer 60) f .prevent with
    | .shifted s => s.acquired.b.units
    | _ => 0
  let used := min n (min 50 40)
  let atNew := (0<n : Bool).toNat
  [proper.toNat,n,used,90-n,n-used,50-used,90-used,atNew,2*atNew]

def weight (i day knows : Nat) :=
  let missingAt := !(yes m 2 m.date (oneVote day))
  let still := i==1 && !(yes m 2 ⟨7,0⟩ (oneVote day))
  let known := i != 3 || !missingAt
  [(i==1 && missingAt).toNat,still.toNat,(i==2 && missingAt).toNat,
    if known then 1+(still && knows==1).toNat else 0,if known then m.next else 0]

def partners : List Person := [3,7,8]
def pact : Pact := ⟨7,⟨3,1⟩,true,.only [7]⟩
def gp (waiver : Nat) := Group.joint partners (if waiver=1 then some pact else none)
def support (day other : Nat) : List Approval :=
  [⟨m,7,⟨day,0⟩,false⟩] ++ if other=1 then [⟨m,8,m.date,false⟩] else []
def roll (waiver day other : Nat) (t := today) :=
  let sig := support day other
  let ps := (voters m (gp waiver)).getD []
  let a := missing m m.date sig ps
  let b := missing m t sig ps
  [(a.contains 7).toNat,(a.contains 8).toNat,(b.contains 7).toNat,(b.contains 8).toNat,
    1+(!b.isEmpty).toNat,m.next]

theorem majority :
    roll 0 6 0 = [1,1,0,1,2,6] ∧ roll 1 6 0 = [1,0,0,0,1,6] ∧
    roll 1 8 0 ⟨7,0⟩ = [1,0,1,0,2,6] ∧ roll 1 8 0 ⟨8,0⟩ = [1,0,0,0,1,6] ∧
    signedByAll m m.date (support 5 0) (.joint partners (some {pact with key:=9})) = false ∧
    signedByAll m m.date (support 5 0) (.joint partners (some {pact with since:=today})) = false ∧
    signedByAll m m.date (support 5 0) (.partnership partners) = false ∧
    signedByAll m m.date (support 5 1) (.partnership partners) = true ∧
    signedByAll m m.date [] (.joint partners (some {pact with names:=.free})) = true ∧
    signedByAll m m.date [] .shares = true ∧
    voters m (.joint partners (some {pact with names:=.only [9]})) = none ∧
    voters m (.joint [3,7,7] none) = none := by decide

def dissolved (xs : List Person) (d : Option (Person × Moment)) (t : Moment) (continue_ : Bool) :=
  !continue_ && d.any (fun p => decide (p.1 ∈ xs) && p.2.through t)

theorem death (xs : List Person) (d : Option (Person × Moment)) (t : Moment) (k : Bool) :
    dissolved xs d t k = true ↔
    k = false ∧ ∃ p a, d = some (p,a) ∧ p ∈ xs ∧ a.through t = true := by
  cases d <;> simp [dissolved,Option.any]
  rename_i p;cases p;simp [and_assoc]

theorem association :
    dissolved partners (some (7,⟨5,2⟩)) m.date false = false ∧
    dissolved partners (some (7,⟨5,2⟩)) today false = true ∧
    dissolved partners (some (7,⟨5,2⟩)) today true = false ∧
    dissolved partners (some (9,⟨5,2⟩)) today false = false := by decide

theorem totals :
    money 0 0 1 0 = [0,60,40,30,20,10,50,1,2] ∧
    money 0 1 0 0 = [0,0,0,90,0,50,90,0,0] ∧
    weight 1 6 1 = [1,0,0,1,6] ∧ weight 1 0 1 = [1,1,0,2,6] ∧
    weight 2 0 1 = [0,0,1,1,6] ∧ weight 3 6 1 = [0,0,0,0,0] := by decide
end Dogma.Cession.Votes.Trials
