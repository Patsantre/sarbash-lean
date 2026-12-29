import Dogma.Syndicate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Plural.Active.Trials
def debt : Debt := {file:=tractor,holders:={agreed:=true}}
def base : FileAt := ⟨debt,⟨5,0⟩,[],none⟩
def day (d : Nat) : Moment := ⟨d,9⟩
def extension (xs : List Person) : Stay := ⟨xs,⟨4,1⟩,⟨12,0⟩,true,7,17,10⟩
def paper (id p d k : Nat) : Letter := ⟨id,17,⟨d,k⟩,⟨7,p,10⟩⟩
def wire (id p n d k : Nat) (who := 10) (o := Object.money 1) : Wire :=
  ⟨id,17,⟨d,k⟩,⟨7,who,p,o,n⟩⟩
def ask20 (k : Nat) := paper 1 20 10 k
def ask21 (k : Nat) := paper 2 21 10 k
def due (u : Effect) (ls : List Letter) (p n : Nat) (v := Priority.all) :=
  (evaluate u v base ⟨ls,[wire 3 p n 10 5]⟩ (day 10)).map Passive.Book.due

theorem timing :
    due .fixed [] 21 100 = some 0 ∧ due .fixed [ask20 6] 21 100 = some 0 ∧
    due .fixed [ask20 4] 21 100 = some 100 ∧ due .acceptance [ask20 4] 21 100 = some 0 ∧
    target .all base 10 ⟨10,5⟩ [ask20 4] = .only 20 ∧
    due .fixed [ask20 4] 20 40 = some 60 ∧ due .fixed [ask20 4] 21 40 = some 100 ∧
    due .acceptance [ask20 4] 21 40 = some 60 ∧ due .fixed [ask20 5] 21 100 = none ∧
    due .fixed [{ask20 3 with uid:=3}] 21 100 = none ∧
    due .fixed [{ask20 4 with deal:=9}] 21 100 = some 0 ∧
    due .fixed [paper 1 22 10 4] 21 100 = some 0 ∧ due .fixed [] 22 100 = none := by decide

theorem priority :
    due .fixed [ask20 2,ask21 4] 20 100 = none ∧
    due .fixed [ask20 2,ask21 4] 20 100 .first = some 0 ∧
    due .fixed [ask21 4,ask20 2] 21 100 .first = some 100 ∧
    due .fixed [ask20 2,ask21 2] 20 100 .first = none ∧
    due .fixed [ask21 2,ask20 2] 21 100 .first = none ∧
    due .acceptance [ask20 2,ask21 2] 21 100 = some 0 ∧
    target .all base 10 ⟨10,5⟩ [ask20 2,ask21 4] = .contested ∧
    target .first base 10 ⟨10,5⟩ [ask20 2,ask21 4] = .only 20 := by decide

def delay (xs : List Person) := {base with extensions:=[extension xs]}
theorem participation :
    late (delay [20]) 10 20 (day 10) = true ∧ late (delay [20]) 10 21 (day 10) = false ∧
    late (delay [20,21]) 10 21 (day 10) = true ∧ late (delay [20,21]) 10 20 (day 10) = true ∧
    late {delay [20,21] with accelerated:=some ⟨10,7⟩} 10 21 (day 10) = false ∧
    late (delay [20,21]) 10 21 ⟨12,0⟩ = false ∧
    late {base with extensions:=[{extension [20] with effective:=false}]} 10 20 (day 10) = false ∧
    target .all (delay [20]) 10 (day 12) [paper 1 20 5 2] = .choice ∧
    target .all (delay [20]) 10 (day 12) [paper 1 20 5 2,paper 2 20 12 1] = .only 20 := by decide

def goods := {base with debt:={debt with file:={tractor with object:=.thing 7}}}
theorem shipment :
    evaluate .fixed .all {goods with debt:={goods.debt with holders:={indivisible:=true}}}
      ⟨[],[wire 1 20 40 10 1 10 (.thing 7)]⟩ (day 10) = none ∧
    evaluate .fixed .all goods ⟨[],[wire 1 20 100 10 1 10 (.thing 7),
      wire 2 21 100 10 2 10 (.thing 7)]⟩ (day 10) = some ⟨0,[(20,100)],100⟩ ∧
    evaluate .fixed .all goods ⟨[],[wire 1 20 100 10 1 10 (.thing 8)]⟩ (day 10) = none ∧
    evaluate .fixed .all goods ⟨[],[wire 1 20 100 10 1 11 (.thing 7)]⟩ (day 10) = none := by decide

def banks (n : Nat) : FileAt :=
  {base with debt:={debt with file:={tractor with face:=n,group:={tractor.group with holders:=⟨20,[21,22]⟩}}}}
def holdings : Table := [(20,90),(21,150),(22,60)]
def shares (v : Method) (t : Arrangement) (n := 300) :=
  settlement v .fixed 20 (banks 300) ⟨[],[wire 1 20 n 10 1]⟩ (day 10) holdings t

theorem interests :
    shares .agreedOnly .absent = some [(21,100),(22,100)] ∧
    shares .stakes .absent = some [(21,150),(22,60)] ∧
    shares .agreedOnly (.written holdings) = some [(21,150),(22,60)] ∧
    shares .stakes (.written [(20,50),(21,120),(22,130)]) = some [(21,120),(22,130)] ∧
    shares .agreedOnly .unknown = none ∧ shares .stakes .unknown = none ∧
    shares .agreedOnly .absent 299 = none ∧ shares .agreedOnly .absent 301 = some [(21,100),(22,100)] ∧
    settlement .agreedOnly .fixed 20 (banks 300) ⟨[],[wire 1 20 100 10 1,wire 2 21 200 10 2]⟩
      (day 10) holdings .absent = none := by decide

end Dogma.Plural.Active.Trials
