import Dogma.JointBridge
set_option autoImplicit false
namespace Dogma.Plural.Passive.Trials

def firm : Debt := ⟨{trio with face:=1000},{agreed:=true}⟩
def flat : Debt := ⟨house,{statutory:=true}⟩
def act (i : Nat) (a : Act) : Step := ⟨i,17,⟨2,i⟩,⟨7,a⟩⟩
def moneyIn (i p n : Nat) := act i (.paid p 20 (.money 1) n)
def addressed (i : Nat) (targets : List Person) (n : Nat) := act i (.demand 20 targets n)
def sent := [addressed 1 [10] 1000,moneyIn 2 10 400,addressed 3 [11] 600]
def result (ps : List Person) (n : Nat) (es := sent) := request firm ⟨2,8⟩ es ps n
def other := [addressed 1 [11] 1000,addressed 2 [10] 1000,addressed 3 [12] 1000]
def post := sent ++ [act 4 (.judgment 11 600),moneyIn 5 11 600,addressed 6 [12] 600]

theorem free :
    result [10,11,12] 1000 [] = some true ∧ result [10] 600 = some true ∧
    result [11] 600 = some true ∧ result [12] 600 = some true ∧
    result [10,11] 600 = some true ∧ result [10,12] 600 = some true ∧
    result [12,11] 600 = some true ∧ result [12,12] 600 = some false ∧
    result [12,13] 600 = some false ∧ result [] 600 = some false ∧
    result [10,11,12] 601 = some false ∧ result [11] 1 post = some false ∧
    inspect firm (start firm) other = [(1,true),(2,true),(3,true)] ∧
    inspect firm (start firm) post = [(1,true),(3,true),(6,false)] ∧
    possibleDivision firm 600 [(11,98),(10,1),(12,501)] = true ∧
    possibleDivision firm 600 [(11,98),(10,2),(12,501)] = false := by decide

theorem time :
    report firm ⟨2,1⟩ post = some ⟨1000,[],0⟩ ∧
    report firm ⟨2,3⟩ post = some ⟨600,[(10,400)],0⟩ ∧
    report firm ⟨2,4⟩ post = some ⟨600,[(10,400)],0⟩ ∧
    report firm ⟨2,5⟩ post = some ⟨0,[(11,600),(10,400)],0⟩ ∧
    report firm ⟨2,8⟩ (sent ++ [moneyIn 5 11 700]) = some ⟨0,[(11,600),(10,400)],100⟩ ∧
    report firm ⟨2,8⟩ (sent ++ [{moneyIn 5 11 600 with uid:=2}]) = none ∧
    report firm ⟨2,8⟩ (sent ++ [{moneyIn 5 11 600 with time:=⟨2,3⟩}]) = none ∧
    report firm ⟨2,8⟩ (sent ++ [moneyIn 4 13 600,act 5 (.paid 11 21 (.money 1) 600),
      {moneyIn 6 11 600 with deal:=8}, act 7 (.paid 11 20 (.money 2) 600),
      ⟨8,17,⟨2,8⟩,⟨9,.paid 10 20 (.money 1) 600⟩⟩]) = some ⟨600,[(10,400)],0⟩ := by decide

def reserved (z : Book) (n : Nat) := z.due - n
open Alternative in
theorem selection :
    reserved (process firm (start firm) sent) 600 = 0 ∧
    result [12] 600 = some true ∧
    result [11] 1000 [addressed 1 [10] 1000] = some true ∧
    result [11] 1 [addressed 1 [10] 1000,moneyIn 2 10 1000] = some false ∧
    Alternative.result {} bake cut [act7 3] = some (.claim (owes bake (cookies 7))) ∧
    Alternative.result {} bake cut [act7 3] ≠ some (.claim (owes bake (cookies 8))) := by decide

def destinations : Nat → List Person
  | 1 => [10]
  | 2 => [10,11]
  | _ => []
def after (p : Nat) := if p == 0 then [] else [moneyIn 1 10 p]
def ask (p group n : Nat) :=
  (report flat ⟨2,2⟩ (after p)).map fun z =>
    let b := demand flat z.due (destinations group) n
    [b.toNat,if b then group else 0,if b then n else 0,z.due]

theorem before (p : Nat) :
    report flat ⟨2,2⟩ (after p) =
      some (if p = 0 then start flat else credit (start flat) 10 p) := by
  cases p with
  | zero => rfl
  | succ p =>
    change some (applyOne flat (start flat) (moneyIn 1 10 (p+1))) = _
    have e : event flat (moneyIn 1 10 (p+1)) = some (10,p+1) := by
      rw [event_iff]
      exact ⟨rfl,rfl,by decide,⟨20,by decide,rfl⟩,Nat.zero_lt_succ p⟩
    simp [applyOne,e]

theorem group_iff (p d n : Nat) :
    ask p d n = some [1,d,n,100-p] ↔ (d = 1 ∨ d = 2) ∧ 0 < n ∧ p + n ≤ 100 := by
  have value : (if p = 0 then start flat else credit (start flat) 10 p).due = 100-p := by
    split <;> simp [start,flat,house,money,credit] <;> omega
  simp only [ask,before,Option.map,value]
  have test (b : Bool) :
      (some [b.toNat,if b then d else 0,if b then n else 0,100-p] =
        some [1,d,n,100-p]) ↔ b = true := by cases b <;> simp
  rw [test]
  match d with
  | 0 | 1 | 2 | _+3 =>
    simp [demand,destinations,Many.distinct,List.isEmpty,Parties.member_iff,flat,house,money,
      Parties.Side.ids,ready,JointDuty.determined,JointDuty.applies,JointDuty.direct,
      File.side,Parties.Side.plural,wellFormed,Parties.Side.member] <;> omega

def threshold (a p n : Nat) := max a (p+n)
theorem minimum (a p n r : Nat) (pos : 0 < n) :
    threshold a p n ≤ r ↔ a ≤ r ∧ n ≤ r-p := by
  simp [threshold]; omega

def queue (p n : Nat) (court : Bool) :=
  let es := [addressed 1 [10] 80] ++ (if court then [act 2 (.judgment 10 80)] else []) ++
    [moneyIn 3 10 p]
  (report flat ⟨2,3⟩ es).map fun z =>
    [threshold 80 p n,(demand flat z.due [11] n).toNat,z.due,z.due]

theorem threshold_cases :
    queue 40 60 false = some [100,1,60,60] ∧ queue 40 60 true = queue 40 60 false ∧
    queue 40 61 true = some [101,0,60,60] ∧ queue 40 0 true = some [80,0,60,60] := by decide

end Dogma.Plural.Passive.Trials
