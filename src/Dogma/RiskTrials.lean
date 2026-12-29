import Dogma.RiskAmount
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Indemnify.Trials
def day (n : Nat) : Moment := ⟨n,0⟩
def org (n : Nat) : Party := ⟨n,false,false,false⟩
def privateBuyer := {org 2 with individual:=true}
def corporate : Parties := ⟨org 1,privateBuyer,.participation,.clause⟩
def commercial : Parties := ⟨{org 1 with business:=true},{org 2 with business:=true},.ordinary,.standalone⟩
def court : Agreement :=
  ⟨corporate,31,4,7,1,day 2,true,.suit 9,3,.indirect 3 17,.fraction 8000 (some 80000)⟩
def event (a : Agreement) : Incident := ⟨12,a.contract,a.target,a.risk,day 5,true,false,false⟩
def loss (a : Agreement) (k n : Nat) : Loss :=
  ⟨k,k,12,a.contract,a.target,a.risk,day 5,holder a a.subject,a.subject,1,day 7,day 7,day 9,true,true,n,0,link a⟩
def legalFees := {loss court 21 90000 with restored:=10000}
def expert := {loss court 22 30000 with due:=day 25,since:=day 9}
def bundle := [legalFees,expert]
def cut := day 16
def window : Window := ⟨cut,day 30,.committed,.inclusive⟩
def claim (w a i xs) := obligationAmount .both .included w a i xs .occurrence
def applied (a : Agreement) := claim window a (event a) bundle
def remit (who n : Nat) : Item Delivery := ⟨15,31,day 11,⟨7,1,who,.money 1,n⟩⟩
def paid (a : Agreement) := volume (obligation a 80000) cut [remit 2 25000]
def row (a) := do
  let x ← applied a
  return [(occurs .both .included a (event a) cut).toNat,x,x-paid a]

def kind : Nat → Kind | 1 => .corporate | 2 => .shares | 3 => .participation | _ => .ordinary
def set (k b i : Nat) :=
  {court with group:={corporate with kind:=kind k,obligor:={org 1 with business:=b==1},claimant:={org 2 with individual:=i==1,business:=b==1}}}
def trial (k i b) := row (set k b i)
def organisations := (set 1 0 0).group
def vote := {court with group:={corporate with kind:=.corporate},risk:=.vote 6 1,target:=6,subject:=.own 13}
def voteCase (b : Ballot) :=
  if upset vote b then claim window vote (event vote) [loss vote 1 40000] else some 0

theorem scope :
    eligible .both .included organisations=false ∧ eligible .saleOnly .included organisations=true ∧
    trial 0 0 0=some [0,0,0] ∧ trial 0 1 1=some [1,80000,55000] ∧
    trial 1 1 0=some [1,80000,55000] ∧ trial 2 1 0=some [1,80000,55000] ∧
    trial 3 1 0=some [1,80000,55000] ∧
    eligible .both .included {corporate with place:=.standalone}=false ∧
    eligible .both .equivalent {corporate with place:=.standalone}=true ∧
    eligible .both .included {commercial with kind:=.ordinary}=true ∧
    voteCase ⟨6,1,0⟩=some 32000 ∧ voteCase ⟨6,1,1⟩=some 0 ∧
    voteCase ⟨6,2,0⟩=some 0 ∧ voteCase ⟨1,1,0⟩=some 0 := by
  repeat' first | apply And.intro | rfl

def tax := {court with risk:=.tax 8,subject:=.indirect 3 20,rate:=.fraction 10000 none}
def valuation := {tax with subject:=.depreciation 3 20}
def direct := {court with subject:=.own 17}
def assets (count before after : Nat) := count*(before-after)
def burden := [loss tax 32 60,{loss valuation 32 (assets 10 10 8) with id:=33}]
def look (v a xs) := claim {window with attribution:=v} a (event a) xs
theorem stockCount :
    assets 10 10 8 = 20 ∧ assets 10 10 10 = 0 ∧ assets 1 10 8 = 2 ∧
    look .inclusive valuation burden = some (10 * 2) ∧
    look .inclusive tax burden = some 60 ∧ look .direct valuation burden = some 0 := by
  repeat' first | apply And.intro | rfl

theorem company :
    (obligation tax 60).creditor=2 ∧ holder tax tax.subject=3 ∧
    holder valuation valuation.subject=2 ∧
    look .direct tax burden=some 0 ∧ look .inclusive tax burden=some 60 ∧
    look .inclusive valuation burden=some 20 ∧ look .direct valuation burden=some 0 ∧
    look .direct direct [loss direct 33 100]=some 80 ∧ look .direct direct bundle=some 0 ∧
    claim window court {event court with target:=2} bundle=some 0 ∧
    claim window court (event court) bundle=some 80000 ∧
    claim {window with extending:=.incurred} court (event court) bundle=some 64000 ∧
    claim {window with seen:=day 8} court (event court) bundle=none ∧
    claim window court (event court) [legalFees,legalFees]=none ∧
    claim window court (event court) [legalFees,{expert with unit:=21}]=none ∧
    look .inclusive tax [{loss tax 32 60 with disadvantage:=false}]=some 0 ∧
    volume (obligation tax 60) cut [remit 3 60]=0 ∧ volume (obligation tax 60) cut [remit 2 60]=60 := by
  repeat' first | apply And.intro | rfl

def embargo := {court with group:=commercial,risk:=.restriction 40,target:=1,subject:=.own 29,rate:=.fixed 60000}
def ban := event embargo
def expense := loss embargo 39 10000
def imposed (a i) := claim window a i [expense]
def reversed := {embargo with group:={commercial with obligor:=commercial.claimant,claimant:=commercial.obligor}}
theorem coverage :
    imposed embargo ban=some 60000 ∧ imposed embargo {ban with separateBreach:=true}=some 60000 ∧
    imposed embargo {ban with causedByBreach:=true}=some 0 ∧ imposed reversed ban=some 0 ∧
    imposed embargo {ban with risk:=.impossibility}=some 0 ∧
    imposed {embargo with risk:=.impossibility} {ban with risk:=.impossibility}=some 0 ∧
    claim window {embargo with risk:=.impossibility} {ban with risk:=.impossibility}
      [{expense with risk:=.impossibility}]=some 60000 ∧
    imposed {embargo with ownValid:=false} ban=some 0 ∧
    claim window embargo ban []=some 0 ∧
    amount window embargo ban [{expense with restored:=10000}] .occurrence=some 60000 ∧
    amount window embargo ban [{expense with restored:=10000}] .afterReturns=some 0 ∧
    measure (.ceilingOnly 5) 6=none ∧ measure (.fraction 10000 (some 5)) 6=some 5 ∧
    measure (.fraction 5000 (some 5)) 6=some 3 ∧ measure .missing 6=none ∧
    measure (.fraction 5000 none) 5=none ∧ measure (.fraction 5000 (some 2)) 5=some 2 := by
  repeat' first | apply And.intro | rfl

def fee (fixed n cap : Nat) (extra : Bool) :=
  let a := {court with rate:=if fixed=1 then .fixed cap else .fraction 10000 (some cap)}
  let xs := if extra then [loss a 1 n,loss a 2 n] else [loss a 1 n]
  claim {window with cut:=day 15,seen:=day 20} a (event a) xs
def cases (fixed n cap extra : Nat) := do
  let e : Evidence := if extra=2 then .unknown else .ofOption (some (extra==1))
  let xs ← e.options.mapM (fee fixed n cap)
  let ys := xs.eraseDups
  return ys.map (fun y => [ys.length,y])

theorem estimates :
    cases 1 40 80 2=some [[1,80]] ∧ cases 0 40 80 2=some [[2,40],[2,80]] ∧
    cases 0 79 80 2=some [[2,79],[2,80]] ∧ cases 0 80 80 2=some [[1,80]] ∧
    cases 0 40 80 0=some [[1,40]] ∧ cases 0 40 80 1=some [[1,80]] := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Trials
