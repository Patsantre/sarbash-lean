import Dogma.BackingLimits
set_option autoImplicit false
namespace Dogma.Backing.Forms
open Obligations.Security

def loan (pre : Nat) : Installments Key Person :=
  ⟨7,10,20,1,100,[⟨5,40⟩,⟨10,60⟩],rfl,[⟨4,pre⟩]⟩
def method : Nat → Method
  | 1 => .pledge
  | 2 => .retention
  | 3 => .surety
  | 4 => .securityPayment
  | 5 => .earnest
  | 6 => .penalty
  | 7 => .independentGuarantee
  | _ => .other .law "not specified"

def namedEntry (k debt cap : Nat) : Paper := ⟨debt,method k,true,some cap,false,true⟩
def report (p : Debt) (i : Paper) : List Nat :=
  let result := match i.backing p with
    | .absent => [0,0]
    | .independentTerms => [3,0]
    | .accessory b n => [if b=.contract then 1 else 2,n]
  p.balance::p.due::result

def first (k debt cap : Nat) := report ((loan 20).position 20) (namedEntry k debt cap)
def housing (written required certified : Bool) : Paper :=
  ⟨7,.pledge,mortgageForm written required certified,some 60,false,true⟩
def second (cut : Nat) (written required certified : Bool) :=
  let p := (loan 20).position cut
  let i := housing written required certified
  let a := available i p
  [i.effective.toNat,a,p.due,p.due-a]

theorem mortgage (w r n : Bool) :
    (housing w r n).effective=true ↔ w=true ∧ (r=true → n=true) := by
  cases w <;> cases r <;> cases n <;> decide

theorem untouched (d : Debt) (i j : Paper) :
    (report d i).take 2 = (report d j).take 2 ∧ (report d i).take 2=[d.balance,d.due] := by
  exact ⟨rfl,rfl⟩

def advance : Bond := ⟨7,17,40,.agreement,10,20,.doAct,.money 1,100⟩
def relation (m : Method) (who := 10) : Relation := ⟨advance,m,who,20,7,17⟩
def deposit (deal who : Nat) : Item Delivery := ⟨33,deal,⟨1,1⟩,⟨7,who,20,.thing 6,1⟩⟩
def legal : Source := ⟨true,true,true,true⟩
def noPact : Source := ⟨true,false,false,true⟩
def blocked : Source := ⟨true,true,true,false⟩
def loanFile (day k who : Nat) : Request :=
  ⟨relation (method k) who,(loan 20).position day,namedEntry k 7 60⟩

theorem book :
    methods.length=7 ∧ named (.other .law "factor")=false ∧
    authorized noPact (.other .law "factor")=true ∧
    authorized noPact (.other .agreement "sale")=false ∧
    authorized legal (.other .agreement "sale")=true ∧
    authorized blocked (.other .agreement "sale")=false ∧
    role .earnest .incentive=.partly ∧ role .securityPayment .asset=.partly ∧
    role .penalty .asset=.unstated ∧ role .penalty .furtherPerson=.unstated ∧
    title legal 6 10 20 (some (deposit 17 10)) advance ⟨2,0⟩ .pending=.inHands ∧
    title legal 6 10 20 (some (deposit 17 10)) advance ⟨2,0⟩ .proper=.restore ∧
    title legal 6 10 20 (some (deposit 17 10)) advance ⟨2,0⟩ .breached=.retained ∧
    title legal 6 10 20 (some (deposit 18 10)) advance ⟨2,0⟩ .breached=.outsider ∧
    title legal 6 10 20 none advance ⟨2,0⟩ .breached=.outsider ∧
    title blocked 6 10 20 (some (deposit 17 10)) advance ⟨2,0⟩ .breached=.outsider := by
  repeat' first | apply And.intro | rfl

theorem separated :
    first 3 7 60=[80,80,1,60] ∧ first 3 8 60=[80,80,0,0] ∧
    first 3 7 100=[80,80,1,80] ∧ first 3 7 0=[80,80,0,0] ∧
    first 6 7 60=[80,80,1,60] ∧ first 7 7 60=[80,80,3,0] ∧
    second 5 true true true=[1,20,20,0] ∧
    second 10 true true false=[0,0,80,80] ∧
    second 10 true false false=[1,60,80,20] ∧
    second 10 false false true=[0,0,80,80] ∧
    capacity (loanFile 10 1 10)=some 60 ∧ capacity (loanFile 10 1 30)=some 60 ∧
    capacity (loanFile 5 3 30)=some 20 ∧ capacity (loanFile 10 3 10)=none ∧
    capacity (loanFile 10 6 10)=some 0 ∧ capacity (loanFile 10 7 30)=some 0 ∧
    capacity {(loanFile 10 1 10) with r:={relation .pledge with deal:=18}}=none ∧
    capacity {(loanFile 10 1 10) with r:={relation .pledge with beneficiary:=23}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Backing.Forms
