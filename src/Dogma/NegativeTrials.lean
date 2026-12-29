import Dogma.Negative
set_option autoImplicit false
namespace Dogma.Injury.Restraint.Trials
open Redress
open Redress.Fault.Trials (day)
def t : Terms := ⟨2,1,3,4,7,2,.sale,day 1,day 12,.yes⟩
def buy : Lot := ⟨3,6,8,2,true,false,.yes,.unknown,day 3,day 6,day 5,.yes⟩
def offer := {buy with distribution:=true}
def dollars : Loss := ⟨8,1,2,4,3,day 4,true,9,2⟩
def ask := (duty t).answer
def now (c x d) := prohibit .holder c x (day d) (day 8) ask
def soldAt (x d) := verdict .holder t x (day d) (day 8)
def claimed (x d z) := award .holder t x (day d) (day 8) z true
def wrong := {offer with holder:=4}

theorem caseBook :
    ask=⟨4,3,.abstain,.other 5,1⟩ ∧
    soldAt buy 4=.no ∧ now t buy 4=true ∧ claimed buy 4 dollars=none ∧
    now t {buy with danger:=.no} 4=false ∧
    injunction .holder t {buy with danger:=.unknown} (day 4) (day 8)=.unknown ∧
    verdict .holder {t with scope:=.purchase} buy (day 4) (day 8)=.yes ∧
    now {t with scope:=.purchase} buy 4=false ∧
    prohibit .holder {t with scope:=.purchase} buy (day 4) (day 8)
      {ask with object:=.other 4}=true ∧
    soldAt offer 4=.yes ∧ now t offer 4=true ∧
    claimed offer 4 dollars=some ⟨8,1,2,.derived 2,3,4,.doAct,.money 9,2⟩ ∧
    claimed offer 4 {dollars with linked:=false}=none ∧
    claimed offer 4 {dollars with victim:=5}=none ∧
    now {t with compatible:=.no} offer 4=false ∧
    prohibit .holder t offer (day 4) (day 8) {ask with byWhom:=8}=false ∧
    prohibit .holder t offer (day 4) (day 8) {ask with conduct:=.doAct}=false ∧
    now t offer 6=false ∧ soldAt offer 6=.yes ∧ (claimed offer 6 dollars).isSome=true ∧
    soldAt wrong 4=.no ∧ now t wrong 4=false ∧
    prohibit .maker t wrong (day 4) (day 8) ask=true ∧
    now t {offer with maker:=7} 4=true := by decide

def signal := {buy with bought:=false}
def noBuy := {t with scope:=.purchase}
def threatened := {signal with danger:=.no,purchaseDanger:=.yes}
def orElse (c : Terms) (e : Lot) := prohibit .holder c e (day 4) (day 8) (duty c).answer

theorem prior :
    soldAt signal 4=.no ∧ orElse t signal=true ∧
    injunction .holder noBuy signal (day 4) (day 8)=.unknown ∧
    orElse noBuy {signal with purchaseDanger:=.no}=false ∧
    orElse noBuy threatened=true ∧ verdict .holder noBuy threatened (day 4) (day 8)=.no ∧
    orElse t threatened=false ∧
    award .holder noBuy threatened (day 4) (day 8) dollars true=none ∧
    orElse {noBuy with compatible:=.no} threatened=false ∧
    orElse t {signal with danger:=.no}=false ∧
    injunction .holder t {signal with danger:=.conflict} (day 4) (day 8)=.conflict ∧
    injunction .holder t signal (day 4) (day 4)=.unknown ∧
    injunction .holder t signal (day 4) (day 3)=.conflict ∧
    injunction .holder t signal (day 6) (day 8)=.no := by decide

theorem noLoss (v c x u s z l) (absent : actual c x=false) : award v c x u s z l=none := by
  cases h : award v c x u s z l with
  | none => rfl
  | some b =>
    have yes := ((sold ..).mp ((damages ..).mp h).2.1).2.2.1
    rw [absent] at yes; contradiction

def extra (gain paid : Nat) := gain-paid
theorem incentive (gain paid : Nat) : 0<extra gain paid ↔ paid<gain := by
  unfold extra; omega
theorem repeat_sale : extra 7 2 + extra 7 2=10 := rfl

def numeral : Evidence → Nat
  | .yes => 1 | .no => 0 | .unknown => 2 | .conflict => 3
def record (w f k : Nat) := {buy with actor:=w,distribution:=f==1,known:=day k}
def row (d s w f k : Nat) :=
  let x := record w f k
  if s<d then [15,0,9,0,0,0] else
  if !clock t x (day d) (day s) then [12,0,9,0,0,0] else
    let y := numeral (verdict .holder t x (day d) (day s))
    let z := numeral (injunction .holder t x (day d) (day s))
    [z,y,if z==1 then t.user else 0,if z==1 then t.owner else 0]
theorem results :
    row 2 5 3 1 3=[0,0,0,0] ∧ row 3 5 3 0 3=[1,0,3,4] ∧
    row 3 5 3 0 6=[2,0,0,0] ∧ row 3 5 3 1 6=[2,2,0,0] ∧
    row 3 8 3 1 6=[1,1,3,4] ∧ row 6 8 3 1 6=[0,1,0,0] ∧
    row 5 8 8 1 6=[0,0,0,0] ∧ row 6 5 3 1 3=[15,0,9,0,0,0] ∧
    row 5 8 3 1 2=[12,0,9,0,0,0] := by decide

theorem inverted (d s w f k : Nat) : row d s w f k=[15,0,9,0,0,0] ↔ s<d := by
  by_cases h : s<d
  · simp [row,h]
  simp [row,h]
  split <;> simp
end Dogma.Injury.Restraint.Trials
