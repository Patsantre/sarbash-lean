import Dogma.CreditorInterest
set_option autoImplicit false
namespace Dogma.Redress.ForcedUse.Trials
open Fault.Trials (day)
open Delay
def loan := {Delay.Trials.sale with object:=.money 9}
def omitted (n i j : Nat) : Span := ⟨loan,⟨0,n⟩,day i,day j,true,false⟩
def account (n b u : Nat) : Calendar :=
  ⟨loan,⟨0,9⟩,[],[omitted n 1 b] ++ (if u==1 then [omitted 1 2 4] else [])⟩
def term : Interest.Relation := ⟨loan,.household,.household,.loan,.silent,.includeFee⟩
def daily (c) := charge .status c day term .citation (fun _ => some 1) 1 3
def count (n b u) :=
  let c := account n b u
  let k := (daily c).getD 0
  [k,6-k,((List.range 2).filter fun i => creditor c i (day 2)).length]
def closed := account 2 3 0
def paper (h : Bool) : Calendar :=
  ⟨Receipt.Trials.pending.scene.b,day 14,[],[Cooperate.Trials.pendingBlock h]⟩

theorem bill :
    count 1 2 0=[5,1,0] ∧ count 1 2 1=[3,3,1] ∧ count 1 4 1=[3,3,1] ∧
    count 2 4 1=[0,6,2] ∧ count 2 3 1=[1,5,2] ∧ count 2 3 0=[2,4,2] ∧
    openAt closed 0 (day 2)=true ∧ free .status closed 0 (day 2)=true ∧
    use .impossible closed 0 (day 2)=false ∧ sanction closed 0 (day 2) true=false ∧
    use .impossible closed 0 (day 3)=true ∧ sanction closed 0 (day 3) true=true ∧
    sanction closed 0 (day 3) false=false ∧
    charge .status closed day term .citation (fun _ => none) 1 2=some 0 ∧
    charge .status closed day term .citation (fun _ => none) 1 3=none ∧
    charge .status closed day {term with contract:=.excludeFee} .citation (fun _ => some 1) 1 3=none ∧
    daily {closed with debt:={loan with key:=2}}=none ∧
    free .status (Delay.Trials.history 1 1 3) 0 (day 2)=false := by
  repeat' first | apply And.intro | rfl

theorem document :
    creditor (paper false) 0 (day 16)=true ∧
    prevents (paper false) 0 (day 16)=false ∧
    paused (paper false) 0 (day 16)=true ∧
    use .status (paper false) 0 (day 16)=false ∧ use .impossible (paper false) 0 (day 16)=true ∧
    sanction (paper false) 0 (day 16) true=false ∧ openAt (paper false) 0 (day 16)=true ∧
    use .status (paper true) 0 (day 16)=false ∧ use .impossible (paper true) 0 (day 16)=false ∧
    use .status (paper false) 40 (day 16)=true ∧
    use .status (paper false) 0 (day 17)=true ∧
    Cession.Defence.free .interest (former closed (omitted 2 1 3)) (day 2)=true ∧
    Cession.Defence.free .principal (former closed (omitted 2 1 3)) (day 2)=false ∧
    Cession.Defence.debtorLate .literal (former closed (omitted 2 1 3)) (day 2)=true ∧
    Cession.Defence.debtorLate .harmonised (former closed (omitted 2 1 3)) (day 2)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.ForcedUse.Trials
