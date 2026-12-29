import Dogma.CreditorHarm
set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Trials
open Delay.Trials (sale barrier history left)
open Fault.Trials (day yes no missing)

def delay := history 1 2 4
def out (who : Person) : Loss := ⟨7,0,1,3,who,day 8,true,9,40⟩
def person (e : Fault.Finding) : Agent := ⟨33,4,0,1,.mandate,true,e⟩
def proof (z : Fault.Finding) (xs : List Agent) : Defence := ⟨z,xs,some (day 8)⟩

def form (who defence began : Nat) :=
  let why := proof (if defence==1 then yes else no) []
  let c := recover .all delay 0 (day began) (day 10) why (out who)
  [if who==sale.creditor then 0 else 1,(c.map Bond.units).getD 0,(c.map Bond.creditor).getD 0,left delay]

def book : Bond := ⟨1,0,2,.agreement,10,20,.doAct,.thing 6,1⟩
def calendar (a b : Nat) : Delay.Calendar :=
  ⟨book,⟨4,9⟩,[],[⟨book,⟨0,1⟩,day a,day b,true,false⟩]⟩
def intervalRow (a b t : Nat) :=
  let c := calendar a b
  if a>b then [12,0,9,0,0,0] else
    [(Delay.creditor c 0 (day t)).toNat,(Delay.continuous .exclusion c 0 (day 7) (day 12)).toNat,
      (Delay.lateDebt c 0 (day t)).toNat]

def responsible (v d) := (recover v delay 0 (day 3) (day 10) d (out 4)).map Bond.units
def term : Cap.Clause := ⟨0,1,4,3,10,day 1,false,false,false,false⟩
def cap (c) := restricted delay 0 (day 3) (day 10) (proof no []) (out 4) c

theorem receiver :
    responsible .all (proof yes [person no])=some 40 ∧
    responsible .alone (proof yes [person no])=none ∧
    responsible .all (proof yes [person yes])=none ∧
    responsible .all (proof yes [person yes,{person no with who:=36,role:=.law}])=some 40 ∧
    responsible .all (proof yes [{person no with role:=.act}])=some 40 ∧
    responsible .all (proof yes [{person no with debt:=2}])=none ∧
    responsible .all (proof yes [{person no with implicated:=false}])=none ∧
    liable .all sale (day 7) (proof yes [person missing])=.unknown ∧
    liable .all sale (day 8) (proof yes [person missing])=.yes ∧
    liable .all sale (day 9) (proof yes [person ⟨day 9,.yes⟩])=.yes ∧
    liable .all sale (day 9) (proof yes [person ⟨day 8,.conflict⟩])=.conflict ∧
    cap term=some 10 ∧ cap {term with intent:=true}=some 40 ∧
    cap {term with beneficiary:=3,byParty:=4}=some 40 ∧
    cap {term with signed:=day 4,intent:=true}=some 10 := by
  repeat' first | apply And.intro | rfl

theorem periods :
    form 4 0 2=[0,40,3,2] ∧ form 4 0 3=[0,40,3,2] ∧
    form 4 1 3=[0,0,0,2] ∧ form 4 0 4=[0,0,0,2] ∧
    form 3 0 3=[1,0,0,2] ∧ form 7 0 3=[1,0,0,2] ∧
    recover .all delay 1 (day 3) (day 8) (proof no []) (out 4)=none ∧
    recover .all delay 0 (day 3) (day 8) (proof no []) {(out 4) with linked:=false}=none ∧
    intervalRow 6 7 7=[0,1,1] ∧ intervalRow 8 10 9=[1,0,0] ∧
    intervalRow 8 10 10=[0,0,1] ∧ intervalRow 12 13 12=[1,1,0] ∧
    intervalRow 8 7 10=[12,0,9,0,0,0] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cooperate.Trials
