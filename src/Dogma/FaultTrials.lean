import Dogma.FaultJudgment
set_option autoImplicit false
namespace Dogma.Redress.Fault.Trials
def day (n : Nat) := Moment.mk n 0
def yes := Finding.mk (day 4) .yes
def no := Finding.mk (day 4) .no
def missing := Finding.mk (day 4) .unknown
def read (x : Nat) := if x==2 then missing else if x==1 then yes else no
def breach : Incident := ⟨Cases.part,day 4,.missing⟩
def harm : Loss := ⟨8,4,7,3,2,day 4,true,1,90⟩
def info (biz : Bool) : Facts := ⟨true,biz,none,.unrelated,.general⟩
def file (biz : Bool) (a b : Finding) (c : Nat) : File :=
  ⟨info biz,breach,yes,none,⟨a,b⟩,[],some (day c)⟩
def fire (endDay : Nat) : Event :=
  ⟨7,4,.external,day 3,some (day endDay),yes,yes,yes,yes⟩
def withFire (biz : Bool) (e : Event) := {file biz yes yes 6 with events:=[e]}
def decideAt (a : File) (n : Nat) := resolve .business .text a (day n)
def charged (a : File) (n : Nat) := award .business .text a (day n) harm

def code : Result → Nat
  | .diligent => 1 | .culpable => 2 | .pending => 3 | .burden => 4
  | .risk => 5 | .force => 6 | .inconsistent => 7 | _ => 0
def sheet (a : File) (n : Nat) :=
  let z := decideAt a n
  let due := charged a n
  [code z,(due.map Bond.units).getD 0,if z==.pending || z==.inconsistent then 2 else due.isSome.toNat]


def measures (a b : Nat) :=
  sheet (interpreted .exhaustive .business (file false (read a) (read b) 6) (day 5)) 5
def ordinaryCase (r : Test) (a : File) (n : Nat) :=
  evaluate r .business .text a (day n)
theorem converse :
    let a := file false no yes 6
    let b := {a with events:=[fire 5]}
    ordinaryCase .sufficient a 5=.pending ∧ ordinaryCase .exhaustive a 5=.culpable ∧
    ordinaryCase .sufficient a 6=.burden ∧ ordinaryCase .exhaustive a 6=.culpable ∧
    ordinaryCase .sufficient b 6=.force ∧ ordinaryCase .exhaustive b 6=.inconsistent ∧
    ordinaryCase .sufficient {b with grade:=some (day 5,.gross)} 6=.inconsistent ∧
    ordinaryCase .sufficient {a with grade:=some (day 5,.simple)} 5=.culpable ∧
    ordinaryCase .sufficient (file false missing missing 6) 5=.pending := by
  repeat' first | apply And.intro | rfl
def cutoff (arrived endDay seen : Nat) :=
  let r := if arrived==0 then missing else Finding.mk (day arrived) .yes
  sheet (file false yes r endDay) seen
def obstacle (biz k endDay seen : Nat) :=
  let e := {fire endDay with cause:=if k==1 then .external else .supplier}
  sheet {file (biz==1) yes yes 6 with events:=if k==0 then [] else [e]} seen

def kept (pickup : Moment) (g : Degree) :=
  {file false no no 6 with grade:=some (day 4,g),facts:={info false with stored:=.loss,pickup:=some pickup}}
theorem keeper :
    decideAt (kept (day 3) .simple) 6=.below ∧
    decideAt (kept (day 4) .simple) 6=.below ∧
    decideAt (kept ⟨4,1⟩ .simple) 6=.culpable ∧
    decideAt (kept (day 3) .gross) 6=.culpable ∧
    decideAt (kept (day 3) .deliberate) 6=.culpable ∧
    decideAt {kept (day 3) .gross with wrongful:=no} 6=.lawful ∧
    decideAt {kept (day 3) .gross with wrongful:=missing} 6=.pending ∧
    measures 1 1=[1,0,0] ∧ measures 0 1=[2,90,1] ∧ measures 1 2=[3,0,2] ∧
    cutoff 6 5 4=[3,0,2] ∧ cutoff 6 5 6=[4,90,1] ∧ cutoff 5 5 6=[1,0,0] ∧
    cutoff 6 6 6=[1,0,0] := by
  repeat' first | apply And.intro | rfl

theorem owner :
    decideAt (file false yes yes 6) 6=.diligent ∧
    resolve .status .text (file false yes yes 6) (day 6)=.risk ∧
    decideAt (file true yes yes 6) 6=.risk ∧
    decideAt {file true yes yes 6 with facts:={info true with basis:=.pact 1 .fault}} 6=.diligent ∧
    decideAt {file false yes yes 6 with facts:={info false with basis:=.statute 1 .risk}} 6=.risk ∧
    (charged (file true yes yes 6) 6).isSome=true ∧
    award .business .text (file true yes yes 6) (day 6) {harm with obligation:=8}=none := by
  repeat' first | apply And.intro | rfl

def trial (e) := decideAt (withFire true e) 6
theorem events :
    trial (fire 5)=.force ∧ trial (fire 4)=.risk ∧
    trial {fire 5 with cause:=.funds}=.risk ∧ trial {fire 5 with cause:=.shortage}=.risk ∧
    trial {fire 5 with cause:=.supplier}=.risk ∧ trial {fire 5 with cause:=.excluded 99}=.risk ∧
    trial {fire 5 with extraordinary:=no}=.risk ∧ trial {fire 5 with unavoidable:=no}=.risk ∧
    trial {fire 5 with makesImpossible:=no}=.risk ∧
    trial {fire 5 with extraordinary:=⟨day 7,.yes⟩}=.risk ∧
    trial {fire 5 with beyond:=missing}=.force ∧
    resolve .business .addedControl (withFire true {fire 5 with beyond:=missing}) (day 6)=.risk ∧
    trial {fire 5 with obligation:=8}=.risk ∧ trial (fire 2)=.inconsistent ∧
    decideAt (withFire false (fire 5)) 6=.force ∧
    decideAt {withFire true (fire 5) with grade:=some (day 4,.gross)} 6=.inconsistent ∧
    obstacle 1 2 5 5=[3,0,2] ∧ obstacle 1 2 5 6=[5,90,1] ∧ obstacle 1 1 5 6=[6,0,0] := by
  repeat' first | apply And.intro | rfl
theorem findingTime :
    let a := file false no yes 6
    let atDay := fun n => {a with grade:=some (day n,.simple)}
    decideAt (atDay 1) 4=.inconsistent ∧ decideAt (atDay 4) 4=.culpable ∧
    decideAt (atDay 5) 4=.pending ∧ decideAt (atDay 5) 5=.culpable ∧
    decideAt (atDay 7) 8=.burden ∧
    bearsBurden .business .text (atDay 5) (day 5)=none ∧
    bearsBurden .business .text a (day 5)=none ∧
    bearsBurden .business .text a (day 6)=some a.breach.debt.debtor ∧
    bearsBurden .business .text a (day 6)≠some a.breach.debt.creditor := by decide

end Dogma.Redress.Fault.Trials
