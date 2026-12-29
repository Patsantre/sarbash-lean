import Dogma.ForfeitLedger
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Dogma.Forfeit.Trials
open Redress
open Fault.Trials (day file fire yes no missing harm)
open Obligations.Penalty (Tariff)

def money (n : Nat) := {Cases.part with units:=n,object:=.money 1}
def rent (b : Bond) : Title :=
  ⟨b,.delay,day 0,none,.money 1,⟨.contract,⟨0,100,none⟩⟩⟩

def taxi (business : Bool) : Day :=
  let note : Fault.Finding := ⟨day 6,.yes⟩
  ⟨{file business note note 7 with breach:=⟨money 1000,day 4,.missing⟩},1000,true⟩

def title := rent (money 1000)
def observation (p : Day) (t : Nat) := status .business .text title p (day t)
def record (p : Day) (t : Nat) : History := ⟨title,4,day t,.business,.text,fun _ => p⟩
def allDays : Choice := fun _ => true
def noneYet : Choice := fun _ => false
def evidence (p : Day) (t : Nat) := paths (record p t) [noneYet,allDays] 1

def bought := {taxi true with file:={ (taxi true).file with breach:=Fault.Trials.breach }}
def supply := rent Cases.part
def meteor (x : Fault.Event) : Day :=
  {bought with file:={bought.file with events:=[x]}}
def ship (e) := status .business .text supply (meteor e) (day 7)

theorem hospital :
    observation (taxi false) 4=.unknown ∧ evidence (taxi false) 4=[0,100000] ∧
    observation (taxi false) 6=.no ∧ evidence (taxi false) 6=[0] ∧
    (record (taxi false) 6).title.obligation.units=1000 ∧
    (balance (money 1000) (day 6) []).openAmount=1000 ∧
    evidence (taxi true) 7=[100000] ∧
    ship (fire 5)=.no ∧ ship {fire 5 with makesImpossible:=no}=.yes ∧
    ship {fire 5 with unavoidable:=no}=.yes ∧ ship {fire 5 with extraordinary:=missing}=.yes ∧
    ship {fire 5 with obligation:=9}=.yes := by
  repeat' first | apply And.intro | rfl

def tax (a : Title) := status .business .text a bought (day 7)
def disputed (x : Loss) := pair .business .text supply bought (day 7) x
theorem separates :
    (disputed harm).1=.yes ∧ ((disputed harm).2.map Bond.units)=some 90 ∧
    disputed {harm with linked:=false}=(.yes,none) ∧
    disputed {harm with units:=0}=(.yes,none) ∧
    tax {supply with cause:=.quality}=.no ∧
    tax {supply with cause:=.any}=.yes ∧ tax {supply with cause:=.missing}=.yes ∧
    tax {supply with countervalue:=.thing 1}=.no ∧
    tax {supply with obligation:={Cases.part with creditor:=99}}=.no ∧
    tax {supply with effective:=⟨4,1⟩}=.no ∧ tax {supply with expires:=some (day 4)}=.no ∧
    status .business .text supply {bought with file:={bought.file with breach:={Fault.Trials.breach with kind:=.none}}} (day 7)=.no := by
  repeat' first | apply And.intro | rfl

def paidAt (h : Moment) (wait : Bool) : Delay.Calendar :=
  ⟨money 10,day 0,[(⟨6,10⟩,h)],if wait then [⟨money 10,⟨0,6⟩,day 2,day 3,true,false⟩] else []⟩
def variableRate (h : Moment) (p : Bool) : History :=
  ⟨rent (money 10),1,day 7,.business,.text,fun d => daily (paidAt h p) (file false no no 6) (day d)⟩
def dueOn (h p) := bill (variableRate h p) allDays 3
def x := variableRate (day 2) true
def lump := {x with title:={x.title with chosen:=⟨.contract,⟨5,0,none⟩⟩}}

theorem balances :
    dueOn (day 2) false=some 2200 ∧ dueOn ⟨2,1⟩ false=some 2600 ∧
    dueOn ⟨2,1⟩ true=some 2000 ∧ dueOn (day 2) true=none ∧
    bill x (fun d => d != 2) 3=some 1600 ∧
    bill lump (fun d => d != 2) 3=some 50000 ∧
    bill lump (fun d => d != 2) 1=some 50000 ∧
    bill lump noneYet 3=none ∧
    bill {lump with observe:=day 2} (fun d => d != 2) 3=none ∧
    bill {lump with day:=fun _ => x.day 1} allDays 3=none := by
  repeat' first | apply And.intro | rfl

def capRow (base cap : Nat) :=
  let a := Tariff.mk 5 100 (some cap)
  let val := a.scaledAt base
  [val,account a base-val,(cap-a.fine)*10000/a.dailyBps]



def fixed (days : Nat) (biz careful force prevent : Bool) : History :=
  let shown : Fault.Finding := ⟨day 1,.yes⟩
  let r := if careful then shown else ⟨day 1,.unknown⟩
  let c : Delay.Calendar := ⟨money 1000,day 0,[],
    if prevent then [⟨money 1000,⟨0,1000⟩,day 1,day (days+1),true,false⟩] else []⟩
  let event : Fault.Event := ⟨7,4,.external,day 1,none,shown,shown,shown,shown⟩
  let f := {file biz r r days with wrongful:=shown,events:=if force then [event] else []}
  ⟨title,1,day days,.business,.text,fun d =>
    ⟨{f with breach:=⟨c.debt,day d,.missing⟩,wrongful:=⟨day d,.yes⟩},1000,Delay.lateDebt c 0 (day d)⟩⟩

def rentRow (days business careful force prevent : Nat) :=
  let h := fixed days (business==1) (careful==1) (force==1) (prevent==1)
  let ok := fun d => status h.view h.strength h.title (h.day d) h.observe==Evidence.yes
  match bill h ok days with
  | none => []
  | some v => [(ok 1).toNat,v/10000,1000+v/10000]

theorem constant :
    capRow 1500 20=[200000,0,1500] ∧ capRow 1501 20=[200000,100,1500] ∧
    capRow 1500 4=[40000,160000,0] ∧
    rentRow 3 1 1 0 0=[1,30,1030] ∧ rentRow 3 0 1 0 0=[0,0,1000] ∧
    rentRow 3 1 0 0 1=[0,0,1000] ∧ rentRow 3 1 0 1 0=[0,0,1000] ∧
    due title.chosen.tariff ⟨true,3000⟩=300000 ∧
    due ⟨10,0,none⟩ ⟨true,3000⟩=100000 := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Trials
