import Dogma.LateCausalPurchase
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Delay.Priority
set_option maxRecDepth 21000
namespace Trial
open Need.Tests (stamp d due story notice obstacle)
def pause (n : Nat) := {(obstacle n) with finish:=stamp (n+1)}
def blockedAt (n : Nat) := {story with plan:={due with barriers:=[pause n]}}
def causal := blockedAt 3
def atPurchase := blockedAt 2
def out (x : Need.History) (u := stamp 2) (t := stamp 9) :=
  let a := atPoint x u
  (read x a t,refused x a t,openRight x a t,openAt (result x a t) 0 t)
def prices (x : Need.History) (k := 1) (sale := Need.Tests.stopped) :=
  let a := atPoint x (stamp k)
  let z (m) := (recover x a sale d (Fault.Trials.day 11) m).map Injury.Replace.Report.additional
  (z .subsequent,z .fromBreach)
def accepted := (Evidence.yes,true,false,false)
def pending := (Evidence.yes,false,true,true)
def excluded := (Evidence.no,false,false,true)
def onceAt (k : Nat) :=
  out {story with plan:={due with stops:=[(⟨0,1⟩,stamp k)]}}

theorem timing :
    Need.Tests.right causal=(false,false,false) ∧
    Need.Tests.right (blockedAt 4)=(true,true,false) ∧
    out causal=accepted ∧ out (blockedAt 4)=accepted ∧ out (blockedAt 6)=accepted ∧
    out causal (stamp 3)=excluded ∧ out atPurchase=excluded ∧
    out atPurchase (stamp 1)=accepted ∧ out causal (stamp 0)=excluded ∧
    out {causal with letter:=none}=pending ∧
    out {causal with letter:=some {notice with received:=stamp 2}}=pending ∧
    out {causal with letter:=some {notice with toWhom:=12}}=pending ∧
    out {causal with connection:=.unknown}=(.unknown,false,false,true) ∧
    out {causal with connection:=.conflict}=(.conflict,false,false,true) ∧
    out {causal with connection:=.no}=excluded ∧
    out causal (stamp 2) (stamp 3)=(.unknown,false,false,true) ∧
    out causal (stamp 2) (stamp 4)=pending ∧ out causal (stamp 2) (stamp 6)=accepted ∧
    onceAt 3=(.no,false,false,false) ∧ onceAt 5=(.yes,false,false,false) := by
  repeat' first | apply And.intro | rfl

def s := atPoint causal (stamp 2)
theorem sources :
    read causal {s with why:=.agreement d} (stamp 8)=.no ∧
    read causal {s with fromDelay:={s.fromDelay with portion:=⟨1,2⟩}} (stamp 8)=.no ∧
    read causal {s with fromDelay:={s.fromDelay with interest:=
      {s.fromDelay.interest with debt:={due.debt with deal:=99}}}} (stamp 8)=.no ∧
    prices causal=([],[3]) ∧ prices causal 2=([],[]) ∧
    prices causal 2 {Need.Tests.stopped with incident:=some (stamp 2)}=([],[3]) ∧
    prices {causal with connection:=.unknown}=([],[]) ∧
    prices {causal with letter:=none}=([],[]) ∧
    prices (blockedAt 1)=([],[]) := by
  repeat' first | apply And.intro | rfl

open Delay.Trials (base fault refusalAt loss sale)
open Fault.Trials (day)
def live : InterestCase := ⟨⟨sale,day 6,day 5,.yes⟩,⟨0,1⟩,some (refusalAt 4 7)⟩
def book : Calendar := {base with barriers:=[⟨sale,⟨0,1⟩,day 5,day 6,true,false⟩]}
def damage (x : Scope) (j := live) (fromDay := 2) :=
  (pay x book j ⟨j.lost,j.portion,day fromDay⟩ (fault 2 false) (day 8) (loss true)).map Bond.units
def after := afterNotice book live ⟨live.lost,live.portion,day 2⟩ (day 8)
theorem limitedEffect :
    exercise book live (same live) (day 8)=false ∧
    exercise book live ⟨live.lost,live.portion,day 2⟩ (day 8)=true ∧
    openAt after 0 (day 6)=true ∧ openAt after 0 (day 7)=false ∧ openAt after 1 (day 7)=true ∧
    damage .attached=some 40 ∧ damage .autonomous=some 40 ∧
    damage .attached {live with letter:=none}=none ∧
    damage .autonomous {live with letter:=none}=some 40 ∧ damage .attached live 3=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Redress.Delay.Priority
