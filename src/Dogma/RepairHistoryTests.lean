import Dogma.RepairHistory
import Dogma.RepairRightsTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 2200
namespace Dogma.Redress.Replacement.Repair.History.Tests
open Repair.Tests (time c)
open Actual (u z)
open Billing.Tests (bills k)
open Rights.Tests (bill)

def late (i : Nat) (t:=time 3) (id:=7) : Item Delivery :=
  ⟨i,4,t,⟨id,2,3,.work 1,1⟩⟩
def filed (ys : List (Item Delivery)) := {k with c:={c with history:=ys}}
def done (ys : List (Item Delivery)) (t:=u 3) :=
  Billing.finished (filed ys) .finishWork z t
def valid (es : List (Item Delivery)) (t:=u 3) :=
  Billing.amount .spent (filed es) Billing.Tests.bills t
def loss (es : List (Item Delivery)) (v:=Rights.Basis.specific) :=
  Rights.amounts v {bill with order:=filed es}

theorem ids :
    Billing.legal (filed [late 20]) (time 2)=true ∧
    Billing.legal (filed [late 20]) (time 3)=false ∧
    done [late 22]=false ∧ done [late 22 (u 4)]=true ∧
    done [late 22 (u 4)] (u 4)=false ∧
    done [late 20]=false ∧ done [late 80,late 80 (u 1)]=false ∧
    done [late 80 (u 1),late 81]=false ∧
    valid [late 21]=none ∧ valid [late 41 (u 1)] (u 1)=none ∧
    valid [late 41 (u 1)] (u 0)=some 0 ∧ valid [late 41 (u 2) 8] (u 2)=none ∧
    valid [late 41 (u 2) 8] (u 1)=some 35 ∧
    loss [late 20]=[] ∧ loss [late 22]=[] ∧ loss [late 41]=[] ∧
    loss [late 41] .general=[] := by
  repeat' first | apply And.intro | rfl

theorem events :
    done [late 89]=true ∧ valid [late 89]=some 60 ∧ loss [late 89]=[] ∧
    done [late 89 (time 2)]=false ∧ loss [late 89 (u 4)]=[(true,80)] ∧
    loss [late 89 (time 3) 9]=[(true,80)] ∧
    loss [late 41 (time 3) 9]=[] ∧ loss [late 21 (time 3) 9]=[] ∧
    loss [late 22 (time 3) 9]=[] ∧ loss [late 20 (time 3) 9]=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.History.Tests
