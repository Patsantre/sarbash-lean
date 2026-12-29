import Dogma.WindupPortionBridge
import Dogma.CessionMailTrials
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 5500000

namespace Dogma.Windup.Portions.Trials
open Cession.Mail
open Cession.Mail.Trials (letter inbox)
open Windup.Tests (creditor cut paid deed ceded)
open Mortal.Tests (day small)

def sale := deed (day 3) 4
def cash3 := paid 3
def old : Ticket := ⟨cash3,some 0⟩
def start : File :=
  ⟨{creditor with settled := []},Cession.Trials.claim 10,sale,true,cut,cut,
    .yes,inbox [],.yes,[old]⟩
def firstPaid : File :=
  {start with first := creditor,sale := deed (day 5) 4,later := []}

def sizes (f : File) := (Portions.inspect f).map fun xs =>
  xs.map fun r => (received f r,extinguished r,keptAlive r,unused f r)


theorem afterPartial :
    Windup.Tests.result creditor (ceded (day 3) 4) = none ∧
    Windup.Tests.result creditor (ceded (day 5) 4) = some (.transferred,4,3) ∧
    sizes start = some [(3,3,4,0)] ∧ sizes firstPaid = sizes start ∧
    (Portions.inspect start).map (fun xs => xs.map live) =
      some [some {(Cession.Trials.claim 4) with b := {(Cession.Trials.claim 4).b with creditor := 6}}] ∧
    sizes {start with residual := .unknown} = none ∧
    sizes {start with exhaustive := .unknown} = sizes start := by
  repeat' first | apply And.intro | rfl

def pay (k n p dayNo pos : Nat) (part : Option Nat) : Ticket :=
  ⟨small k n ⟨dayNo,pos⟩ 2 p,part⟩
def post (p : Person) (n : Option Nat) (ls : List Letter) : File :=
  {start with inbox := inbox ls,later := [pay 1 3 p 4 2 n]}
def note (pos : Nat) := letter sale.move 3 4 pos

theorem notice :
    sizes (post 3 (some 3) [note 1]) = some [(0,6,4,3)] ∧
    sizes (post 3 (some 3) [note 3]) = some [(3,6,1,0)] ∧
    sizes (post 3 (some 3) [note 2]) = none ∧
    sizes (post 3 (some 3) [note 2,note 1]) = some [(0,6,4,3)] ∧
    sizes (post 3 (some 0) [note 2]) = some [(3,3,4,0)] ∧
    sizes (post 3 (some 1) [note 1]) = some [(2,4,4,1)] ∧
    sizes (post 3 (some 1) [note 3]) = some [(3,4,3,0)] ∧
    sizes (post 6 (some 3) [note 2]) = some [(3,6,1,0)] ∧
    sizes {post 3 (some 3) [] with exhaustive := .unknown} = none ∧
    sizes (post 3 (some 3) [{note 1 with addressed := 99}]) = some [(3,6,1,0)] := by
  repeat' first | apply And.intro | rfl

theorem openPurpose :
    sizes (post 3 none []) = some [(3,6,1,0),(3,5,2,0),(3,4,3,0),(3,3,4,0)] ∧
    sizes (post 3 none [note 1]) = some [(0,6,4,3),(1,5,4,2),(2,4,4,1),(3,3,4,0)] ∧
    sizes (post 3 none [note 2]) = none ∧
    sizes (post 3 (some 4) []) = none := by
  repeat' first | apply And.intro | rfl

def late (xs : List Ticket) : File := {start with later := xs}
def large := pay 2 5 6 4 1 (some 5)
def enough := pay 3 4 3 12 1 (some 0)
theorem payments :
    sizes (late [old,large,enough]) = some [(10,0,0,2)] ∧
    sizes (late [old,large]) = some [(7,3,0,1)] ∧
    (Portions.inspect (late [old,large])).map (fun xs => xs.map live) = some [none] ∧
    sizes {start with
      first := {creditor with settled := [small 4 2 (day 2) 2 3]},
      later := [old,large]} = some [(9,1,0,1)] ∧
    sizes (late [old,large,pay 3 4 3 12 2 (some 0)]) = none ∧
    sizes (late [pay 3 4 3 3 0 (some 0)]) = none ∧
    sizes (late [large,old]) = none ∧
    sizes (late [old,pay 1 5 6 4 1 (some 5)]) = none ∧
    sizes (late [pay 67 3 3 4 2 (some 0)]) = none ∧
    sizes (late [pay 55 3 3 4 2 (some 0)]) = none ∧
    sizes {start with first := {creditor with settled := [small 1 2 (day 2) 2 3]}} = none ∧
    sizes {start with sale := deed (day 3) 11} = none ∧
    sizes {start with allowed := false} = none ∧
    sizes {start with first := {start.first with entry := {start.first.entry with entity := 2}}} = none ∧
    sizes (post 9 (some 3) []) = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Portions.Trials
