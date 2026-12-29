import Dogma.OffsetAcquired
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

namespace Dogma.Offset.Triangle.Forms
open Cession Cut Hearing.Examples

def day := atDay
def move : Move := ⟨31,17,7,10,20,30,day 6⟩
def initial : Right :=
  ⟨⟨7,17,21,.agreement,10,20,.doAct,.money 1,100⟩,.ordinary,⟨day 20,none,none⟩⟩
def wire (n : Nat) (target := 20) : Item Delivery :=
  ⟨17,17,day 3,⟨7,10,target,.money 1,n⟩⟩
def price (part pre : Nat) : Price :=
  ⟨initial,if pre=0 then none else some (wire pre),
    ⟨move,.agreement ⟨20,30,true,true,part⟩,some move.date⟩,true⟩
def letter (who : Person) (d : Moment) : Mail.Letter :=
  ⟨move,who,10,30,true,true,day 7,some d⟩
def mail (xs : List Mail.Letter) (known := true) : Mailbox :=
  ⟨⟨.writing,xs,[]⟩,known,true⟩
def file (g born mat part pre : Nat) : File :=
  {price:=price part pre,
   counter:={b:=⟨9,18,22,.agreement,20,10,.doAct,.money 1,50⟩,term:=if mat=0 then .demand else .on (day mat)},
   basis:=day g,arose:=day born,freeBefore:=true,mail:=mail [letter 20 (day 10)]}

def statement (q : Nat) (recipient := 30) (arrival := 20) : Item Statement :=
  ⟨38,17,day 19,⟨10,recipient,9,7,q,some (day arrival)⟩⟩

def encode (s : Share) (z : Bal) : List Nat :=
  let count := (0<z.net : Bool).toNat
  [1,s.acquired.b.units,z.net,s.prior.b.units,z.left,z.counter,
    s.prior.b.units+z.left,count,2*count]

def bill (v : Cut.Reading) (f : File) (q : Nat) : Option (List Nat) := do
  let s ← acquire f.price (day 20)
  let n := statement q
  if ordered (proof f) != true then return [12,0,9,0,0,0]
  match permit v f s n (day 20) with
  | .conflict | .unknown => none
  | .no => return encode s (start f s)
  | .yes =>
    let (u,z) ← post v f n (day 20) (day 20)
    return encode u z

def ordinary (v : View) (g born mat : Nat) (cap := 40) (part := 60) (pre := 10) :=
  bill {view:=v} (file g born mat part pre) cap

def full : List Nat := [1,60,40,30,20,10,50,1,2]
def intact : List Nat := [1,60,0,30,60,50,90,0,0]

theorem examples :
    ordinary .codeStrict 9 9 0 = some full ∧
    ordinary .codeStrict 9 9 0 0 = some intact ∧
    ordinary .codeStrict 9 9 0 80 60 15 = some [1,60,50,25,10,0,35,1,2] ∧
    ordinary .codeStrict 9 9 0 40 25 15 = some [1,25,25,60,0,25,60,1,2] ∧
    ordinary .codeStrict 9 9 0 1 = some [1,60,1,30,59,49,89,1,2] ∧
    ordinary .codeStrict 9 10 9 = some [12,0,9,0,0,0] ∧
    ordinary .codeStrict 11 10 0 = some [12,0,9,0,0,0] := by
  repeat' first | apply And.intro | rfl

theorem interpretation :
    ordinary .realBefore 9 10 0=some intact ∧
    ordinary .codeStrict 9 10 0=some full ∧
    ordinary .codeInclusive 10 10 0=some full ∧
    ordinary .codeStrict 10 10 0=some intact ∧
    ordinary .codeInclusive 9 11 0=some intact ∧
    ordinary .list321 9 11 0=some full ∧
    ordinary .words322 10 11 0=some full ∧
    ordinary .list321 10 11 0=some intact ∧
    ordinary .words322 9 9 10=some intact ∧
    ordinary .realBefore 9 9 9=some intact ∧
    ordinary .codeStrict 10 10 0=some (Mail.Trials.afterOffset 20 10 1) ∧
    ordinary .codeStrict 9 9 0=some (Mail.Trials.afterOffset 20 9 1) := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.Forms
