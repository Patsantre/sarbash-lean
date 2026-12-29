import Dogma.FuturePosition
set_option autoImplicit false
namespace Dogma.Cession.Prospect.Trials
open Cession.Mail.Trials
def first : Sale := ⟨bare,⟨10,0⟩,94⟩
def another := {first with right:={bare with b:={bare.b with debtor:=24,key:=17,deal:=18}}}
def otherBrand := {first with right:={bare with b:={bare.b with key:=37,deal:=38}},series:=95}
def sales := [first,another,otherBrand]
def wide : Description := {seller:=3,series:=some 94,object:=some (.money 1)}
def group : Description := {wide with ground:=some .agreement,conduct:=some .doAct}
def now : Agreement := {id:=1,seller:=3,buyer:=6,agreed:=⟨1,0⟩}
def delayed := {now with waitUntil:=some ⟨12,0⟩}
def confirmed (n : Nat) (seen : Nat) (id := 7) := Choice.byEntry id ⟨n,0⟩ ⟨seen,0⟩
def report (a : Agreement) (cut seen : Nat) (v := Choice.each) :=
  (receive a group sales first v ⟨cut,0⟩ ⟨seen,0⟩ true true).map (fun z =>
    (z.atStart.party,z.atStart.date.day,z.acquired.party,z.acquired.date.day,z.part.acquired.terms.due.day))

theorem names :
    (selected group sales).map (·.right.b.key) = [7,17] ∧
    unique group sales first=false ∧
    unique {group with clients:=some [2]} sales first=true ∧
    unique {seller:=3,deal:=some 17} sales first=true ∧
    unique {seller:=3,quantity:=some 100,due:=some ⟨20,1⟩} sales first=false ∧
    unique {seller:=3,series:=some 94,clients:=some [2],quantity:=some 101} sales first=false ∧
    identity group sales first .one first.born first.born=.indeterminate := by
  repeat' first | apply And.intro | rfl

theorem financing :
    report now 1 11 = none ∧ report now 9 11=none ∧
    report now 11 11 = some (3,10,6,10,20) ∧ report delayed 11 11 = none ∧
    report delayed 12 12 = some (3,10,6,12,20) ∧
    report {now with special:=.unspecified} 12 12 = none ∧
    report {delayed with special:=.overrideAt ⟨11,0⟩} 11 11 = some (3,10,6,11,20) ∧
    report {now with waitUntil:=some ⟨4,0⟩} 11 11 = some (3,10,6,10,20) := by
  repeat' first | apply And.intro | rfl

theorem registry :
    report now 10 11 (confirmed 10 12)=none ∧
    report now 10 12 (confirmed 10 12)=some (3,10,6,10,20) ∧
    report now 10 12 (confirmed 11 12)=none ∧
    report delayed 12 12 (confirmed 11 12)=some (3,10,6,12,20) ∧
    report delayed 12 12 (confirmed 11 12 17)=none ∧
    identity group sales first (confirmed 11 10) ⟨12,0⟩ ⟨12,0⟩ = .badTime ∧
    identity group sales first (confirmed 11 12 17) ⟨12,0⟩ ⟨12,0⟩ = .outside := by
  repeat' first | apply And.intro | rfl
def sellerOnly : Description := {seller:=3}
def bySale := {sellerOnly with deal:=some 17}
def identify (a : Description) (xs : List Sale) (v := Choice.one) :=
  identity a xs first v first.born first.born

theorem namedObject :
    identify sellerOnly [first]=.indeterminate ∧
    identify sellerOnly [first] .each=.yes ∧
    identify sellerOnly [first] (confirmed 9 10)=.yes ∧
    identify bySale [first]=.yes ∧
    identify bySale [first,first]=.indeterminate ∧
    identify bySale [first,{another with right:={another.right with
      b:={another.right.b with deal:=17}}}]=.indeterminate ∧
    identify sellerOnly [first,{another with right:={another.right with
      b:={another.right.b with key:=7}}}] (confirmed 9 10)=.indeterminate ∧
    (receive now bySale [first] first .one first.born first.born true true).isSome=true ∧
    receive now bySale [first] first .one first.born first.born true false=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Prospect.Trials
