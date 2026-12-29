import Dogma.PledgeRollLinks
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5400000
namespace Dogma.Personal.Transfer.Collateral.Roll.Tests

def b : Case := {Trial.matter 100 100 60 with cut:=⟨4,0⟩}
def oldDebt := b.payment.primary.b
def passed := {oldDebt with creditor:=2,units:=60}
def entry9 : Leaf := ⟨oldDebt,52,⟨1,2⟩,⟨⟨9,7,0⟩,100,none⟩,[20]⟩
def entry8 : Leaf := ⟨oldDebt,53,⟨1,3⟩,⟨⟨8,7,3⟩,100,none⟩,[20]⟩
def all := Book.mk entry9 [entry8] [⟨20,100,60⟩]
def openCase (w : Book) (x:=b) :=
  let r := Roll.inspect x w
  (r.claim.map fun z => (z.held,z.successor), r.finding,
   r.collateral.map fun (d,v) => (d.scope.lien.id,v.old,v.fresh))

theorem two :
    openCase all=(some (40,passed),.resolved,[(9,40,60),(8,40,60)]) ∧
    openCase {all with anchor:=withOwner entry9 7}=openCase all ∧
    openCase {all with rest:=[withOwner entry8 0]}=openCase all ∧
    openCase {all with anchor:=withOwner entry9 2}=(some (40,passed),.impossible,[]) ∧
    verdict b entry9.scope=.resolved ∧ verdict b entry8.scope=.different ∧
    (openCase all {b with cut:=⟨2,0⟩}).1=none := by
  repeat' first | apply And.intro | rfl

def part (d : Leaf) (ids : List Key) (v : Option Nat := none) :=
  {d with pieces:=ids,scope:={d.scope with maximum:=70,assigned:=v}}
def equal : Book := ⟨part entry9 [22,23], [part entry8 [23,22]],
    [⟨21,30,30⟩,⟨22,40,30⟩,⟨23,30,0⟩]⟩
def splitBook : Book := {equal with rest:=[part entry8 [21,22]]}

theorem overlap :
    openCase equal=(some (40,passed),.resolved,[(9,40,30),(8,40,30)]) ∧
    openCase {equal with rest:=[part entry8 [23,22] (some 60)]}=
      (some (40,passed),.impossible,[]) ∧
    openCase splitBook=(some (40,passed),.resolved,[(9,40,30),(8,10,60)]) ∧
    openCase {splitBook with rest:=[part entry8 [21,22] (some 60)]}=openCase splitBook ∧
    openCase {splitBook with rest:=[part entry8 [21,22] (some 30)]}=
      (some (40,passed),.impossible,[]) := by
  repeat' first | apply And.intro | rfl

def ok (d : Leaf) := (Roll.inspect b {all with rest:=[d]}).finding
theorem documents :
    ok entry9=.impossible ∧ ok {entry8 with bond:={oldDebt with source:=29}}=.impossible ∧
    ok {entry8 with scope:={entry8.scope with lien:=⟨8,6,3⟩}}=.impossible ∧
    ok {entry8 with effective:=⟨2,1⟩}=.impossible ∧
    ok {entry8 with pieces:=[20,20]}=.impossible ∧ ok {entry8 with pieces:=[20,22]}=.impossible ∧
    (Roll.inspect b {all with portions:=[⟨20,100,61⟩]}).finding=.impossible ∧
    (Roll.inspect b {all with portions:=[⟨20,70,40⟩,⟨20,30,20⟩]}).finding=.impossible := by
  repeat' first | apply And.intro | rfl

def first : Row := ⟨61,11,⟨3,1⟩,⟨entry9,passed,20,50⟩⟩
def next (n : Nat) (d := entry8) : Row := ⟨62,11,⟨3,2⟩,⟨d,passed,20,n⟩⟩
def left (xs : List Row) := (post b all xs).map total

theorem noReuse :
    left []=some ⟨40,60⟩ ∧ left [first]=some ⟨40,10⟩ ∧
    left [first,next 10]=some ⟨40,0⟩ ∧ left [first,next 11]=none ∧
    left [first,next 10 {entry8 with asset:=52}]=none ∧
    left [first,{next 10 with uid:=61}]=none ∧
    left [first,{next 10 with time:=⟨3,1⟩}]=none ∧
    left [first,{next 10 with time:=⟨4,1⟩}]=none ∧
    left [first,{next 10 with what:=⟨entry8,oldDebt,20,10⟩}]=none ∧
    left [first,{next 10 with what:=⟨entry8,passed,21,10⟩}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Roll.Tests
