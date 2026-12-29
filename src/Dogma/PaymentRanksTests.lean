import Dogma.PaymentRanksDecision
import Dogma.TeamAllocationTests
import Dogma.TeamReimburseTests

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.Tests
open Cases (signed)
open Account.Tests (line)
open Refund.Test (transfer)
open Allocation (single)
open Allocation.Tests (splitOne)

def file (v : Form) (ys : List Line) (t : Nat) (sheet : Allocation.Sheet := single)
    (w : Person → Nat := fun _ => 1) : File :=
  ⟨⟨v,signed v,⟨4,0⟩,⟨4,t⟩,⟨5,3⟩,2,ys,[],w⟩,none,sheet⟩

def triple : Form :=
  ⟨⟨loan 7 120,[2,3,4],76⟩,[⟨2,30⟩,⟨3,30⟩,⟨4,60⟩],false,.silent⟩
def weights (i : Person) := i-1
def rest : File :=
  file triple [line 1 0 2 30,line 2 2 3 90] 2
    (fun k => if k=102 then some [⟨3,30⟩,⟨4,60⟩] else none) weights
def once : File := file triple [line 1 2 2 120] 1 (splitOne triple.parts) weights
def now (x : File) := {x with c:={x.c with cut:=x.c.settled}}
def payback (x : File) (xs : List Line) := {x with c:={x.c with returns:=xs}}
def changeBank (x : File) (xs : List Line) := {x with c:={x.c with bank:=xs}}
def row (x : File) (i : Person) (v := Reading.author) (a := Pact.ordinary) :=
  (query x v a i).map fun p => p.2.2.2

theorem b1144 :
    ask {rest with c:={rest.c with cut:=⟨4,1⟩}} [2]=some 90 ∧
    Refund.credit rest.c (posting rest)=some 0 ∧
    Refund.funded rest.c (posting rest)=false ∧
    Refund.portion rest.c (posting rest) 3=none ∧
    prior rest.c=30 ∧ expense rest.c=90 ∧
    query rest .author .ordinary 2=some (.all,⟨0,90,0⟩,.proportional,90,0,6) ∧
    row (now rest) 3=some (0,180,6) ∧ row rest 4=some (0,270,6) ∧
    row rest 0=none ∧ row rest 1=none ∧ row rest 8=none ∧
    row (payback rest [transfer 1 4 9]) 4=some (0,216,6) ∧
    row (payback rest [transfer 1 3 30]) 3=some (0,0,6) ∧
    row (payback rest [transfer 1 3 31]) 4=none := by
  repeat' first | apply And.intro | rfl

theorem no120 (r z) (e : external rest=some (r,z)) :
    z.successor=90 ∧ ¬Owes (successor rest.c z) 0 2 .doAct (.money 1) 120 := by
  have paid : expense rest.c=90 := rfl
  exact ⟨((external_iff ..).mp e).2.2.1.trans paid,
    fun j => (by have k := ((title_iff e 0 2 120).mp j).2.2; omega)⟩

theorem b1145c :
    Refund.funded once.c (posting once)=true ∧
    Refund.portion once.c (posting once) 3=some (0,240,6) ∧
    row (now once) 3=some (0,240,6) ∧ row (now once) 4=some (0,360,6) ∧
    row (now once) 2=some (120,0,6) ∧
    row (payback once [transfer 1 4 9]) 4=some (0,306,6) ∧
    row (payback once [transfer 1 4 9 3]) 4=none ∧
    row (payback once [transfer 1 9 9]) 4=none ∧
    row {once with c:={once.c with cut:=once.c.due}} 3=none ∧
    row (changeBank once [line 1 2 2 120 false]) 3=none ∧
    row (changeBank once [line 1 4 2 120]) 3=none ∧
    row (changeBank once [line 1 2 2 120 true 3]) 3=none ∧
    row (changeBank once [line 1 2 2 120 true 1 2]) 3=none ∧
    row (changeBank once [{line 1 2 2 120 with deal:=15}]) 3=none := by
  repeat' first | apply And.intro | rfl

def halves (n : Nat) (l : Bool) (k : Change := .silent) : Form :=
  ⟨⟨loan 7 (n+n),[2,3],76⟩,[⟨2,n⟩,⟨3,n⟩],l,k⟩
def shared (n : Nat) := halves n true (.common 2)
def together : File := file (shared 50) [line 1 0 3 50,line 2 2 2 50] 2

theorem overlap1145c :
    Refund.credit together.c (posting together)=some 0 ∧
    Refund.portion together.c (posting together) 3=none ∧
    Pair.calculate together.c 3 none single=none ∧
    review together .author .ordinary=some (.overlap 2,⟨0,50,0⟩,none) ∧
    query together .whole .ordinary 3=some (.overlap 2,⟨0,50,0⟩,.proportional,0,50,2) ∧
    row together 2 .covered=some (50,0,2) ∧
    row together 3 .aboveShare=some (0,50,2) := by
  repeat' first | apply And.intro | rfl

def separate100 := file (halves 100 true) [line 1 2 2 100] 1
def shared100 := file (shared 100) [line 1 2 2 100] 1

theorem same100 :
    ask separate100 [0]=some 100 ∧ ask separate100 [2]=some 0 ∧
    ask separate100 [3]=some 100 ∧ ask separate100 [0,3]=some 100 ∧
    ask shared100 [0]=some 100 ∧ ask shared100 [2,3]=some 0 ∧
    Refund.credit shared100.c (posting shared100)=some 0 ∧
    Refund.funded shared100.c (posting shared100)=false ∧
    review separate100 .covered .ordinary=some (.each,⟨100,100,0⟩,none) ∧
    review shared100 .whole .ordinary=some (.overlap 2,⟨100,100,0⟩,none) ∧
    query shared100 .covered .ordinary 3=some (.overlap 2,⟨100,100,0⟩,.proportional,0,100,2) ∧
    row separate100 3 .broad=some (0,100,2) ∧
    row separate100 3 .aboveShare=none ∧
    row shared100 3 .aboveShare=some (0,100,2) := by
  repeat' first | apply And.intro | rfl



def high (v : Form) := file v [line 1 2 2 100] 1 (splitOne v.parts)

theorem aboveLimit :
    wire (high (shared 50))=some (.overlap 2,⟨50,50,0⟩,50) ∧
    wire (high (halves 50 true))=some (.each,⟨50,50,0⟩,50) ∧
    external (high (shared 50))=none ∧ external (high (halves 50 true))=none ∧
    row (high (shared 50)) 3 .broad=none ∧
    wire (high (halves 50 false))=some (.all,⟨0,100,0⟩,0) ∧
    row (high (halves 50 false)) 3=some (0,100,2) ∧
    wire shared100=some (.overlap 2,⟨100,100,0⟩,0) := by
  repeat' first | apply And.intro | rfl

def pair : File :=
  file (halves 60 false) [line 1 0 2 30,line 2 2 2 90] 2
    (fun i => if i=102 then some [⟨2,30⟩,⟨3,60⟩] else none)
def otherFirst := changeBank pair [line 1 3 2 30,line 2 2 2 90]
def several := file (halves 60 false) [line 1 0 2 11,line 2 0 2 19,line 3 2 2 90] 3
    (fun i => if i=103 then some [⟨2,30⟩,⟨3,60⟩] else none)



theorem earlierGiver :
    Pair.calculate pair.c 3 none pair.sheet=none ∧
    row pair 2=some (90,0,2) ∧ row pair 3=some (0,90,2) ∧
    row several 3=some (0,90,2) ∧
    external otherFirst=none ∧
    Pair.calculate otherFirst.c 3 none otherFirst.sheet=some ⟨30,0⟩ ∧
    Refund.portionOf Refund.Test.thirds 3=some (0,100,3) ∧
    external ⟨Refund.Test.thirds,none,single⟩=none := by
  repeat' first | apply And.intro | rfl

def on120 (p : Nat) :=
  file (halves 60 false) [line 1 2 2 p] 1
    (if p≤60 then single else splitOne [⟨2,60⟩,⟨3,p-60⟩])

theorem threshold :
    review (on120 100) .author .ordinary=some (.all,⟨20,100,20⟩,none) ∧
    row (on120 100) 3 .covered=none ∧
    row (on120 100) 3 .asPaid=some (0,100,2) ∧
    row (on120 100) 3 .aboveShare=some (0,80,2) ∧
    row (on120 100) 2 .aboveShare=some (120,0,2) ∧
    row (on120 59) 3 .aboveShare=some (0,0,2) ∧
    row (on120 60) 3 .aboveShare=some (0,0,2) ∧
    row (on120 60) 3 .asPaid=some (0,60,2) ∧
    row (on120 61) 3 .aboveShare=some (0,2,2) ∧
    row (on120 120) 3 .aboveShare=some (0,120,2) ∧
    row (on120 121) 3 .aboveShare=none ∧
    row (on120 0) 3 .asPaid=none := by
  repeat' first | apply And.intro | rfl

def pact := Pact.redistribute (fun i => if i=2 then 1 else 2)
theorem terms :
    review pair .author .unspecified=some (.all,⟨0,90,0⟩,none) ∧
    query pair .author pact 2=some (.all,⟨0,90,0⟩,.proportional,90,0,3) ∧
    row pair 3 .author pact=some (0,180,3) ∧
    row (payback pair [transfer 1 3 10]) 3 .author pact=some (0,150,3) ∧
    row pair 3 .author .ownExpense=some (0,0,1) ∧
    row pair 2 .author .ownExpense=some (90,0,1) ∧
    row (payback pair [transfer 1 3 1]) 3 .author .ownExpense=none ∧
    row pair 3 .author (.redistribute (fun _ => 0))=none ∧
    row separate100 3 .author pact=some (0,200,3) ∧
    external (adjusted separate100 pact)=some (.each,⟨100,100,0⟩) := by
  repeat' first | apply And.intro | rfl

def correct30 := file (shared 100) [line 1 0 3 30,line 2 2 2 70] 2
def misplaced := changeBank correct30 [line 1 0 2 30,line 2 2 2 70]
def cross := file (shared 100) [line 1 0 3 130,line 2 2 2 70] 2
    (splitOne [⟨3,100⟩,⟨2,30⟩])
theorem uncoveredFirst :
    external correct30=some (.overlap 2,⟨100,70,30⟩) ∧
    row correct30 3 .covered=none ∧
    row correct30 3 .aboveShare=some (0,40,2) ∧
    row correct30 3 .asPaid=some (0,70,2) ∧
    ask misplaced [2]=some 0 ∧ ask misplaced [0]=some 100 ∧
    external misplaced=none ∧
    external cross=some (.overlap 2,⟨0,70,0⟩) ∧
    row cross 3 .whole=some (0,70,2) := by
  repeat' first | apply And.intro | rfl

def third := file triple [line 1 0 2 20,line 2 2 2 100] 2
    (fun k => if k=102 then some [⟨2,10⟩,⟨3,30⟩,⟨4,60⟩] else none)
theorem fractional :
    row (payback third [transfer 1 3 33]) 3=some (0,1,3) ∧
    row (payback third [transfer 1 3 34]) 3=none ∧
    row (payback third [transfer 1 3 33]) 3 .aboveShare=some (0,2,6) ∧
    fits rest .author .ordinary 90 0=true ∧
    fits rest .author .ordinary 90 1=false ∧
    fits rest .author .ordinary 15 75=true ∧
    fits rest .author .ordinary 0 76=false ∧
    fits (payback rest [transfer 1 4 9]) .author .ordinary 81 0=true ∧
    fits (payback rest [transfer 1 4 9]) .author .ordinary 82 0=false ∧
    fits (payback rest [transfer 1 4 9]) .author .ordinary 15 66=true := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    external {rest with sheet:=single}=none ∧
    external {rest with sheet:=fun i => if i=102 then some [⟨3,30⟩,⟨4,59⟩] else none}=none ∧
    external {rest with force:=some (halves 60 false)}=none ∧
    external {rest with c:={rest.c with signatures:=rest.c.signatures.drop 1}}=none ∧
    external {rest with c:={rest.c with settled:=⟨4,3⟩}}=none ∧
    external {rest with c:={rest.c with cut:=⟨4,1⟩}}=none ∧
    external (changeBank rest [line 1 0 2 30,{line 2 2 3 90 with uid:=101}])=none ∧
    external (changeBank rest [line 2 2 3 90,line 3 0 2 30])=none ∧
    row {rest with c:={rest.c with weight:=fun i => if i=4 then 0 else i}} 3=none ∧
    row (payback rest [{transfer 1 3 5 with time:=rest.c.settled}]) 3=none ∧
    row (payback rest [{transfer 1 3 5 with uid:=101}]) 3=none ∧
    row (payback rest [transfer 1 3 5,transfer 1 3 5]) 3=none ∧
    row (payback rest [transfer 1 3 5 4]) 3=none ∧
    row (payback rest [transfer 1 3 5,transfer 2 4 45]) 3=some (0,150,6) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.Book.Account.PaymentRanks.Tests
