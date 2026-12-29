import Dogma.OpenTranchesBridge
import Dogma.TeamCashTests
import Dogma.TeamVersionTests

set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches.Tests
open Book Book.Account
open Book.Account.Tests (line)
open Book.Cases (sign)
open Book.Edition.Tests (second)

def terms (n : Nat) : Act.Terms := ⟨loan 7 n,[2,3],77⟩
def pair (n x y : Nat) : Form := ⟨terms n, [⟨2,x⟩,⟨3,y⟩], true, .silent⟩
def short := pair 100 40 59
def quarters := pair 100 25 25
def shared := {quarters with change := .common 2}
def one := unlimited (terms 1)
def start : Moment := ⟨4,0⟩
def finish : Moment := ⟨4,7⟩

def file (v : Form) (xs : List Line := []) : File :=
  { v := v, signs := Cases.signed v, start := start, stop := finish, lines := xs }

def ask (v : Form) (ps : List Person) (xs : List Line := []) := run (file v xs) ps


theorem under99 :
    signed short (Cases.signed short) start = true ∧ proper short = false ∧
    legacy (file short) [2] = none ∧ legacy (file short) [0] = none ∧
    legacy (file (pair 99 40 59)) [2] = some 40 ∧
    ask short [2] = some 40 ∧ ask short [3] = some 59 ∧ ask short [2,2] = some 40 ∧
    ask short [2,3] = some 99 ∧ ask short [0] = some 100 ∧ ask short [0,2] = some 100 ∧
    gap short = 1 ∧ ask (pair 99 40 59) [0] = some 99 := by
  repeat' first | apply And.intro | rfl

theorem paidShare :
    ask short [2] [line 1 0 2 39] = some 1 ∧
    ask short [3] [line 1 0 2 39] = some 59 ∧
    ask short [0,2] [line 1 0 2 39] = some 61 ∧
    ask short [2] [line 1 2 2 40] = some 0 ∧
    ask short [3] [line 1 2 2 40] = some 59 ∧
    ask short [0] [line 1 2 2 40] = some 60 ∧
    ask short [2,3] [line 1 2 2 40,line 2 3 3 59] = some 0 ∧
    ask short [0] [line 1 2 2 40,line 2 3 3 59] = some 1 := by
  repeat' first | apply And.intro | rfl


theorem incidence :
    ask short [0] [line 1 0 2 1] = some 99 ∧ ask short [0] [line 1 0 0 1] = some 99 ∧
    ask short [2] [line 1 0 2 1] = some 39 ∧ ask short [2] [line 1 0 0 1] = some 40 ∧
    ask short [2,3] [line 1 0 2 1] = some 98 ∧ ask short [2,3] [line 1 0 0 1] = some 99 ∧
    ask short [0] [line 1 0 0 2] = none ∧ ask short [0] [line 1 2 0 1] = none := by
  repeat' first | apply And.intro | rfl

def cash := file short [line 1 0 2 40]
def alternate := {cash with sheet := fun uid => if uid = 101 then some [⟨2,39⟩,⟨0,1⟩] else none}



theorem sameReceipt :
    cash.lines = alternate.lines ∧
    run cash [0] = some 60 ∧ run alternate [0] = some 60 ∧
    run cash [2] = some 0 ∧ run alternate [2] = some 1 ∧
    run cash [3] = some 59 ∧ run alternate [3] = some 59 := by
  repeat' first | apply And.intro | rfl

def split (who : Person) (size : Nat) : File :=
  {file short [line 1 who 2 size] with
    sheet := fun id => if id = 101 then some [⟨2,40⟩,⟨3,1⟩,⟨0,1⟩] else none}

theorem receipt :
    run (split 0 42) [0] = some 58 ∧ run (split 0 42) [2] = some 0 ∧
    run (split 0 42) [3] = some 58 ∧ run (split 2 42) [0] = none ∧
    run (split 0 41) [0] = none ∧
    ask short [0] [line 1 2 2 41] = none ∧ ask short [0] [line 1 2 3 1] = none ∧
    ask short [3] [line 1 2 2 1,line 1 2 2 1] = none ∧
    ask short [0] [line 1 2 2 40 true 4] = none ∧
    ask short [0] [{line 1 2 2 40 with uid := 1}] = none := by
  repeat' first | apply And.intro | rfl



def withZero := {pair 1 1 0 with limited := false}

theorem unitDebt :
    one.parts = [] ∧ legacy (file one) [2] = none ∧
    legacy (file withZero) [2] = none ∧ ask withZero [3] = some 1 ∧
    ask one [2] = some 1 ∧ ask one [3] = some 1 ∧ ask one [2,3] = some 1 ∧
    ask one [0,2,3] = some 1 ∧ ask one [3] [line 1 2 0 1] = some 0 ∧
    ask one [0] [line 1 2 0 1] = some 0 ∧ ask one [2] [line 1 3 0 1] = some 0 ∧
    ask one [2,3] [line 1 0 0 1] = some 0 ∧ ask one [2] [line 1 3 0 2] = none := by
  repeat' first | apply And.intro | rfl


theorem unitContrast (other : File) (same : other.v.header = terms 1) (ps : List Person) :
    legacy other ps = none ∧ run (opening one (Cases.signed one) start) [2,3] = some 1 := by
  refine ⟨(oldBlocked other ps (.inr ?_)).2, rfl⟩
  rw [same]
  exact Nat.lt_succ_self 1

def plain := unlimited (terms 100)

theorem singlePool :
    ask plain [2] = some 100 ∧ ask plain [3,2,3] = some 100 ∧
    ask plain [3] [line 1 2 0 40] = some 60 ∧
    ask plain [3] [line 1 2 0 40 false] = some 100 ∧
    run {file plain [line 1 2 0 40] with stop := start} [3] = some 100 ∧
    ask {plain with change := .other} [2] = none ∧
    ask plain [1] = none ∧ ask plain [2,9] = none ∧ ask plain [] = none := by
  repeat' first | apply And.intro | rfl


theorem twoQuarters :
    legacy (file quarters) [2] = none ∧ legacy (file quarters) [2,3] = none ∧
    ask quarters [2] = some 25 ∧ ask quarters [3] = some 25 ∧
    ask quarters [2,3] = some 50 ∧ ask quarters [0,3] = some 100 ∧
    ask shared [2,3] = some 25 ∧ ask shared [3] = some 25 ∧
    ask quarters [3] [line 1 2 2 25] = some 25 ∧
    ask shared [3] [line 1 2 2 25] = some 0 ∧
    ask shared [0] [line 1 2 2 25] = some 75 ∧
    ask shared [3] [line 1 3 3 25] = none := by
  repeat' first | apply And.intro | rfl

def bilateral (i : Person) := unlimited {terms 1 with members := [i], clause := 80+i}
def apart : List Sign :=
  [sign (bilateral 2) 1, sign (bilateral 2) 2,
    ⟨4,11,⟨2,1⟩,(1,bilateral 3)⟩, ⟨5,11,⟨2,2⟩,(3,bilateral 3)⟩]

def mixed := [sign quarters 1, sign shared 2, sign shared 3]

theorem signatures :
    run {file one with signs := apart} [2] = none ∧
    Act.evidence one.header (apart.map project) start .yes = .no ∧
    Act.evidence one.header (apart.map project) start .unknown = .unknown ∧
    run {file one with signs := apart ++ (second one).map (fun x => {x with time := ⟨3,x.uid⟩})} [2] = some 1 ∧
    Act.common shared.header (mixed.map project) start = true ∧
    run {file shared with signs := mixed} [2,3] = none ∧
    run {file quarters with signs := mixed} [2,3] = none ∧
    run {file one with signs := (Cases.signed one).take 2} [2] = none ∧
    run {file short with start := ⟨1,2⟩} [2] = none := by
  repeat' first | apply And.intro | rfl

def full := pair 100 40 60
def disputed (v : Form) (f : Option Form := none) : File :=
  {file v with signs := Cases.signed full ++ second quarters, force := f}


theorem competing :
    legacy (disputed full) [2] = some 40 ∧ run (disputed full) [2] = none ∧
    run (disputed quarters) [2] = none ∧ run (disputed full (some full)) [2] = some 40 ∧
    run (disputed quarters (some quarters)) [2] = some 25 ∧
    run (disputed full (some quarters)) [2] = none ∧
    run {disputed full with start := ⟨2,2⟩} [2] = some 40 := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    ask full [0,2] [line 1 0 2 39] = some 61 ∧
    ask {full with limited := false} [3] [line 1 2 2 40] = some 60 ∧
    ask (pair 100 40 61) [2] = none ∧ ask (pair 100 25 0) [2] = none ∧
    ask {short with parts := [⟨2,40⟩]} [2] = none ∧
    ask {short with parts := [⟨2,40⟩,⟨2,59⟩]} [2] = none ∧
    ask {short with change := .common 2} [2] = none ∧
    ask {quarters with change := .other} [2] = none ∧
    ask (unlimited (terms 0)) [3] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.OpenTranches.Tests
