import Dogma.MixedClosingTrace
import Dogma.WindupPropertyTrials




set_option autoImplicit false
namespace Dogma.Windup.MixedClosing.Tests
open Disposal (Act File Lot Inventory Grant payments journal spent)
open Disposal.Trials (first second file entry finish seen parcel wire)

def toCreditor : Act := ⟨30,16,⟨5,0⟩,⟨8,2,5,.thing 90,1⟩⟩
def book90 : Book := ⟨⟨8,16,100,.agreement,2,5,.doAct,.thing 90,1⟩,entry,[toCreditor]⟩
def books55 (q : Book) : File := {file with claims := [first 10,q,second 4]}
def mixed := books55 book90
def grant (i who : Nat) : Grant := ⟨55,19,88,i,who,⟨7,3⟩,.yes⟩
def lot90 : Lot := ⟨90,2,.yes,.yes⟩
def lot92 : Lot := ⟨92,2,.yes,.yes⟩
def opening : Inventory :=
  ⟨mixed,[6,7],[lot90,parcel,lot92],[grant 91 6,grant 92 7],.yes⟩
def give (id pos i who : Nat) : Act := ⟨id,19,⟨7,pos⟩,⟨88,2,who,.thing i,1⟩⟩
def one := wire 33 19 88 2 6 1 ⟨7,3⟩
def x := give 34 4 91 6
def three := wire 35 19 88 2 6 3 ⟨7,5⟩
def y := give 36 6 92 7
def allActs := [one,x,three,y]


def observed := {opening with lots := [parcel,lot92]}

theorem review3899 :
    Trace.Admissible (payments mixed ++ allActs) ∧ Record book90 ∧
    Received book90.obligation finish book90.settled 1 ∧
    decideCase book90 finish seen (.noException .debtor .yes) = some ⟨.settled,none,0⟩ ∧
    Disposal.line mixed book90 = false ∧ Disposal.close mixed = none ∧
    Disposal.distribute observed allActs = none ∧
    Disposal.distribute {observed with file := file} allActs = some (0,[]) :=
  ⟨(Trace.ordered_iff ..).mp rfl,(records ..).mp rfl,(received_iff ..).mp rfl,
    rfl,rfl,rfl,rfl,rfl⟩


theorem applicable55 : Applicable opening allActs := by
  refine ⟨⟨(checkAll_iff ..).mp rfl,(Disposal.audit_iff ..).mp ?_ |>.1⟩,?_⟩
  · rfl
  · exact Nat.le_refl 18

theorem outcome55 (n : Nat) (ks : List Key) :
    distribute opening allActs = some (n,ks) ↔ n = 0 ∧ ks = [] := by
  rw [distribute_iff,and_iff_right applicable55.1]
  change 18 + n = 18 ∧ ks = [] ↔ _
  exact and_congr (by omega) Iff.rfl

theorem full : distribute opening allActs = some (0,[]) :=
  (outcome55 ..).mpr ⟨rfl,rfl⟩

theorem closing2736 :
    book90 ∈ opening.file.claims ∧ toCreditor ∈ journal opening.file ∧
    Received book90.obligation finish (journal opening.file ++ allActs) 1 ∧
    (atClose book90).openAmount = 0 ∧ spent book90.settled = 0 ∧
    spent (payments mixed) = 14 ∧ close mixed = some (0,4) ∧
    (residue opening).lots = observed.lots ∧ distribute opening [] = some (4,[91,92]) := by
  have m : book90 ∈ opening.file.claims := by decide
  have h := settledThing (balance full).1 m (i:=90) rfl
  exact ⟨m,by decide,wholeReceipt full m (i:=90) rfl,h.2.1,h.2.2.2.1,rfl,
    (balance full).1,rfl,(prefixBalance (xs:=[]) (ys:=allActs) full).1⟩

theorem stages2736b :
    distribute opening [one] = some (3,[91,92]) ∧
    distribute opening [one,x] = some (3,[92]) ∧
    distribute opening [one,x,three] = some (0,[92]) ∧
    distribute opening [one,three] = some (0,[91,92]) ∧
    distribute opening [x,y] = some (4,[]) ∧
    Disposal.Delivered (residue opening) allActs 91 6 ∧
    Disposal.Delivered (residue opening) allActs 92 7 ∧
    distribute opening allActs = some (0,[]) := by
  have d := ((bridge ..).mp full).2
  exact ⟨(prefixBalance (xs:=[one]) (ys:=[x,three,y]) full).1,
    (prefixBalance (xs:=[one,x]) (ys:=[three,y]) full).1,
    (prefixBalance (xs:=[one,x,three]) (ys:=[y]) full).1,rfl,rfl,
    (Disposal.delivery_iff d ..).mpr ⟨x,by decide,rfl,rfl⟩,
    (Disposal.delivery_iff d ..).mpr ⟨y,by decide,rfl,rfl⟩,full⟩

def regrant := {opening with grants := grant 90 6 :: opening.grants}
def try90 := give 37 7 90 6


theorem block90 (gs : List Grant) (xs : List Act) (z : Act) (m : z ∈ xs)
    (o : z.what.object = .thing 90) :
    distribute {opening with grants := gs} xs = none := by
  cases e : distribute {opening with grants := gs} xs with
  | none => rfl
  | some w =>
    obtain ⟨n,ks⟩ := w
    exact False.elim ((noReissue e (q:=book90) (i:=90) (by change book90 ∈ mixed.claims; decide) rfl).2.1 z m o)

theorem attempt90 :
    distribute {regrant with file := file} [try90] = some (4,[91,92]) ∧
    distribute regrant [try90] = none ∧
    distribute regrant (allActs ++ [try90]) = none ∧
    distribute regrant [] = none ∧
    distribute observed [] = none ∧
    distribute {opening with lots := lot90 :: opening.lots} [] = none ∧
    distribute {opening with lots := [{lot90 with free := .unknown},parcel,lot92]} [] = none ∧
    distribute {opening with lots := [{lot90 with owner := 5},parcel,lot92]} [] = none := by
  exact ⟨rfl,block90 regrant.grants _ try90 (List.mem_cons_self ..) rfl,
    block90 regrant.grants _ try90 (by decide) rfl,rfl,rfl,rfl,rfl,rfl⟩

def change (d : Act) := books55 {book90 with settled := [d]}
def whenAt (t : Moment) := {opening with file := change {toCreditor with time := t}}
def altBook (i : Key) : Book :=
  ⟨⟨10,21,105,.agreement,2,8,.doAct,.thing i,1⟩,entry,
    [⟨38,21,⟨5,1⟩,⟨10,2,8,.thing i,1⟩⟩]⟩
def plus (i : Key) := {mixed with claims := altBook i :: mixed.claims}


theorem twoCreditors :
    Record (altBook 90) ∧ Received (altBook 90).obligation finish (altBook 90).settled 1 ∧
    close (plus 90) = none ∧ close (plus 93) = some (0,4) ∧
    distribute {opening with file := plus 93} [] = none ∧
    distribute {opening with file := plus 93, lots := ⟨93,2,.yes,.yes⟩ :: opening.lots}
      allActs = some (0,[]) := by
  exact ⟨(records ..).mp rfl,(received_iff ..).mp rfl,rfl,rfl,rfl,rfl⟩

theorem badRows :
    close (books55 {book90 with settled := []}) = none ∧
    close (books55 {book90 with settled := [toCreditor,{toCreditor with uid := 38,time := ⟨6,0⟩}]}) = none ∧
    close (change {toCreditor with what := {toCreditor.what with recipient := 6}}) = none ∧
    close (change {toCreditor with what := {toCreditor.what with giver := 8}}) = none ∧
    close (change {toCreditor with what := {toCreditor.what with forKey := 9}}) = none ∧
    close (change {toCreditor with deal := 20}) = none ∧
    close (change {toCreditor with what := {toCreditor.what with object := .thing 91}}) = none ∧
    close (change {toCreditor with what := {toCreditor.what with object := .money 1}}) = none ∧
    close (change {toCreditor with what := {toCreditor.what with units := 2}}) = none ∧
    close (change {toCreditor with what := {toCreditor.what with units := 0}}) = none ∧
    close (books55 {book90 with obligation := {book90.obligation with units := 2}}) = none ∧
    close (books55 {book90 with entry := {entry with id := 56}}) = none ∧
    close (change {toCreditor with time := finish}) = none ∧
    close {mixed with complete := .unknown} = none ∧
    close {mixed with noOther := .unknown} = none := by
  repeat' first | apply And.intro | rfl

def under := {opening with file := {mixed with cash := 12,claims := [first 8,book90,second 4]}}
def sameDebt := books55 {book90 with
  obligation := {book90.obligation with deal := 17,key := 7}
  settled := [{toCreditor with deal := 17,what := {toCreditor.what with forKey := 7}}]}
def onDebt := wire 33 16 8 2 6 1 ⟨7,3⟩
def copyId := {one with uid := 30}
def rightRow := books55 {book90 with
  obligation := {book90.obligation with object := .right 90}
  settled := [{toCreditor with what := {toCreditor.what with object := .right 90}}]}



theorem projectionAttacks :
    Disposal.distribute (residue opening) [copyId] = some (3,[91,92]) ∧
    distribute opening [copyId] = none ∧
    Disposal.distribute (residue opening) [onDebt] = some (3,[91,92]) ∧
    distribute opening [onDebt] = none ∧
    distribute {opening with grants := [{grant 91 6 with deal := 16,key := 8}]} [] = none ∧
    close (change {toCreditor with uid := 31}) = none ∧
    close (change {toCreditor with time := ⟨7,2⟩}) = none ∧
    close sameDebt = none ∧
    Disposal.distribute (residue (whenAt ⟨7,4⟩)) [one] = some (3,[91,92]) ∧
    distribute (whenAt ⟨7,4⟩) [one] = none ∧
    distribute (whenAt ⟨7,3⟩) [one] = none ∧
    distribute (whenAt ⟨7,3⟩) [x] = some (4,[92]) ∧
    distribute opening [one] = some (3,[91,92]) := by
  repeat' first | apply And.intro | rfl

theorem limits2736 :
    close under.file = some (2,0) ∧
    decideCase (first 8) finish seen (.noException .debtor .yes) = some ⟨.ceased,none,2⟩ ∧
    distribute under [x] = none ∧
    close {mixed with cash := 13} = none ∧
    close {mixed with cash := 14} = some (0,0) ∧
    distribute {opening with file := {mixed with cash := 14}} [x,y] = some (0,[]) ∧
    distribute opening [one,{three with what := {three.what with units := 4}}] = none ∧
    distribute opening [x,give 37 7 91 6] = none ∧
    distribute opening [give 34 4 91 7] = none ∧
    distribute {opening with complete := .unknown} [] = none ∧
    distribute {opening with grants := [{grant 91 6 with approved := .unknown}]} [x] = none ∧
    close rightRow = none ∧
    distribute opening [{x with what := {x.what with object := .right 91}}] = none := by
  refine ⟨rfl,rfl,noSurplus (r:=2) (m:=0) rfl (by decide),?_⟩
  repeat' first | apply And.intro | rfl

def withFund (cash : Nat) : Inventory :=
  {opening with file := {Disposal.Trials.joint cash with claims := mixed.claims}}
def justOne := {opening with
  file := {mixed with claims := [book90],cash := 0}
  lots := [lot90]
  grants := []}

theorem boundary :
    distribute justOne [] = some (0,[]) ∧
    close (withFund 18).file = none ∧
    distribute (withFund 24) allActs = some (0,[]) ∧
    distribute (withFund 24) [{one with uid := 42}] = none ∧
    distribute (withFund 23) allActs = none ∧
    distribute {opening with file := {mixed with s := ⟨14,1⟩}} [] = none ∧
    distribute {opening with file := {mixed with c := ⟨12,1⟩}} [] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Windup.MixedClosing.Tests
