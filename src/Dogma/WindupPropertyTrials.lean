import Dogma.WindupPropertyLedger
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

namespace Dogma.Windup.Disposal.Trials



def finish : Moment := ⟨12,2⟩
def seen : Moment := ⟨14,2⟩
def late : Moment := ⟨16,0⟩
def entry : Entry := ⟨55,2,finish,.liquidation,.yes,seen,.unknown⟩
def wire (i d k src dst amount : Nat) (t : Moment) : Act :=
  ⟨i,d,t,⟨k,src,dst,.money 1,amount⟩⟩
def first (n : Nat) : Book :=
  ⟨⟨7,17,101,.agreement,2,3,.doAct,.money 1,10⟩,entry,[wire 31 17 7 2 3 n ⟨4,0⟩]⟩
def second (n : Nat) : Book :=
  ⟨⟨9,18,102,.agreement,2,4,.doAct,.money 1,4⟩,entry,[wire 32 18 9 2 4 n ⟨7,2⟩]⟩
def file : File := ⟨entry,finish,seen,1,18,[first 10,second 4],[],[],.yes,.yes⟩
def parcel : Lot := ⟨91,2,.yes,.yes⟩
def grant : Grant := ⟨55,19,88,91,6,⟨6,0⟩,.yes⟩
def inv : Inventory := ⟨file,[6,7],[parcel],[grant],.yes⟩
def item91 : Act := ⟨33,19,⟨7,3⟩,⟨88,2,6,.thing 91,1⟩⟩
def part6 := wire 33 19 88 2 6 2 ⟨7,3⟩
def more6 := wire 34 19 88 2 6 2 ⟨7,4⟩
def last6 := wire 35 19 88 2 6 2 ⟨7,5⟩
def issue := [item91,more6,last6]
def old (cash : Nat) (x : Act) : Order.Estate := ⟨entry,1,file.claims,⟨cash,x,[6,7]⟩,.yes⟩
def under := {file with claims := [first 8,second 4], cash := 12}

theorem closing2736 :
    Pool.closedBook (old 18 (wire 33 19 88 2 6 4 ⟨7,3⟩)) finish seen .yes = none ∧
    close file = some (0,4) ∧ close {file with cash := 14} = some (0,0) ∧
    close {file with cash := 13} = none ∧ close under = some (2,0) ∧
    close {under with noOther := .unknown} = none ∧
    close {under with noOther := .no} = none ∧
    close {under with noOther := .conflict} = none ∧
    close {file with s := ⟨14,1⟩} = none ∧ close {file with c := ⟨12,1⟩} = none ∧
    close {file with complete := .unknown} = none ∧
    close {file with claims := [first 8,second 6]} = none ∧
    close {file with claims := [first 10,first 10],cash := 20} = none ∧
    close {file with claims := [first 10,{second 4 with entry := {entry with id := 56}}]} = none ∧
    close {file with claims := [first 10,{second 4 with settled := [wire 31 18 9 2 4 4 ⟨7,2⟩]}]} = none ∧
    rights {inv with file := under} item91.time = none ∧
    distribute {inv with file := under} [item91] = none := by
  repeat' first | apply And.intro | rfl



theorem changedEstate28 :
    Pool.ready (old 14 item91) = false ∧
    distribute {inv with file := {file with cash := 14}} [item91] = some (0,[]) ∧
    distribute {inv with file := {file with cash := 14}}
      [{item91 with what := {item91.what with recipient := 7}}] = none ∧
    Pool.ready (old 18 part6) = false ∧ Pool.ready (old 18 more6) = false ∧
    distribute inv [part6,more6] = some (0,[91]) ∧
    distribute inv [part6,{more6 with uid := 33}] = none ∧
    distribute inv [part6,{more6 with what := {more6.what with recipient := 7}}] = some (0,[91]) := by
  repeat' first | apply And.intro | rfl

theorem sequence2736b :
    rights inv ⟨7,2⟩ = none ∧
    pending inv [] item91.time = some [⟨88,19,55,.corporate,2,6,.doAct,.thing 91,1⟩] ∧
    distribute inv [] = some (4,[91]) ∧
    distribute inv [item91] = some (4,[]) ∧
    pending inv [item91] more6.time = some [] ∧
    distribute inv [item91,more6] = some (2,[]) ∧
    distribute inv issue = some (0,[]) ∧
    Delivered inv issue 91 6 ∧
    distribute {inv with lots := [parcel,⟨92,2,.yes,.yes⟩]} issue = some (0,[92]) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  exact (delivery_iff (p:=inv) (xs:=issue) (n:=0) (ks:=[]) rfl 91 6).mpr
    ⟨item91,List.mem_cons_self ..,rfl,rfl⟩

def again := {item91 with uid := 36,time := ⟨7,6⟩}
def changed (a : Delivery) := distribute inv [{item91 with what := a}]
def withFile (f : File) := distribute {inv with file := f} issue

theorem attacks :
    distribute inv [again] = some (4,[]) ∧
    distribute inv [item91,more6,last6,again] = none ∧
    distribute inv [item91,{more6 with uid := 33}] = none ∧
    distribute inv [item91,{more6 with uid := 32}] = none ∧
    distribute inv [item91,more6,{last6 with uid := 34}] = none ∧
    distribute inv [item91,{more6 with time := item91.time}] = none ∧
    distribute inv [{item91 with time := ⟨7,2⟩}] = none ∧
    distribute inv [{item91 with time := finish}] = none ∧
    distribute inv [{item91 with time := ⟨12,1⟩}] = some (4,[]) ∧
    distribute inv [{item91 with deal := 20}] = none ∧
    changed {item91.what with object := .thing 92} = none ∧
    changed {item91.what with giver := 9} = none ∧
    changed {item91.what with units := 2} = none ∧
    changed {item91.what with forKey := 89} = none ∧
    distribute inv [item91,more6,{last6 with what := {last6.what with units := 3}}] = none ∧
    distribute inv [item91,{more6 with what := {more6.what with units := 0}}] = none ∧
    distribute inv [item91,{more6 with what := {more6.what with object := .money 2}}] = none ∧
    distribute inv [item91,{more6 with what := {more6.what with recipient := 5}}] = none ∧
    distribute inv [item91,wire 34 17 7 2 6 2 ⟨7,4⟩] = none ∧
    distribute inv [wire 33 19 88 2 6 4 item91.time] = some (0,[91]) ∧
    withFile {file with claims := [first 9,second 4]} = none ∧
    withFile {file with noOther := .unknown} = none := by
  repeat' first | apply And.intro | rfl

theorem titleAttacks :
    distribute {inv with lots := [parcel,parcel]} issue = none ∧
    distribute {inv with lots := [{parcel with owner := 1}]} issue = none ∧
    distribute {inv with lots := [{parcel with title := .unknown}]} issue = none ∧
    distribute {inv with lots := [{parcel with free := .no}]} issue = none ∧
    distribute {inv with grants := [grant,{grant with who := 7}]} issue = none ∧
    distribute {inv with grants := []} issue = none ∧
    distribute {inv with grants := [{grant with approved := .unknown}]} issue = none ∧
    distribute {inv with grants := [{grant with registry := 56}]} issue = none ∧
    distribute {inv with grants := [{grant with since := more6.time}]} issue = none ∧
    distribute {inv with members := [7]} issue = none ∧
    distribute {inv with complete := .unknown} issue = none ∧
    distribute {inv with grants := []} [part6,more6] = some (0,[91]) := by
  repeat' first | apply And.intro | rfl


def law : Mandate := ⟨.statute,⟨5,0⟩,55,2,8,3,17,7,true⟩
def shifted (m : Mandate) : File :=
  {file with cash := 16,claims := [second 4],shifts := [⟨first 8,m,.yes⟩]}

theorem shift2736 :
    decideCase (first 8) finish seen (.noException .debtor .yes) = some ⟨.ceased,none,2⟩ ∧
    decideCase (first 8) finish seen (.reassigned law) =
      some ⟨.reassigned,some ⟨7,17,101,.agreement,8,3,.doAct,.money 1,2⟩,0⟩ ∧
    close (shifted law) = some (0,4) ∧ withFile (shifted law) = some (0,[]) ∧
    withFile (shifted {law with basis := .legalAct}) = some (0,[]) ∧
    withFile (shifted {law with basis := .agreement}) = none ∧
    withFile (shifted {law with beneficiary := 4}) = none ∧
    withFile (shifted {law with validFrom := ⟨7,4⟩}) = none ∧
    withFile {shifted law with shifts := [⟨first 8,law,.unknown⟩]} = none ∧
    withFile {shifted law with claims := [first 10,second 4],cash := 26} = none := by
  repeat' first | apply And.intro | rfl

def plan (d : Deal) : Fund.Plan :=
  ⟨⟨⟨71,d,103,.injury,2,5,.doAct,.money 1,6⟩,entry,[]⟩,
    ⟨.legalAct,⟨5,0⟩,55,2,8,5,d,71,true⟩,80,1,60,63,2⟩
def cap := wire 41 20 80 2 8 6 ⟨7,1⟩
def service := wire 42 20 71 8 5 6 ⟨15,1⟩
def joint (n : Nat) (acts := [cap,service]) : File :=
  {file with cash := n,c := late,s := late,funds := [⟨plan 20,acts,0⟩]}
def additional : Series := ⟨plan 21,[wire 43 21 80 2 8 6 ⟨7,0⟩],0⟩
def pair (n : Nat) := {joint n with funds := (joint n).funds ++ [additional]}

theorem fund2736 :
    close (joint 24) = some (0,4) ∧ close (joint 24 [cap]) = some (0,4) ∧
    withFile (joint 24) = some (0,[]) ∧ withFile (joint 24 [cap]) = some (0,[]) ∧
    withFile (joint 18) = none ∧ withFile (joint 23) = none ∧
    withFile (joint 25) = some (1,[]) ∧
    withFile (joint 24 [service]) = none ∧
    withFile {joint 24 with funds := [⟨plan 20,[wire 41 20 80 2 8 5 ⟨7,1⟩,service],1⟩]} = none ∧
    withFile (joint 24 [{cap with uid := 31},service]) = none ∧
    withFile (joint 24 [cap,{service with uid := 33}]) = none ∧
    withFile (joint 24 [{cap with uid := 34},service]) = none ∧
    withFile (joint 24 [{cap with time := ⟨7,2⟩},service]) = none ∧
    rights {inv with file := joint 24 [{cap with time := ⟨8,1⟩},service]} item91.time = none ∧
    withFile (joint 24 [{cap with time := ⟨8,1⟩},service]) = none ∧
    withFile (pair 30) = some (0,[]) ∧ withFile (pair 24) = none ∧
    withFile {pair 30 with funds := (joint 30).funds ++
      [{additional with acts := [wire 41 21 80 2 8 6 ⟨7,0⟩]}]} = none ∧
    withFile {joint 10 [cap] with claims := []} = some (0,[]) ∧
    withFile {joint 9 [cap] with claims := []} = none := by
  repeat' first | apply And.intro | rfl


def single := wire 33 19 88 2 6 4 ⟨7,3⟩
theorem originalTiming :
    Pool.ready (old 18 single) = true ∧
    Pool.ready (old 18 {single with time := ⟨7,2⟩}) = false ∧
    distribute inv [single] = some (0,[91]) ∧
    distribute inv [{single with time := ⟨7,2⟩}] = none ∧
    Trace.ordered (payments file ++ [part6,more6]) = true ∧
    Trace.ordered (payments file ++ [part6,{more6 with uid := 33}]) = false := by
  repeat' first | apply And.intro | rfl

end Dogma.Windup.Disposal.Trials
