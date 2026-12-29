import Dogma.OffsetAgreement
set_option autoImplicit false
namespace Dogma.Offset.Hearing.Examples

def atDay (n : Nat) : Moment := ⟨n,0⟩
def money (key units : Nat) (side : Bool) (stamp : Nat) : Claim :=
  {b:=⟨key,17,8,.agreement,if side then 2 else 1,if side then 1 else 2,.doAct,.money 9,units⟩,
   term:=.on (atDay stamp)}
def record (a b q : Nat) (arrival := 3) : File :=
  {d:=⟨money 20 b false 1,money 10 a true 2,
     ⟨43,17,atDay 1,⟨1,2,10,20,q,some (atDay arrival)⟩⟩,none⟩,
   bornActive:=atDay 0,bornPassive:=atDay 0}
def normal := record 12 8 12
def closePair (f : File) (n := 3) (v : Policy := {}) :=
  applyLimit v f (atDay n) (sheet f.d).start
def grain (kind : Nat) (grade := true) : File :=
  let a := normal.d.active
  let b := normal.d.passive
  let x := {a with b:={a.b with object:=.thing 11,units:=1},fungible:=grade}
  let y := {b with b:={b.b with object:=.thing kind,units:=1},fungible:=grade}
  {normal with d:={normal.d with active:=x,passive:=y}}

theorem origin :
    closePair normal 2=some ⟨8,12,0,0⟩ ∧
    closePair normal 3=some ⟨0,4,0,8⟩ ∧
    closePair normal 3 {checkAt:=.sent}=some ⟨8,12,0,0⟩ ∧
    closePair {normal with d:={normal.d with delegated:=none,notice:={normal.d.notice with what:={normal.d.notice.what with toParty:=8}}}}=some ⟨8,12,0,0⟩ ∧
    closePair (grain 11)=some ⟨0,0,0,1⟩ ∧
    closePair (grain 12)=some ⟨1,1,0,0⟩ ∧
    closePair (grain 11 false)=some ⟨1,1,0,0⟩ := by
  repeat' first | apply And.intro | rfl

def swapObjects (f : File) (a b : Object) (x := true) (y := true) :=
  let c := f.d.active
  let d := f.d.passive
  {f with d:={f.d with active:={c with b:={c.b with object:=a},fungible:=x}, passive:={d with b:={d.b with object:=b},fungible:=y}}}

theorem grade :
    closePair (swapObjects normal (.work 1) (.work 1))=some ⟨8,12,0,0⟩ ∧
    closePair (swapObjects normal (.help 1) (.help 1))=some ⟨8,12,0,0⟩ ∧
    closePair (swapObjects normal (.service 1) (.service 1))=some ⟨8,12,0,0⟩ ∧
    closePair (swapObjects normal (.thing 1) (.thing 1))=some ⟨0,4,0,8⟩ ∧
    closePair (swapObjects normal (.thing 1) (.thing 1) true false)=some ⟨8,12,0,0⟩ ∧
    closePair (swapObjects normal (.thing 1) (.thing 2))=some ⟨8,12,0,0⟩ ∧
    closePair (swapObjects normal (.money 1) (.money 2))=some ⟨8,12,0,0⟩ ∧
    closePair (swapObjects normal (.money 1) (.money 1) false false)=some ⟨0,4,0,8⟩ := by
  repeat' first | apply And.intro | rfl

def objector := {normal with protested:=true,reasonable:=true}
theorem belief :
    closePair {normal with protested:=true}=some ⟨0,4,0,8⟩ ∧
    closePair objector=some ⟨0,4,0,8⟩ ∧
    closePair objector 3 {objection:=.justifiedBelief}=some ⟨8,12,0,0⟩ ∧
    closePair {objector with availableRight:=.no}=some ⟨8,12,0,0⟩ ∧
    closePair {objector with availableRight:=.unknown}=none ∧
    verdict {} {normal with availableRight:=.unknown} (atDay 3)=.unknown ∧
    verdict {} {normal with availableRight:=.conflict} (atDay 3)=.conflict ∧
    closePair {normal with bornActive:=atDay 4}=some ⟨8,12,0,0⟩ := by
  repeat' first | apply And.intro | rfl

def later := {normal with d:={normal.d with passive:=money 20 8 false 4},canPrepay:=true}
def active (term : Term) (law := false) :=
  {normal with d:={normal.d with active:={normal.d.active with term,permittedEarly:=law}}}
def social := {later with d:={later.d with passive:={later.d.passive with bars:=[.alimony]}}}
theorem time :
    closePair later=some ⟨0,4,0,8⟩ ∧
    closePair later 3 {mature:=.symmetric}=some ⟨8,12,0,0⟩ ∧
    closePair {later with canPrepay:=false}=some ⟨8,12,0,0⟩ ∧
    closePair social=some ⟨8,12,0,0⟩ ∧
    closePair (active .missing)=some ⟨0,4,0,8⟩ ∧
    closePair (active .demand)=some ⟨0,4,0,8⟩ ∧
    closePair (active (.on (atDay 4)))=some ⟨8,12,0,0⟩ ∧
    closePair (active (.on (atDay 4)) true)=some ⟨0,4,0,8⟩ := by
  repeat' first | apply And.intro | rfl

def difference (thing : Bool) :=
  let f := record 1200 1200 800
  let x := {f with prohibited:=true}
  let y := f.d.passive
  let z := {y with b:={y.b with object:=.thing 77,units:=3},term:=.on (atDay 30)}
  if thing then {x with d:={x.d with passive:=z,active:=money 10 1200 true 25}} else x

def offer (thing signed : Bool) : Pact.File :=
  let t := Pact.Terms.mk 9 10 20 800 (if thing then 2 else 800) (atDay 3)
  let a := sheet (difference thing).d
  ⟨a,t,[(1,t,a)] ++ if signed then [(2,t,a)] else [],true,false,true⟩

theorem bargain :
    Pact.settlement (offer true true) (atDay 3)=some ⟨400,1⟩ ∧
    Pact.settlement (offer false true) (atDay 3)=some ⟨400,400⟩ ∧
    Pact.settlement (offer false false) (atDay 3)=none ∧
    Pact.settlement {offer true true with blocked:=true} (atDay 3)=none ∧
    closePair (difference false)=some ⟨1200,1200,0,0⟩ ∧
    closePair {difference true with prohibited:=false}=some ⟨3,1200,0,0⟩ ∧
    closePair {difference false with prohibited:=false}=some ⟨400,400,0,800⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Hearing.Examples
