import Dogma.OffsetEither
import Dogma.OffsetHearingTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.LocalKey.Either.Tests
open Hearing.Examples
def f (stat : Bool) (n := 11) (pos := 0) (k := 20) :=
  let a := money k 16 true 3
  let u := {a with b:={a.b with deal:=23},term:=.on ⟨3,1⟩,permittedEarly:=stat}
  let b := money 20 11 false 2
  file u b ⟨1,0⟩ ⟨3,pos⟩ 28 n
def check (stat : Bool) (other : Option Deal) (n := 11) (pos := 0) (k := 20) :=
  LocalKey.run {} (f stat n pos k) other ⟨3,2⟩

theorem early :
    check true (some 23)=.ok (some ⟨0,5,0,11⟩) ∧
    check true (some 23) 6=.ok (some ⟨5,10,0,6⟩) ∧
    check true (some 17)=.error .wrong ∧ check true none=.error .missing ∧
    check true none 11 0 21=.error .missing ∧
    check true (some 23) 11 0 21=.ok (some ⟨0,5,0,11⟩) ∧
    check false (some 23)=.ok (some ⟨11,16,0,0⟩) ∧
    check false (some 23) 11 1=.ok (some ⟨0,5,0,11⟩) ∧
    LocalKey.run {} {f false with canPrepay:=true} (some 23) ⟨3,2⟩=.ok (some ⟨11,16,0,0⟩) ∧
    LocalKey.run {} {f true with availableRight:=.unknown} (some 23) ⟨3,2⟩=.ok none ∧
    LocalKey.run {} (f true) (some 23) ⟨2,9⟩=.ok (some ⟨11,16,0,0⟩) := by
  repeat' first | apply And.intro | rfl

def first := {money 7 50 true 3 with b:={(money 7 50 true 3).b with deal:=11}}
def second := {money 7 30 false 3 with b:={(money 7 30 false 3).b with deal:=12}}
def choose (a b : Claim) (q := 50) (day := 3) :=
  Either.settle a b ⟨1,1⟩ ⟨day,0⟩ ⟨4,1⟩ 31 q

theorem mirrored :
    choose first second=.ok (some ⟨0,20,0,30⟩) ∧
    choose second first=.ok (some ⟨20,0,0,30⟩) ∧
    choose first second 13=.ok (some ⟨17,37,0,13⟩) ∧
    choose second first 13=.ok (some ⟨37,17,0,13⟩) ∧
    choose first second 13 2=.ok (some ⟨30,50,0,0⟩) ∧
    choose first {second with b:={second.b with deal:=11}}=.error .duplicate ∧
    choose first {second with b:={second.b with object:=.money 3}}=.ok (some ⟨30,50,0,0⟩) := by
  repeat' first | apply And.intro | rfl

def commissioned (valid : Bool) : Hearing.File :=
  let a := request 60 60 (some ⟨10,1⟩) valid
  let x := {a.active with b:={a.active.b with key:=7}}
  let n := {a.notice with what:={a.notice.what with active:=7}}
  {d:={a with active:=x,notice:=n},bornActive:=⟨1,0⟩,bornPassive:=⟨1,0⟩}
theorem delegated :
    LocalKey.run {} (commissioned true) (some 19) ⟨11,0⟩=.ok (some ⟨40,0,0,60⟩) ∧
    LocalKey.run {} (commissioned false) (some 19) ⟨11,0⟩=.ok (some ⟨100,60,0,0⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.LocalKey.Either.Tests
