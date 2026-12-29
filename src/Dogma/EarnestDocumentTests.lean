import Dogma.EarnestDocument
import Dogma.EarnestHearingTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Earnest.Paper.Example
open Hearing (a b)

def first : Moment := ⟨1,1⟩
def second : Moment := ⟨1,2⟩
def third : Moment := ⟨1,3⟩
def w : Wording := ⟨14,7,1,2,10,.earnest⟩
def buy : Sign := ⟨w,1,true,first⟩
def sell : Sign := ⟨w,2,true,second⟩
def basket : Folder := ⟨sale,{transfer 10 with transferred:=third},w,[buy,sell],none,1,[a,b]⟩
def one := {basket with marks:=[buy]}
def quiet := {w with kind:=.unknown}
def noName := {basket with words:=quiet,marks:=[{buy with terms:=quiet},{sell with terms:=quiet}]}
def judge (x : Folder) := ruling x third third

theorem difference :
    needs {w with size:=1}=true ∧ needs {w with size:=1000000}=true ∧
    needs {w with kind:=.advance}=false ∧
    instrument basket first=false ∧ instrument basket second=true ∧
    ruling basket second second=some .notPaid ∧ judge basket=some .earnest ∧
    judge one=some .advance ∧
    judge {basket with marks:=[buy,buy]}=some .advance ∧
    judge {basket with marks:=[buy,{sell with empowered:=false}]}=some .advance ∧
    judge {basket with marks:=[buy,{sell with terms:={w with size:=9}}]}=some .advance ∧
    judge {basket with marks:=[buy,{sell with terms:={w with id:=15}}]}=some .advance ∧
    judge {basket with payment:=transfer 9}=some .advance ∧
    instrument noName third=true ∧ judge noName=some .advance := by
  repeat' first | apply And.intro | rfl

def support (byWhat : Proof) (d : Moment) : Exhibit := ⟨7,d,.earnest,byWhat⟩
def trial (x : Folder) (p : Proof) :=
  {x with other:=some (support p ⟨2,2⟩)}
theorem onus :
    ruling (trial one .other) third ⟨2,1⟩=some .advance ∧
    ruling (trial one .other) third ⟨2,2⟩=some .earnest ∧
    ruling (trial one .witnesses) third ⟨2,2⟩=some .advance ∧
    ruling (trial noName .witnesses) third ⟨2,2⟩=some .advance ∧
    ruling (trial noName .other) third ⟨2,2⟩=some .earnest ∧
    ruling (trial {one with invokes:=2} .other) third ⟨2,2⟩=some .earnest ∧
    ruling (trial {one with invokes:=3} .other) third ⟨2,2⟩=none ∧
    judge {basket with voices:=[a]}=some .advance ∧
    judge {basket with voices:=[a,{b with freely:=false}]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Paper.Example
