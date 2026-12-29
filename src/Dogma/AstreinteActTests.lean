import Dogma.AstreinteBook
import Dogma.AstreinteChoiceTests
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act
open Trials



theorem comparableDay (p c r t j) (h : Proper p c r t)
    (a : r.x.case.scale=.perDay) (f : finalAt r t=true)
    (k : authorized p c j=true) (yes : j.granted=true)
    (b : j.periodRate=r.award) (u : j.start=r.x.case.start)
    (z : j.suit.completed=r.delivered.map (fun y => y.e.time)) (w : j.suit.closed=none) :
    due r t=charge p c j t.day ∧
    Permitted p c r.x r.award := by
  refine ⟨?_,h.1⟩
  have d : (endTime r t).day=horizon j.suit t.day := by
    cases e : r.delivered with
    | none => simp [endTime,horizon,w,z,e,Option.filter]
    | some y =>
      cases g : y.e.time.through t
      · have no : ¬ y.e.time.through t=true := by simp [g]
        rw [Moment.through_iff] at no
        simp [endTime,horizon,w,z,e,Option.filter,g]
        omega
      · simp [endTime,horizon,w,z,e,Option.filter,g]
        rw [Moment.through_iff] at g
        omega
  simp [due,periods,a,f,d,charge,k,yes,b,u]

namespace Tests
open Choice.Tests (ruling file single)
def r : Record := ⟨file,11,some ⟨8,4⟩,none,some ⟨9,0⟩⟩
def gave (day pos : Nat) (m := ModeOfReceipt.voluntary) : Receipt :=
  ⟨⟨41,4,⟨day,pos⟩,⟨7,2,3,.thing 1,1⟩⟩,m⟩
def takeAt (d i : Nat) (m := ModeOfReceipt.voluntary) := {r with delivered:=some (gave d i m)}
def hear (x := r) (t := Moment.mk 11 0) := observe reading .principles x t
def bank (id day pos n : Nat) (who := 3) : Item Delivery :=
  ⟨id,4,⟨day,pos⟩,⟨22,2,who,.money 1,n⟩⟩
def book (es : Cash) (x := r) := statement reading .principles x ⟨11,2⟩ es

theorem force :
    hear r ⟨8,3⟩=some (false,false,none,0) ∧
    hear r ⟨8,4⟩=some (true,true,none,0) ∧
    hear {r with award:=0}=some (true,true,none,0) ∧
    hear {r with effective:=none}=some (false,false,none,0) ∧
    hear {r with effective:=some ⟨9,1⟩}=none ∧
    hear r=some (true,true,none,22) ∧
    hear (takeAt 9 0)=some (true,false,some .voluntary,0) ∧
    hear (takeAt 9 0 .enforced)=none ∧
    hear (takeAt 10 4 .enforced)=some (true,false,some .enforced,11) ∧
    hear (takeAt 10 4)=some (true,false,some .voluntary,11) ∧
    hear (takeAt 10 4) ⟨10,3⟩=some (true,true,none,11) ∧
    hear {r with delivered:=some {gave 10 4 with e:={ (gave 10 4).e with deal:=5}}}=none := by
  repeat' first | apply And.intro | rfl

theorem one :
    hear {r with x:=single}=some (true,true,none,11) ∧
    hear {r with x:=single} ⟨9,0⟩=some (true,true,none,0) ∧
    hear {r with x:=single} ⟨9,1⟩=some (true,true,none,11) ∧
    hear r ⟨9,1⟩=some (true,true,none,0) ∧
    hear {r with award:=10}=some (true,true,none,20) ∧
    observe reading .exceeds {r with award:=10} ⟨11,0⟩=none ∧
    hear {r with x:={file with case:={ruling with motion:=none}}}=none := by
  repeat' first | apply And.intro | rfl

theorem cash :
    book [bank 50 10 2 7,bank 51 11 1 9]=some ⟨16,6,0⟩ ∧
    book [bank 50 10 2 7,bank 51 10 3 9]=none ∧
    book [bank 50 10 2 7,bank 51 10 3 4]=some ⟨11,11,0⟩ ∧
    book [bank 50 9 2 1]=none ∧
    book [bank 50 10 2 7] (takeAt 10 4 .enforced)=some ⟨7,4,0⟩ ∧
    book [bank 50 10 2 7 9]=some ⟨0,22,0⟩ ∧
    book [bank 41 10 2 7] (takeAt 10 4 .enforced)=none ∧
    book [bank 50 10 4 7] (takeAt 10 4 .enforced)=none ∧
    book [bank 50 10 2 7,bank 50 11 1 9]=none := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Nature.Choice.Act
