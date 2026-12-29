import Dogma.OffsetBanCourse
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 22000
namespace Dogma.Offset.Register.Audit.Ban.Checks
open Dogma.Offset.Register.Tests

def make (c : Evidence := .yes) (minimum := 0) (l : Evidence := .no) : Common :=
  {statute:=l,agreement:=c,scope:={above:=minimum}}
def rule := make .yes
def money (u : Common) (es : List Event := [x,q]) (v : Veto.Social := .either) :=
  (versions .filed source {} v u es ⟨4,1⟩).map fun a =>
    (a.1,a.2.map fun z => (z.1.ledger.offset 10,z.1.ledger.offset 20,z.1.lines.map Line.action,z.1.failure))

def barredByTerms := [Change.stop 31,Change.stop 32]
def ordinary := [Change.net 31 10 20 3,Change.net 32 10 20 2]
def counted (n : Nat) (xs : List Change) (law := false) (contract := true)
    (issue : Option (Key × Issue) := none) := ((law,contract),some (n,n,xs,issue))

theorem held :
    (explainAll .filed (registry source .either (rule) (false,false)) {} [q] ⟨4,1⟩).map
      (fun v => v.ledger.offset 10)=some 3 ∧
    money rule [q]=[counted 0 [.stop 32]] ∧
    money rule=[counted 0 barredByTerms] ∧
    money (make .yes 2)=[counted 0 barredByTerms] ∧
    money (make .yes 3)=[counted 5 ordinary] ∧
    money (make .unknown)=[counted 5 ordinary false false,counted 0 barredByTerms] ∧
    money (make .yes 3 .yes)=[counted 0 barredByTerms true] ∧
    money (make .conflict)=[] ∧
    money (make .no 0 .conflict)=[] ∧
    money rule [q,x]=[((false,true),none)] := by
  repeat' first | apply And.intro | rfl

def social (k : Key) := {make .no with kind:=fun j => if j=k then .health else .other}
def capped := receipt 41 135 2 1

theorem socialExamples :
    money (social 20) [x,q] .recipient=[counted 0 barredByTerms false false] ∧
    money (social 10) [x,q] .recipient=[counted 5 ordinary false false] ∧
    money (social 10) [x,q] .either=[counted 0 barredByTerms false false] ∧
    money (make .no) [capped,q]=[counted 5 [.net 35 10 20 5,.stop 32] false false] ∧
    money (make .unknown) [x,defect]=
      [counted 3 [.net 31 10 20 3] false false (some (42,.recorded (.altered 130))),
       counted 0 [.stop 31] false true (some (42,.recorded (.altered 130)))] := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Audit.Ban.Checks
