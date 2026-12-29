import Dogma.Demand
import IntegratedCases
import MixBPrefix
import Safety



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace Dogma.Plural.Passive.Public
open Life Life.Ledger Revision Integrated Mixed

theorem ceiling {s : Request} {p : Policy} {z : Report} (h : Integrated.evaluate s p = .ok z)
    (m : z.answer.principal.transfer.mode? = some Life.Transfer.Mode.solidary)
    (n : z.answer.principal.transfer.incoming = some true)
    (o : z.answer.principal.transfer.original = some true) :
    z.answer.principal.original.asPrimary = some z.answer.principal.book.remaining ∧
    z.answer.principal.incoming.asPrimary = some z.answer.principal.book.remaining ∧
    z.answer.principal.book.remaining + z.answer.principal.book.credited =
      s.input.story.raw.terms.principal := by
  have run := (Integrated.graph.mp h).1.primary
  refine ⟨?_,?_,(B.mixed (Revision.accepted run).1).1.sound.balance.allocation⟩
  · simp [Life.Model.Answer.original,Life.Model.liability,o,Life.Model.ordinaryD,m]
    exact Eq.symm
  · simp [Life.Model.Answer.incoming,Life.Model.liability,n]
    exact Eq.symm

def src (n m : Nat) : Request :=
  Integrated.Tests.recorded ⟨VChecks.inp ([VChecks.op,VChecks.e 3 2 (.agreed .creditorAndIncoming false false)] ++
    (if n == 0 then [] else [VChecks.e 4 3 (.paid 2 1 2 n)]) ++
    (if m == 0 then [] else [VChecks.e 5 4 (.paid 3 1 3 m)]))
    4 VChecks.p (Compare.D.terms 100),DerivedReturn.Tests.incoming.evidence,{}⟩
def showResult (s : Request) :=
  match Integrated.evaluate s with
  | .ok a => let v := a.answer.principal; some (v.original.asPrimary, v.incoming.asPrimary,
      decide (v.transfer.mode? = some Life.Transfer.Mode.solidary), v.book.remaining, v.book.credited)
  | _ => none


def pair : Debt := ⟨money ⟨⟨2,[3]⟩,⟨1,[]⟩,.another⟩,{enterprise:=true}⟩
def move (id d p n : Nat) : Step := ⟨id,17,⟨d,id⟩,⟨7,.paid p 1 (.money 1) n⟩⟩
def wires (n m : Nat) :=
  (if n == 0 then [] else [move 4 3 2 n]) ++ (if m == 0 then [] else [move 5 4 3 m])
def read (n m : Nat) :=
  (report pair ⟨4,6⟩ (wires n m)).map fun z =>
    (some z.due,some z.due,JointDuty.determined pair.file .payers pair.why,z.due,sum z.credits)

theorem limits :
    showResult (src 0 0) = read 0 0 ∧ showResult (src 40 0) = read 40 0 ∧
    showResult (src 40 30) = read 40 30 ∧ read 40 30 = some (some 30,some 30,true,30,70) ∧
    showResult (src 40 60) = read 40 60 ∧ showResult (src 40 70) = read 40 70 ∧
    showResult (src 0 100) = read 0 100 ∧ showResult (src 100 0) = read 100 0 ∧
    report pair ⟨4,6⟩ (wires 40 70) = some ⟨0,[(3,60),(2,40)],10⟩ ∧
    report pair ⟨4,6⟩ (wires 40 30) = some ⟨30,[(3,30),(2,40)],0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Passive.Public
