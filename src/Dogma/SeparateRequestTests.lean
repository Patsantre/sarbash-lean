import Dogma.SeparateRequestProof
import Dogma.RetryPaperReadinessTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
namespace Dogma.RetryPaper.Readiness.SeparateRequest.Tests
open Readiness.Tests (record p67 bid second assent sheet addr)
def doc : Receipt.DebtPaper := ⟨41,7,10,20,⟨2,1⟩⟩
def file (n : Option Key) (k := Receipt.Action.issue) :=
  {record [p67] with paper:=some doc,notices:=[⟨{second.denial with act:=k},n⟩]}
def test (f : File) (i := 67) (xs : Log := []) (v := Reading.event)
    (j := 4) :=
  (evaluate v ⟨f,[]⟩ xs ⟨8,j⟩ i).map fun z =>
    (z.money.openAmount,z.exposed,z.originalHeld,z.creditorLate,z.debtorLate)
def restored := {file none with replies:=[p67,sheet 10 33 ⟨8,5⟩]}
def unrelated := {file none with notices:=[⟨⟨addr 12 ⟨8,4⟩,.issue⟩,none⟩]}
def noRequest := {file none with offers:=[{bid with ask:=none}]}
def waitingFor := {file none with ready:=false}

def protectedPart := some (33,67,true,true,false)
def unprotectedPart := some (33,67,true,false,true)

theorem unnumbered :
    test (file none) 67 [] .serial = unprotectedPart ∧
    test (file none) 67 [assent 33] = protectedPart ∧
    test (file none) = test (file (some 41)) ∧
    test (file (some 41)) 67 [] .serial = protectedPart ∧
    test (file (some 42)) = none ∧ test (file none .handBack) = none ∧
    test (file none) 99 = protectedPart ∧
    test (file none) 100 = some (33,67,true,false,false) ∧
    test (file none) 66 = some (33,67,true,false,false) := by
  repeat' first | apply And.intro | rfl

theorem answer :
    test unrelated = unprotectedPart ∧ test noRequest = unprotectedPart ∧
    test waitingFor = unprotectedPart ∧
    test {file none with offers:=[bid,bid]} = none ∧
    test restored = protectedPart ∧
    test restored 67 [] .event 5 = unprotectedPart ∧
    test (file none) 67 [assent 33 ⟨8,4⟩] = none ∧
    test (file none) 67 [assent 33 ⟨8,5⟩] .event 5 = unprotectedPart ∧
    test (file none) 67 [assent 32 ⟨8,5⟩] .event 5 = protectedPart := by
  repeat' first | apply And.intro | rfl

theorem actual (i : Nat) :
    protects .event (file none) [] ⟨8,4⟩ i = true ↔ 67 ≤ i ∧ i < 100 := by
  have h : pairs (file none) = [(bid,second)] := rfl
  have a : qualifies .event (file none) (bid,second) ⟨8,4⟩ = true := rfl
  simp only [protects,h,List.any_cons,List.any_nil,Bool.or_false,a,Bool.true_and,
    waiting,List.all_nil,decide_eq_true_eq]
  rfl

end Dogma.RetryPaper.Readiness.SeparateRequest.Tests
