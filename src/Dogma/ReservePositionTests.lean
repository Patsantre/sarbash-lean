import Dogma.ReservePosition
import Dogma.ReserveInterest
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Reserve.Position
open Obligations.SecurityPayment (DebtAccount)

theorem stillOpen (x t u) (pos : 0<laterPart x.due)
    (alive : ∀ a, u=some a → a.through t=false)
    (timely : occurs x.pact x.funding x.trigger t=true) (z : Nat) :
    close x t u z=false := by
  rw [Bool.eq_false_iff,Ne,close_iff]
  rintro (⟨a,h,g⟩|⟨_,g⟩|⟨_,_,g⟩)
  · simp [alive a h] at g
  · simp [timely] at g
  · omega

theorem held (r v x t) (pos : 0<laterPart x.due)
    (timely : occurs x.pact x.funding x.trigger t=true)
    (deposit : given x.pact x.funding t=true) (same : related x=true) (c) :
    let z:=draw r v x t
    settle r v x t none c=some ⟨z,0,x.funding.sent-z,0,false⟩ ↔
      matchClaim x.pact x.due=true ∨ c=.none := by
  have h := stillOpen x t none pos (by simp) timely
  cases k : matchClaim x.pact x.due <;> simp [settle,beforeEnd,deposit,applicable,same,h,allocate,k]

theorem transfers (r v x t u a) (paid : dated r v x t u .none=some a)
    (late : 0<laterPart x.due) :
    a.closed=true ↔
      (∃ s, u=some s ∧ s.through t=true) ∨
      x.pact.untilDay.earlier t=true ∧ occurs x.pact x.funding x.trigger t=false := by
  have out := ((dated_iff ..).mp paid).2
  obtain ⟨y,j,_,rfl⟩ := (consistent ..).mp out
  have f := ((aligns ..).mp j).2.2.1
  rw [f]
  change close x t u (draw r v x (beforeEnd t u))=true ↔ _
  rw [close_iff]
  simp [Nat.ne_of_gt late]

namespace Trial
open Tests
def installment (future : Nat) :=
  {base with due:={base.due with basis:=.scheduledPayment future}}
def ask (n : Nat) := pending .automatic .independent (installment n)
  {table with direction:=.replenish} ⟨1,8,⟨3,1⟩⟩ ⟨3,1⟩ none
def read (n : Nat) (t : Moment := ⟨3,1⟩) (u : Option Moment := none)
    (c : Redirect := .none) :=
  dated .automatic .independent (installment n) t u c
def later : Redirect := .agreed 9 ⟨9,2,3,.money 1,1,.payment⟩ ⟨3,2⟩

theorem distinction :
    read 1=some ⟨8,0,2,0,false⟩ ∧ ask 1=some ⟨2,3,4⟩ ∧
    read 0=some ⟨8,0,0,2,true⟩ ∧ ask 0=none ∧
    read 1 ⟨4,1⟩=some ⟨8,0,2,0,false⟩ ∧
    read 1 ⟨4,1⟩ closeTime=some ⟨8,0,0,2,true⟩ ∧
    read 1 ⟨4,1⟩ closeTime later=some ⟨8,1,0,1,true⟩ ∧
    read 0 ⟨4,1⟩ closeTime later=none ∧
    observe .automatic .independent (installment 1) ⟨3,1⟩ none=
      some ⟨true,⟨8,0,2,0,false⟩,0,1⟩ := by
  repeat' first | apply And.intro | rfl

theorem outside :
    let f := rental 1 7 5
    settle .automatic .independent f ⟨4,0⟩ closeTime .none=none ∧
    Tests.answer f 3=some [10,0,8,0] ∧ Tests.answer f 4=some [0,0,8,10] ∧
    Tests.answer base 3=some [0,8,0,2] ∧ draw .automatic .independent f ⟨4,0⟩=0 := by
  repeat' first | apply And.intro | rfl
end Trial

end Dogma.Reserve.Position
