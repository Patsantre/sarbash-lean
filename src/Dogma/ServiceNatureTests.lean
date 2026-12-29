import Dogma.ServiceNature

set_option autoImplicit false
namespace Dogma.Instalments.Schedule.Ordinary


def policyFor (f : File) (i n : Nat) (x : Facts) : Policy :=
  let p := policy f i n
  if x.stagedOnly = .yes then p else {p with provisions := []}

theorem from_policy (x : Facts) (f i n tail e)
    (stepOk : step f .overall i n tail e = true)
    (known : x.stagedOnly = .yes ∨ x.stagedOnly = .no) :
    mustTake (policyFor f i n x) (targets f .overall i n tail) e = true ↔
      amount tail = 0 ∨ x.stagedOnly = .yes := by
  obtain ⟨q,_,eql⟩ := (matchesSlot ..).mp stepOk
  rcases known with h | h
  · rw [policyFor,if_pos h]
    exact iff_of_true (required f _ _ _ _ _ stepOk) (.inr h)
  · rw [must_iff]
    simp [Due,policyFor,h,policy]
    constructor
    · rintro ⟨_,eq⟩
      simp [targets,eql] at eq
      omega
    · intro w
      exact ⟨q,by simp [targets,w,eql]⟩

namespace Cases
open Tests
def stages35 := {service with parts := [35,65]}
def usual : Facts := ⟨stages35,.yes,.yes,.yes⟩
def first (x : Facts) (receipt : Evidence) :=
  test stages35 12 x [] (event 1 35) receipt
def optional := {usual with stagedOnly := .no}

theorem limits :
    answer stages35 .overall [] (event 1 35) = some ⟨7,some .nature,100,65,65⟩ ∧
    first usual .yes = some ⟨.yes,true,some 65⟩ ∧
    first usual .no = some ⟨.yes,true,some 100⟩ ∧
    first usual .unknown = some ⟨.yes,true,none⟩ ∧
    first optional .yes = some ⟨.no,false,some 65⟩ ∧
    first optional .no = some ⟨.no,false,some 100⟩ ∧
    first {usual with stagedOnly := .unknown} .yes = some ⟨.unknown,false,some 65⟩ ∧
    first {usual with stagedOnly := .conflict} .no = some ⟨.conflict,false,some 100⟩ ∧
    first {usual with expected := .unknown} .yes = some ⟨.yes,false,some 65⟩ ∧
    first {usual with interestsSafe := .no} .no = some ⟨.yes,false,some 100⟩ := by
  repeat' first | apply And.intro | rfl

theorem complete :
    first {usual with about := service} .yes = none ∧
    test stages35 13 usual [] (event 1 35) .yes = none ∧
    test stages35 12 usual [] (event 1 36) .yes = none ∧
    test stages35 12 optional [event 1 35] (event 2 65) .yes = some ⟨.yes,false,some 0⟩ ∧
    test stages35 12 optional [event 1 35] (event 2 65) .no = some ⟨.yes,false,some 65⟩ ∧
    test stages35 12 optional [] (event 2 65) .yes = none := by
  repeat' first | apply And.intro | rfl
end Cases
end Dogma.Instalments.Schedule.Ordinary
