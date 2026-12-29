import Dogma.DeskApart


set_option autoImplicit false
namespace Dogma.Guarantee.Desk.Apart
open Pause (Reason)
def supported (x : Case) (a : Refusal) :=
  event x a && decide (a.basis ∈ defects x) && ready x &&
    (extra x).all (fun p => (received x p).earlier a.time)

def required (x : Case) (r : Reason) :=
  if ready x && decide (r ∈ defects x) then (bound x).map (tell x r) else none


def notice (x : Case) (a : Refusal) :=
  if event x a && ready x then (bound x).map (tell x a.basis) else none
theorem obligatory (x r n) : required x r=some n ↔
    ready x=true ∧ r ∈ defects x ∧ ∃ b, bound x=some b ∧ tell x r b=n := by
  by_cases h : ready x=true ∧ r ∈ defects x <;>
    simp [required,Option.map_eq_some,and_assoc] at *
  all_goals split <;> simp_all
theorem owed (x a n) : notice x a=some n ↔ event x a=true ∧ ready x=true ∧
    ∃ b, bound x=some b ∧ tell x a.basis b=n := by
  cases h : event x a <;> cases e : ready x <;> simp [notice,h,e,Option.map_eq_some]
theorem enact (x a) (h : supported x a=true) : notice x a=required x a.basis := by
  simp [supported,and_assoc] at h
  simp [notice,required,h.1,h.2.1,h.2.2.1]
def good (x : Case) (a : Refusal) (m : Message) :=
  (notice x a).any (fun n => Pause.notified (who x) (receipt x) n.time m.letter &&
    a.time.through m.letter.time && m.letter.time.through x.cut && m.basis==n.basis)
def performed (x : Case) (a : Refusal) (mail : List Message) :=
  mail.any (good x a)
theorem letter_iff (x a m) : good x a m=true ↔ ∃ n, notice x a=some n ∧
    m.letter.doc=(who x).doc ∧ m.letter.request=(who x).request ∧
    m.letter.sender=(who x).issuer ∧ m.letter.toParty=(who x).named ∧
    m.letter.stated=true ∧ m.letter.hold=false ∧
    (receipt x).earlier m.letter.time=true ∧ m.letter.time.through n.time=true ∧
    a.time.through m.letter.time=true ∧ m.letter.time.through x.cut=true ∧ m.basis=n.basis := by
  cases h : notice x a <;> simp [good,h,Option.any,Pause.notified,Pause.refusalNote,Pause.sent,and_assoc]
theorem evidence (x a ms) : performed x a ms=true ↔ ∃ m ∈ ms, good x a m=true := by
  simp [performed]
theorem absent (x a n) (h : notice x a=some n) :
    ∃ b, bound x=some b ∧ tell x a.basis b=n ∧ performed x a []=false := by
  obtain ⟨_,_,b,e,t⟩ := (owed ..).mp h
  exact ⟨b,e,t,rfl⟩

theorem retain (x : Case) (h : resolved x=true) (a ms) :
    notice x a=Desk.notice x a ∧ performed x a ms=Desk.performed x a ms := by
  have n : notice x a=Desk.notice x a := by simp [notice,Desk.notice,ready,h]
  have f : good x a=Desk.good x a := by
    funext m
    simp only [good,Desk.good,n]
  exact ⟨n,by rw [performed,Desk.performed,f]⟩
end Dogma.Guarantee.Desk.Apart
