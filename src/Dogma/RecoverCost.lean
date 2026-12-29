import Dogma.Performance






set_option autoImplicit false
namespace Dogma.Secondary.RecoverCost

structure Position where
  due : Nat
  held : Nat
  paid : Nat
  applied : Nat
  counter : Nat
  refund : Nat
  deriving Repr, DecidableEq

namespace Position

def Traced (b : Position) :=
  b.held + b.applied = b.due ∧ b.applied + b.refund ≤ b.paid ∧ b.counter ≤ b.applied

def uncovered (b : Position) := b.paid - b.refund - b.counter
def saved (b : Position) := b.due - b.held - b.counter
def excess (b : Position) := b.paid - b.applied - b.refund


def Payer (b : Position) (r : Nat) := b.refund + b.counter + r = b.paid
def Principal (b : Position) (r : Nat) := b.held + b.counter + r = b.due
def Creditor (b : Position) := b.paid + b.held = b.due + b.refund
def Restored (b : Position) (r : Nat) := b.Payer r ∧ b.Principal r ∧ b.Creditor


theorem cross (b : Position) (r : Nat) :
    (b.Restored r ↔ b.Payer r ∧ b.Creditor) ∧
    (b.Restored r ↔ b.Principal r ∧ b.Creditor) ∧
    (b.Restored r ↔ b.Payer r ∧ b.Principal r) := by
  unfold Restored Payer Principal Creditor
  omega

theorem gap {b : Position} (h : b.Traced) :
    b.uncovered = b.saved + b.excess ∧
    b.uncovered + b.counter + b.refund = b.paid ∧
    b.saved + b.counter = b.applied ∧
    (0 < b.saved ↔ b.counter < b.applied) ∧
    (b.uncovered = b.saved ↔ b.Creditor) := by
  unfold Traced at h
  unfold uncovered saved excess Creditor
  omega



def Within (b : Position) (r : Nat) :=
  b.paid ≤ b.refund + b.counter + r ∧ b.held + b.counter + r ≤ b.due

theorem interval {b : Position} (h : b.Traced) (r : Nat) :
    b.Within r ↔ b.uncovered ≤ r ∧ r ≤ b.saved := by
  unfold Traced at h
  unfold Within uncovered saved
  omega

theorem restoration {b : Position} (h : b.Traced) (r : Nat) :
    (b.Within r ↔ b.Restored r) ∧
    (b.Restored r ↔ b.excess = 0 ∧ r = b.saved) ∧
    (b.Restored r ↔ b.Creditor ∧ r = b.uncovered) := by
  unfold Traced at h
  unfold Within Restored Payer Principal Creditor uncovered saved excess
  omega

theorem attainable {b : Position} (h : b.Traced) (ceiling : Nat) :
    (∃ r, r ≤ ceiling ∧ b.Restored r) ↔ b.Creditor ∧ b.uncovered ≤ ceiling := by
  simp only [(restoration h _).2.2]
  constructor
  · rintro ⟨_,le,c,rfl⟩
    exact ⟨c,le⟩
  · exact fun ⟨c,le⟩ => ⟨_,le,c,rfl⟩




theorem argument {b : Position} (h : b.Traced) (c : b.Creditor) :
    (b.counter < b.applied ↔
      b.held + b.counter < b.due ∧ b.refund + b.counter < b.paid) ∧
    (b.counter < b.applied ↔ 0 < b.uncovered) ∧
    (∀ r, b.Within r ↔ r = b.applied - b.counter) ∧
    (∀ r, r ≤ b.uncovered →
      b.due - (b.held + b.counter + r) = b.uncovered - r ∧
      b.paid - (b.refund + b.counter + r) = b.uncovered - r) := by
  unfold Traced at h
  unfold Creditor at c
  unfold Within uncovered
  refine ⟨by omega,by omega,fun _ => by omega,fun _ _ => by omega⟩


theorem afterPayment {b : Position} (h : b.Traced) {r : Nat} (le : r ≤ b.saved) :
    b.held + b.counter + r + (b.saved - r) = b.due ∧
    b.refund + b.counter + r + (b.saved - r) + b.excess = b.paid ∧
    (b.Principal r ↔ r = b.saved) ∧
    (b.Payer r ↔ r = b.saved ∧ b.excess = 0) := by
  unfold Traced at h
  unfold saved at le
  unfold Principal Payer saved excess
  omega


def join (a b : Position) : Position :=
  ⟨a.due,b.held,a.paid + b.paid,a.applied + b.applied,
    a.counter + b.counter,a.refund + b.refund⟩

theorem linked {a b : Position} (x : a.Traced) (y : b.Traced) (seq : a.held = b.due) :
    (a.join b).Traced ∧ (a.join b).saved = a.saved + b.saved ∧
    (a.join b).uncovered = a.uncovered + b.uncovered ∧
    (a.join b).excess = a.excess + b.excess := by
  unfold Traced at x y
  simp only [Traced,join,saved,uncovered,excess]
  omega

theorem both {a b : Position} (x : a.Traced) (y : b.Traced) (seq : a.held = b.due)
    {r s : Nat} (u : r ≤ a.saved) (v : s ≤ b.saved) :
    (a.join b).Restored (r+s) ↔ a.Restored r ∧ b.Restored s := by
  obtain ⟨h,k,_,m⟩ := linked x y seq
  rw [(restoration h _).2.1,(restoration x _).2.1,(restoration y _).2.1,k,m]
  omega

end Position
end Dogma.Secondary.RecoverCost
