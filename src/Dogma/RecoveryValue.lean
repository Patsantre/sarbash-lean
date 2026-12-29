import Dogma.SupplyCourt
import Dogma.LateNeed




set_option autoImplicit false
namespace Dogma.Redress.Release.Worth

structure Figures where
  advance : Nat
  promised : Nat
  priceBack : Nat
  spent : Nat
  benefit : Nat
  extra : Nat
  taking : Nat
  deriving Repr, DecidableEq

def shortage (s : Figures) :=
  s.promised+s.spent-(s.priceBack+s.benefit)

def position (s : Figures) (paid : Nat) (again : Bool) : Int :=
  (s.priceBack:Int)+s.benefit+paid+(if again then s.extra else 0)-
    ((s.advance:Int)+s.spent+(if again then s.taking else 0))

def expected (s : Figures) : Int := (s.promised:Int)-s.advance

theorem amount (s x) : shortage s=x ↔
    (s.promised+s.spent≤s.priceBack+s.benefit ∧ x=0) ∨
    (0<x ∧ s.priceBack+s.benefit+x=s.promised+s.spent) := by
  unfold shortage;omega

theorem restored (s p) : expected s ≤ position s p false ↔ shortage s≤p := by
  simp [position,expected,shortage]; omega

theorem justEnough (s p) :
    position s p false=expected s ↔
      s.priceBack+s.benefit≤s.promised+s.spent ∧ p=shortage s := by
  simp [position,expected,shortage];omega

theorem strict (s p) : expected s < position s p true ↔
    s.promised+s.spent+s.taking < s.priceBack+s.benefit+p+s.extra := by
  simp [position,expected];omega

theorem additional (s p) (complete : position s p false=expected s) :
    (expected s < position s p true ↔ s.taking<s.extra) ∧
    (position s p true-expected s=(s.extra:Int)-s.taking) := by
  simp [position,expected] at complete ⊢
  omega

theorem recovery (s p) (ok : shortage s≤p) (net : s.taking<s.extra) :
    expected s < position s p true := by
  rw [strict];unfold shortage at ok;omega

theorem countOnce (s) (ok : s.priceBack + s.benefit ≤ s.promised+s.spent) :
    shortage s + s.priceBack = shortage {s with priceBack:=0} := by
  simp [shortage];omega

theorem noSale (s : Figures) (x : s.spent=0) (y : s.benefit=0) :
    shortage s=s.promised-s.priceBack := by simp [shortage,x,y]

theorem bought (s : Figures) (x : s.promised=s.benefit) :
    shortage s=s.spent-s.priceBack := by unfold shortage;omega



def canAssemble (need stock : Nat) (usable : Bool) (delivered : Nat) :=
  decide (need≤stock+if usable then delivered else 0)

theorem reliance (need stock usable delivered) :
    canAssemble need stock usable delivered=false ↔
    stock<need ∧ (usable=true → stock+delivered<need) := by
  cases usable <;> simp [canAssemble] <;> omega

end Dogma.Redress.Release.Worth
