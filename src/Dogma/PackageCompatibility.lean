import Dogma.PackageMeasures
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio

def display (d : Nat) : Position → Range
  | .fixed n => .fixed ⟨n*d,d⟩
  | .deferred n => .deferred n
  | .unstated => .unstated
  | .outside => .outside

theorem productMin (x y d : Nat) : min (x*d) (y*d)=min x y*d := by
  rcases Nat.le_total x y with g|g
  · rw [Nat.min_eq_left g,Nat.min_eq_left (Nat.mul_le_mul_right _ g)]
  · rw [Nat.min_eq_right g,Nat.min_eq_right (Nat.mul_le_mul_right _ g)]

theorem enlarged (d l x) :
    ceiling (multiply d l) (x*d)=ceiling l x*d := by
  cases a : l.agreed <;> cases b : l.mandatory <;> simp [multiply,ceiling,a,b,productMin]

theorem oldRule (o : Order) (xs t z) (a : totals o xs t=some z) (v r) :
    usual (stated o) z v r = (rule v r o z).map (·*scale (stated o)) := by
  cases v <;> cases r <;> simp only [usual,rule,Option.map,oldMissing o xs t z a] <;> rfl

theorem oldCeiling (o : Order) (xs t z) (a : totals o xs t=some z) (v r) :
    ceilingAt (stated o) z v r = display (scale (stated o))
      (let l:=cap o.rules r
       match l.agreed.orElse (fun _ => rule v r o z) with
       | none => if l.mandatory==some 0 || openPrice o z==0 then .fixed 0 else .unstated
       | some n => .fixed (min (openPrice o z) (ceiling l n))) := by
  have u : (stated o).rules=o.rules := rfl
  have p : price (stated o)-z.paid=openPrice o z := rfl
  have b : balance (stated o) z=openPrice o z*scale (stated o) := rfl
  unfold ceilingAt
  simp only [u,p,b,oldRule o xs t z a v r]
  cases ag : (cap o.rules r).agreed <;> cases w : rule v r o z <;>
    simp only [ag,w,Option.orElse,Option.map,enlarged,display,productMin] <;>
    split <;> simp [display]

theorem oldView (o : Order) (xs t) (v r) :
    (read (stated o) xs t).map (fun z => available (stated o) z t v r)=
      (view v r o xs t).map (display (scale (stated o))) := by
  rw [oldRead]
  unfold view
  cases k : totals o xs t with
  | none => rfl
  | some z =>
    have seq : (stated o).sequence=o.sequence := rfl
    have l : size (stated o)=o.lot.units := rfl
    have p : price (stated o)-z.paid=openPrice o z := rfl
    simp only [Option.map,available,back,seq,l,p,protect,oldCeiling o xs t z k v r]
    split
    · rfl
    split
    · rfl
    split
    · simp [display]
    · rfl

end Dogma.Exchange.Batch.Package
