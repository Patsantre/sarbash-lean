import Surety
import SuretyR2
import SuretyG11
import SuretyD05



set_option autoImplicit false
namespace Life.Surety.Bridge

def choose (r : OldReading) (pair : Bool × Bool) :=
  match r with
  | .byPerson => pair.1
  | .whole => pair.2


theorem old1865 (r : OldReading) (refused sent ended approved : Bool) :
    (oldRule r (some (!refused)) (stop (some sent) (some ended) (some approved))).value =
      some (choose r (SarbashR2.pair1865 refused sent ended approved)) := by
  cases r <;> cases refused <;> cases sent <;> cases ended <;> cases approved <;> rfl


theorem event1865 {h : History} {p : Premises} {r : Report} {e a : Bool}
    (ok : evaluate h p = .ok r) (domain : r.comparable1865 = true)
    (ended : r.windowOver = some e) (approved : r.approval.valid = some a) :
    r.original.cover.value =
      some (choose p.reading.old (SarbashR2.pair1865 (declined r.facts) true e a)) := by
  obtain ⟨v,_,rfl⟩ := evaluated ok
  change comparable1865 h p v = true at domain
  change consentElapsed h.asOf p v = some e at ended
  change (approval h p v).valid = some a at approved
  change (originalCover h p v).value =
    some (choose p.reading.old (SarbashR2.pair1865 (declined v) true e a))
  unfold comparable1865 at domain
  split at domain
  · rename_i ag k left ht
    simp only [Bool.and_eq_true] at domain
    obtain ⟨⟨⟨⟨⟨⟨_,_⟩,present⟩,consistent⟩,sent⟩,_⟩,_⟩ := domain
    have l : left = !declined v := by
      cases left <;> simp_all
    have pol : (policy h).isNone = false := by
      cases hh : policy h <;> simp_all
    unfold originalCover cutoff
    rw [pol,ht,ended,approved,sent]
    simp only [Bool.false_eq_true, ↓reduceIte, recorded]
    rw [l]
    exact old1865 _ _ _ _ _
  · contradiction


theorem comparisonRefusal (n e a : Bool) :
    let t : SarbashR2.Transfer := ⟨false,true,true,n,e,a⟩
    ((SarbashR2.oldCover t).map SarbashR2.verdict = some .fork ↔
        (oldRule .byPerson (some false) (stop (some n) (some e) (some a))).value ≠
        (oldRule .whole (some false) (stop (some n) (some e) (some a))).value) := by
  dsimp
  have h := (R2Extension.separateCover n e a).2
  apply h.trans
  cases n <;> cases e <;> cases a <;> decide

def allOrNone (full : Bool) : Extent := if full then .full else .zero

def stages (g : Option Bool) (x : Obstacle) :=
  ((gate .together g x).value,(gate .isolated g x).value)

theorem filters1628 (d r s o b z : Bool) :
    stages (if d then either (some r) (some s) else some false)
      (obstacle (allOrNone o) (allOrNone b) (some z)) =
    (some (SarbashR2.pair1628 d r s o b z).1,some (SarbashR2.pair1628 d r s o b z).2) := by
  cases d <;> cases r <;> cases s <;> cases o <;> cases b <;> cases z <;> rfl


theorem event1628 {h : History} {p : Premises} {v : Frame} {who : Person} {c : Cover}
    {breach : Option Bool} {r s o b z : Bool}
    (same : v.demand.any (fun d => d.person == who) = true)
    (delivery : v.delivered.isSome = true) (denied : refused h.asOf p v = some r)
    (timed : silence h.asOf p v p.reading.reply = some s)
    (bars : (remedies h p v who).bar = obstacle (allOrNone o) (allOrNone b) (some z)) :
    let x := position h p v who c breach
    (x.together.value,x.isolated.value) =
    (some (SarbashR2.pair1628 true r s o b z).1,some (SarbashR2.pair1628 true r s o b z).2) := by
  change stages (response h.asOf p v who).ground (remedies h p v who).bar = _
  have g : (response h.asOf p v who).ground = either (some r) (some s) := by
    simp [response,same,delivery,denied,timed,recorded]
  rw [g,bars]
  exact filters1628 true r s o b z

open SarbashD
theorem rules3190 (r s o b : Bool) :
    let z : M3190.Facts := ⟨true,r,s,o,b⟩
    stages (either (some r) (some s)) (obstacle (allOrNone o) (allOrNone b) (some false)) =
      (some (decide ((run (M3190.law z false)).1 = 1)),
       some (decide ((run (M3190.law z true)).1 = 1))) := by
  cases r <;> cases s <;> cases o <;> cases b <;> rfl



theorem window3205 (last sent receipt : Nat) (alternative : Bool) :
    let z : M3205.Facts := ⟨last,sent,receipt,false,false⟩
    let d := if alternative then sent else receipt
    missed last true .full last (some d) =
      some (decide ((run (M3205.law z alternative)).1 = 1)) := by
  dsimp
  by_cases h : (if alternative then sent else receipt) ≤ last
  · simp [missed,Option.any,elapsed,h,run,M3205.law,Nat.not_lt.mpr h]
  · simp [missed,Option.any,elapsed,h,observedDay,run,M3205.law,Nat.lt_of_not_le h]


theorem direct1618 (s : Contract) (debt paid : Nat) (breach : Bool) :
    let n := some (capacity s.limit 0 (debt - paid))
    maximum (access (some s) .retained n (some breach) .preliminaryFailed) n none =
      some (B.M1618.score ⟨debt,paid,s.limit,breach,s.subsidiary⟩ false) := by
  dsimp
  cases hs : s.subsidiary <;> cases breach <;>
    by_cases hz : min s.limit (debt - paid) = 0 <;>
    simp [capacity,access,maximum,Cover.value,hs,hz,B.M1618.score,B.M1618.basis,B.amount]


theorem principal1632 (price interest costs fine damage : Nat) :
    capacity price 0 price =
      B.M1632.score ⟨price,interest,costs,fine,damage,true⟩ false := by
  rw [B.M1632.consequence ⟨price,interest,costs,fine,damage,true⟩ rfl]
  simp [capacity]

theorem composition1632 :
    B.M1632.score B.M1632.t0 false = 145 ∧ B.M1632.score B.M1632.t1 false = 100 :=
  ⟨rfl,rfl⟩
end Life.Surety.Bridge
