import Dogma.PriorExposure


set_option autoImplicit false
namespace Dogma.Venue.Bank.Prior
open Redress.ForcedUse.Bank (Letter)

def byTime (t : Moment) (m : Move) :=
  {m with notified:=m.notified.filter (fun u => u.through t)}
def knownBy (t : Moment) (x : Attempt) :=
  {x with message:=x.message.filter (fun u => u.time.through t)}

def observedCost (m : Move) (t : Moment) (e : Extra) (s : Switch) (x : Attempt) :=
  outlay (byTime t m) t e s (knownBy t x)

def observedRisk (m : Move) (t : Moment) (e : Extra) (s : Switch)
    (x : Attempt) (d : Item Freeze) (k : Balance) :=
  endangered (byTime t m) t e s (knownBy t x) d k

theorem future (m : Move) (t : Moment) (e : Extra) (s : Switch) (x : Attempt) (d : Item Freeze) (k : Balance) (l : Item Letter) (after : l.time.through t=false) :
    let f := {m with notified:=some l.time}
    let y := {x with message:=some l}
    let old := {m with notified:=none}
    let z := {x with message:=none}
    observedCost f t e s y=observedCost old t e s z ∧
    observedRisk f t e s y d k=observedRisk old t e s z d k := by
  simp [observedCost,observedRisk,byTime,knownBy,Option.filter,after]

theorem identical (m : Move) (t : Moment) (e : Extra) (s : Switch) (x : Attempt) (d : Item Freeze) (k : Balance)
    (time : ∀ a,m.notified=some a → a.through t=true)
    (data : ∀ l,x.message=some l → l.time.through t=true) :
    observedCost m t e s x=outlay m t e s x ∧
    observedRisk m t e s x d k=endangered m t e s x d k := by
  have cut {α : Type} (p : α → Bool) (o : Option α) (h : ∀ u, o=some u → p u=true) :
      o.filter p=o := by
    cases o with
    | none => rfl
    | some z => simp [Option.filter,h _ rfl]
  have a : byTime t m=m := by
    unfold byTime
    rw [cut (fun u => u.through t) m.notified time]
  have b : knownBy t x=x := by
    unfold knownBy
    rw [cut (fun u => u.time.through t) x.message data]
  simp [observedCost,observedRisk,a,b]

theorem consistent (m t e s x) (h : Route (byTime t m) t e s (knownBy t x)) :
    m.notified.filter (fun u => u.through t) =
      (x.message.filter (fun l => l.time.through t)).map Item.time ∧
    (∀ u,m.notified=some u → u.through t=true → x.transfer.time.earlier u=true) := by
  refine ⟨h.1.2.2.1,fun u g f => ?_⟩
  exact (notice _ _ _ _ _ _ h (show (byTime t m).notified=some u by
    simp [byTime,g,Option.filter,f])).2

theorem paired (m t e s x d k p n a b q)
    (r : observedRisk m t e s x d k=some (p,n))
    (u : observedCost m t e s x=some (a,b,q)) :
    p=a ∧ p=m.before.claim.creditor ∧ b=m.before.claim.debtor ∧ b≠a ∧
    n≤m.before.claim.units ∧ q+e.baseCost=e.totalCost :=
  whoPays (byTime t m) t e s (knownBy t x) d k p n a b q r u

end Dogma.Venue.Bank.Prior
