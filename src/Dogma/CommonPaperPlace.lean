import Dogma.CommonPaper




set_option autoImplicit false
namespace Dogma.CommonFrame.Paper
open Unity.Paper

inductive Result where
  | ended | sameHolder | incomplete | offered (conforms : Bool)
  deriving DecidableEq, Repr

structure Terms where
  reading : Standard.Reading
  rules : Option (List Standard.Rule)
  window : Option Timing.Window

def present (q : Position) (x : Demand) (a : Terms) (e : Quality.Event) : Result :=
  match phase q with
  | .ended => .ended
  | .retained => .sameHolder
  | .separate =>
    match a.rules,a.window with
    | some rs,some w => .offered (offer (pair (supports q)) x a.reading rs w e)
    | _,_ => .incomplete

def assess (s : Bool) (p : Position) (zs : List (Item Order))
    (x : Demand) (a : Terms) (e : Quality.Event) :=
  if intact p then (readAt s p e.act.time zs).map (fun q => (showAt q,present q x a e))
  else none

theorem assess_iff (s p zs x a e u r) :
    assess s p zs x a e=some (u,r) ↔
    ∃ q, Seen s p e.act.time zs q ∧ showAt q=u ∧ present q x a e=r := by
  by_cases h : Initial p <;>
    simp [assess,Seen,Option.map_eq_some,h,intact_iff,public,and_assoc,exists_and_left]

def Proper (q : Position) (x : Demand) (a : Terms) (e : Quality.Event) :=
  phase q=.separate ∧ ∃ rs w, a.rules=some rs ∧ a.window=some w ∧
    Describes (pair (supports q)) x ∧ w.start≤e.act.time.day ∧ e.act.time.day≤w.last ∧
    e.act.deal=q.bond.deal ∧ e.act.what.forKey=q.bond.key ∧
    x.against=e.act.what.giver ∧ x.byWhom=e.act.what.recipient ∧
    q.bond.conduct=.doAct ∧ q.bond.object=e.act.what.object ∧
    e.act.what.units=q.bond.units ∧ Standard.Allowed a.reading rs e.place

theorem proper_iff (q x a e) : present q x a e=.offered true ↔ Proper q x a e := by
  cases h : phase q <;> cases r : a.rules <;> cases w : a.window <;>
    simp [present,Proper,h,r,w,offered,pair,supports]

theorem sameTime (s p zs x a e u) : assess s p zs x a e=some (u,.offered true) ↔
    ∃ q, Seen s p e.act.time zs q ∧ showAt q=u ∧ Proper q x a e := by
  simp only [assess_iff,proper_iff]

theorem noClaim (q x a e) (h : phase q=.retained) :
    present q x a e=.sameHolder ∧ ¬Proper q x a e := by
  simp [present,h,Proper]

end Dogma.CommonFrame.Paper
