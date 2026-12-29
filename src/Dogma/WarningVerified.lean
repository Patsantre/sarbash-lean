import Dogma.WarningAccess
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Secondary.Warning





structure Folder where
  basis : Basis
  demand : Process
  paid : Item Delivery
  asOf : Moment
  warned : List DeliveryRecord
  summons : List DeliveryRecord
  defence : Evidence
  deriving Repr, DecidableEq

def entries (b : Folder) :=
  previous b.basis ++ ids b.demand b.paid b.warned b.summons

def admitted (b : Folder) :=
  let p := b.demand
  enough b.basis p && EventKeys.distinct (entries b) &&
    supported p b.asOf b.paid && Foreign.money p.obligation.debt.object &&
    defaultRoute p.obligation.basis==Path.recourse &&
    decide (0<spent p b.paid b.defence)

def Allowed (b : Folder) :=
  let p := b.demand
  (∃ n, quota b.basis p=some n ∧ 0<p.amount ∧ p.amount≤n) ∧
    EventKeys.Unique (entries b) ∧ supported p b.asOf b.paid=true ∧
    (∃ k, p.obligation.debt.object=.money k) ∧
    defaultRoute p.obligation.basis=.recourse ∧ 0<spent p b.paid b.defence

theorem allowed_iff (b) : admitted b=true ↔ Allowed b := by
  simp [admitted,Allowed,enough_iff,EventKeys.distinct_iff,Foreign.money_iff,and_assoc]

def decideCase (v : Horizon) (b : Folder) : Option Answer :=
  if admitted b then
    (observed v b.demand b.paid.time b.asOf b.warned b.summons).map
      (fun ok => compute b.demand b.paid .recourse (!ok) b.defence)
  else none

theorem decide_iff (v b z) : decideCase v b=some z ↔
    Allowed b ∧ ∃ ok, observed v b.demand b.paid.time b.asOf b.warned b.summons=some ok ∧
      Valid b.demand b.paid .recourse (!ok) b.defence z := by
  simp only [decideCase,←allowed_iff,←compute_iff]
  cases admitted b <;> simp [Option.map_eq_some']

theorem entitlement (v b z) (h : decideCase v b=some z) :
    let p := b.demand
    Established .citation p.obligation p.called ∧
    (∃ n, quota b.basis p=some n ∧ z.net≤n) ∧
    z.route=.recourse ∧ z.basis=b.paid.uid ∧
    z.net≤b.paid.what.units ∧ z.net≤p.obligation.bound ∧
    (b.defence.reduced=true → z.challenged=0) := by
  obtain ⟨⟨⟨n,r,_,l⟩,_⟩,_,_,w⟩ := (decide_iff ..).mp h
  obtain ⟨k,m,p,q,_⟩ := no_double _ _ _ _ _ _ w
  exact ⟨((quota_iff ..).mp r).1,⟨n,r,Nat.le_trans p l⟩,w.1,w.2.2.2.1,k,m,q⟩

theorem contested (v b z) (h : decideCase v b=some z)
    (q : observed v b.demand b.paid.time b.asOf b.warned b.summons=some false)
    (e : b.defence.oldDefence=true) (k : b.defence.exercised=true) :
    z.net=min z.gross b.defence.goodPrice := by
  obtain ⟨_,flag,l,u⟩ := (decide_iff ..).mp h
  have hb := Option.some.inj (l.symm.trans q)
  subst flag
  exact opposed _ _ _ _ u e k

theorem bar (v b) (h : existsAt .citation b.demand.obligation b.demand.called=false) :
    decideCase v b=none := by
  cases k : decideCase v b with
  | none => rfl
  | some z =>
    have y := (source_iff ..).mpr (entitlement _ _ _ k).1
    rw [h] at y;contradiction

end Dogma.Secondary.Warning
