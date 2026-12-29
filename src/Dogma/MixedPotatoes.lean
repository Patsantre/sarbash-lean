import Dogma.VolunteerDefect






set_option autoImplicit false
namespace Dogma.Defects.Volunteer.Store
open Actor Stock

structure Count where
  stock : Lot
  event : Item Delivery
  act : Stock.Record
  complete : Bool
  removed : Nat
  lost : Nat
  saved : Nat
  link : Evidence
  deriving DecidableEq, Repr

def arrival (x : Count) := x.event.what.units
def total (x : Count) := x.stock.units + arrival x
def balance (x : Count) :=
  x.removed + x.lost + x.saved = total x

def entire (c : Case) (x : Count) :=
  x.complete && x.event == c.frame.proposal && x.link == .yes &&
  decide (0 < arrival x) && decide (x.removed + x.lost + x.saved = total x) &&
  x.lost == total x

theorem all_iff (c x) : entire c x = true ↔
    x.complete = true ∧ x.event = c.frame.proposal ∧ x.link = .yes ∧
    0 < arrival x ∧ balance x ∧ x.removed = 0 ∧ x.saved = 0 := by
  simp only [entire,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,balance]
  constructor
  · rintro ⟨d,w,p,r,k,l⟩
    exact ⟨d,w,p,r,k,by omega,by omega⟩
  · rintro ⟨d,w,p,r,k,l,f⟩
    exact ⟨d,w,p,r,k,by omega⟩



def Portion (x : Count) (old new : Nat) :=
  old ≤ x.stock.units ∧ new ≤ arrival x ∧ old + new = x.lost

theorem partition (x) :
    x.lost = total x ↔ (∃ a b, Portion x a b) ∧
       ∀ a b, Portion x a b → a = x.stock.units ∧ b = arrival x := by
  unfold Portion total
  constructor
  · intro h
    exact ⟨⟨_,_,Nat.le_refl _,Nat.le_refl _,h.symm⟩, by intros; omega⟩
  · rintro ⟨⟨a,b,h⟩,z⟩
    have := z a b h
    omega

def own (x : Count) : Damage :=
  ⟨x.event.uid,x.stock.owner,x.stock.number,x.stock.units,x.link == .yes⟩

structure Finding where
  responsible : Person
  ownLost : Nat
  deliveredLost : Nat
  deriving Repr, DecidableEq

def decideLoss (v : Defects.Reading) (c : Case) (orders : Bool) (p : Purpose) (x : Count) :=
  if entire c x then
    (lossAt v c orders p x.stock x.act (own x)).map fun k =>
      Finding.mk k x.stock.units (arrival x)
  else none

def Proven (c : Case) (orders : Bool) (p : Purpose) (x : Count) (z : Finding) :=
  x.complete = true ∧ x.event = c.frame.proposal ∧ x.link = .yes ∧
  0 < arrival x ∧ balance x ∧ x.removed = 0 ∧ x.saved = 0 ∧
  Whole c x.stock x.act (own x) ∧ p.why = .assumesOrder ∧ supported c p = true ∧
  orders = true ∧ c.frame.intact = true ∧ Outsider c.frame ∧
  ¬Commissioned c.frame ∧ z = ⟨c.frame.proposal.what.giver,x.stock.units,arrival x⟩

theorem case_iff (v c orders p x z) :
    decideLoss v c orders p x = some z ↔ Proven c orders p x z := by
  rw [decideLoss,if_result,all_iff,Option.map_eq_some']
  constructor
  · rintro ⟨⟨m,e,l,u,b,a,k⟩,q,d,rfl⟩
    rw [lossAt,if_result,Bool.and_eq_true,beq_iff_eq,stock_iff,Option.bind_eq_some] at d
    obtain ⟨⟨w,y⟩,r,g,i⟩ := d
    obtain ⟨o,_,_,j,_,h,_⟩ := independentDuty _ _ _ _ _ g
    rw [evaluate,if_result] at g
    obtain ⟨_,intact,out,_⟩ := (initiative_iff ..).mp g.2
    exact ⟨m,e,l,u,b,a,k,y,w,g.1,o,intact,out,j,by rw [((h q).mp i).2]⟩
  · rintro ⟨m,e,l,u,b,a,k,y,w,g,rfl,i,t,d,rfl⟩
    have good : report v c true = some (both v c) :=
      (initiative_iff ..).mpr ⟨rfl,i,t,d,y.1.2.2.2.2.1,rfl⟩
    refine ⟨⟨m,e,l,u,b,a,k⟩,_,?_,rfl⟩
    rw [lossAt,if_result,Bool.and_eq_true,beq_iff_eq,stock_iff]
    refine ⟨⟨w,y⟩,?_⟩
    rw [evaluate,if_pos g,good]
    exact ((own_act_only v c _ good).1 _).mpr ⟨y.1,rfl⟩

theorem consequence {v c orders p x z} (h : decideLoss v c orders p x = some z) :
    ¬ Commissioned c.frame ∧ z.responsible ≠ c.frame.principal.debtor ∧
    z.responsible = x.event.what.giver ∧ z.ownLost + z.deliveredLost = x.lost ∧
    z.ownLost < x.lost ∧ (∀ a b, Portion x a b → a = z.ownLost ∧ b = z.deliveredLost) ∧
    lossAt v c orders p x.stock x.act (own x) = some z.responsible := by
  obtain ⟨_,e,_,u,b,a,k,_,_,_,_,_,o,d,rfl⟩ := (case_iff ..).mp h
  have all : x.lost = total x := by unfold balance at b; omega
  rw [decideLoss,if_result,Option.map_eq_some'] at h
  obtain ⟨_,q,r,g⟩ := h
  change Finding.mk q x.stock.units (arrival x) = _ at g
  have eq : q = c.frame.proposal.what.giver := (Finding.mk.inj g).1
  have less : x.stock.units < x.lost := by rw [all,total]; omega
  exact ⟨d,o.1,by rw [e],all.symm,less,((partition ..).mp all).2,by rw [eq] at r; exact r⟩

theorem same (v w c orders p x) :
    decideLoss v c orders p x = decideLoss w c orders p x := by
  cases a : decideLoss v c orders p x with
  | some z => exact ((case_iff ..).mpr ((case_iff ..).mp a)).symm
  | none =>
    cases b : decideLoss w c orders p x with
    | none => rfl
    | some z =>
      have t := (case_iff v c orders p x z).mpr ((case_iff ..).mp b)
      rw [a] at t
      contradiction

end Dogma.Defects.Volunteer.Store
