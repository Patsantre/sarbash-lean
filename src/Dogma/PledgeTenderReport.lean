import Dogma.PledgeAttachment
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

structure Ruling where
  before : Nat
  endedByRefusal : Bool
  collectible : Nat
  deriving Repr, DecidableEq

def rule (i : Input) (v : Timing) (a : On) (balance price : Nat) : Ruling :=
  let yes := enough i v a i.file.payment.move.date balance price
  ⟨price,yes,if yes then 0 else price⟩

theorem ruling_iff (i v a balance price y) :
    rule i v a balance price=y ↔
      y.before=price ∧
      (y.endedByRefusal=true ↔ ∃ o, i.offer=some o ∧
        o.request.offered.what.giver=i.file.payment.i.surety ∧
        liveAt i.file i.facts.starts o.request.offered.time=true ∧
        Inheritance.Conditions i.file i.data o.request.offered.time ∧ 0<Inheritance.cap i.file ∧
        ∃ d, Proper i v a i.file.payment.move.date balance price o d) ∧
      y.collectible=(if y.endedByRefusal then 0 else price) := by
  rw [←enough_iff]
  cases y with
  | mk p f n =>
    cases f <;> cases h : enough i v a i.file.payment.move.date balance price <;>
      simp [rule,h,eq_comm]

inductive Decision where
  | paid
  | whole (why : Effect)
  | noRequest
  | needEvidence
  | independent
  | quoted (xs : List ((ResultLine × ResultLine) × Ruling × Ruling))
  | alternatives (both : Pair) (atLoss atCall : Ruling)
  deriving Repr, DecidableEq

def bothOrders (i : Input) (v : Timing) (a : On) (n : Nat) (x : ResultLine × ResultLine) :=
   (x,rule i v a n x.1.payable,rule i v a n x.2.payable)

def decideOn (w : From) (i : Input) (v : Timing) (a : On) (n : Nat) : Outcome → Decision
  | .paid => .paid
  | .released e => .whole e
  | .noRequest => .noRequest
  | .needEvidence => if CanUse i a w ∧ enough i v a i.file.payment.move.date n 0=true then .independent else .needEvidence
  | .quoted rows => .quoted (rows.map (bothOrders i v a n))
  | .alternatives x => .alternatives x (rule i v a n x.atLoss) (rule i v a n x.atCall)

structure Docket where
  whole : View
  literal : Outcome
  nominal : Option (View × Outcome)
  net : Decision
  deriving Repr, DecidableEq




def byOffer (w : From) (l : Lost.Reading) (i : Input) (r : Route)
    (v : Timing) (a : On) (xs : Payments) : Option Docket :=
  (assess w l i r v .whole xs).map fun z =>
    ⟨z.1,z.2,assess w l i r v .alsoLiability xs,decideOn w i v a z.1.account.outstanding z.2⟩

theorem docket_iff (w l i r v a xs z) :
    byOffer w l i r v a xs=some z ↔
      assess w l i r v .whole xs=some (z.whole,z.literal) ∧
      assess w l i r v .alsoLiability xs=z.nominal ∧
      z.net=decideOn w i v a z.whole.account.outstanding z.literal := by
  cases z
  cases h : assess w l i r v .whole xs with
  | none => simp [byOffer,h]
  | some p =>
    cases p
    simp only [byOffer,h,Option.map,Option.some.injEq,Docket.mk.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    rintro ⟨⟨rfl,rfl⟩,rfl,rfl⟩;exact ⟨rfl,rfl,rfl,rfl⟩

theorem rows_iff (w l i r v a xs z ys)
    (ok : byOffer w l i r v a xs=some z) :
    z.net=.quoted ys ↔ ∃ rows, assess w l i r v .whole xs=some (z.whole,.quoted rows) ∧
      ys=rows.map (bothOrders i v a z.whole.account.outstanding) := by
  obtain ⟨e,_,q⟩ := (docket_iff ..).mp ok
  rw [q,e]
  cases z.literal
  case needEvidence =>
    simp only [decideOn];split <;> simp
  all_goals simp [decideOn,eq_comm]

theorem timings_iff (w l i r v a xs z p u c)
    (ok : byOffer w l i r v a xs=some z) :
    z.net=.alternatives p u c ↔ assess w l i r v .whole xs=some (z.whole,.alternatives p) ∧
      u=rule i v a z.whole.account.outstanding p.atLoss ∧
      c=rule i v a z.whole.account.outstanding p.atCall := by
  obtain ⟨e,_,q⟩ := (docket_iff ..).mp ok
  rw [q,e]
  cases z.literal
  case needEvidence =>
    simp only [decideOn];split <;> simp
  all_goals simp [decideOn,eq_comm]
  rintro rfl;exact Iff.rfl

theorem fromSamePair (w l i r v a xs z ys m n u c)
    (ok : byOffer w l i r v a xs=some z)
    (has : z.net=.quoted ys) :
    ((m,n),u,c) ∈ ys ↔ m ∈ Damage.compare w l (underlying i) .allClaims ∧
        n ∈ Damage.compare w l (underlying i) .securedOnly ∧
        m.before.interest=n.before.interest ∧ m.after.interest=n.after.interest ∧
        u=rule i v a z.whole.account.outstanding m.payable ∧
        c=rule i v a z.whole.account.outstanding n.payable := by
  obtain ⟨rows,ok2,rfl⟩ := (rows_iff _ _ _ _ _ _ _ _ _ ok).mp has
  obtain ⟨_,_,_,_,_,_,_,h⟩ := both _ _ _ _ _ _ _ _ _ ok2
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨m',n'⟩,r,eq⟩
    cases eq
    obtain ⟨x,y,q,s⟩ := (h ..).mp r
    exact ⟨x,y,q,s,rfl,rfl⟩
  rintro ⟨x,y,q,s,rfl,rfl⟩
  exact ⟨(m,n),(h ..).mpr ⟨x,y,q,s⟩,rfl⟩

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
