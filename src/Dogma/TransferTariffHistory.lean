import Dogma.CessionEntirePayment
import Dogma.CessionDoubleCost



set_option autoImplicit false
namespace Dogma.Cession.TransferTariff
open Bank Bank.Price

theorem money_iff (r : Right) (f : Votes.Facts)
    (money : r.b.conduct = .doAct ∧ ∃ u, r.b.object = .money u) :
    Votes.partialOK r f = true ↔ f.cashPartBan = false := by
  simp [Votes.partialOK, (Foreign.cashBond_iff _).mpr money]

def transfer (x : Placement) (t : Moment) : Option Share :=
  if x.bargain.quantity < x.r.b.units then place x t else none

def Title (x : Placement) (t : Moment) (s : Share) : Prop :=
  x.r.b.object = .money x.unit ∧ x.r.b.conduct = .doAct ∧ x.former ≠ x.current ∧
  0 < x.bargain.quantity ∧ x.bargain.quantity < x.r.b.units ∧
  x.facts.cashPartBan = false ∧ x.facts.ban = false ∧
  Votes.permission x.r x.m x.facts = true ∧
  (∃ ps, Votes.voters x.m x.facts.group = some ps ∧
    ∀ p ∈ ps, yes x.m p x.m.date x.facts.approvals = true) ∧
  Change x.r (stage x) t true s

theorem transfer_iff (x t s) : transfer x t = some s ↔ Title x t s := by
  have a : allowed x = true ↔ Votes.Permitted x.r x.m x.bargain.quantity x.facts :=
    Votes.features_iff ..
  unfold transfer
  split
  · next lt =>
    rw [place_iff]
    constructor
    · rintro ⟨m,c,d,p,k⟩
      rw [a.mpr p] at k
      obtain ⟨b,u,w,n,_,e⟩ := p
      have y := (Votes.partial_iff ..).mpr (e.resolve_left (Nat.ne_of_lt lt))
      exact ⟨m,c,d,n,lt,(money_iff _ _ ⟨c,_,m⟩).mp y,b,u,w,k⟩
    · rintro ⟨m,c,d,n,_,y,b,u,w,k⟩
      have p : Votes.Permitted x.r x.m x.bargain.quantity x.facts :=
        ⟨b,u,w,n,Nat.le_of_lt lt,.inr ((Votes.partial_iff ..).mp
          ((money_iff _ _ ⟨c,_,m⟩).mpr y))⟩
      exact ⟨m,c,d,p,by rw [a.mpr p]; exact k⟩
  · next ge =>
    exact ⟨fun h => by contradiction, fun h => (ge h.2.2.2.2.1).elim⟩

theorem shares {x t s} (h : Title x t s) :
    s.prior.b.units + s.acquired.b.units = x.r.b.units ∧
    s.acquired.b.units = x.bargain.quantity ∧
    s.prior.b.creditor = x.m.old ∧ s.acquired.b.creditor = x.m.next ∧
    0 < s.prior.b.units ∧ 0 < s.acquired.b.units := by
  have ok := (transfer_iff ..).mpr h
  obtain ⟨_,_,_,pos,lt,_⟩ := h
  rw [transfer, if_pos lt] at ok
  obtain ⟨p,q,j,_,_,i⟩ := parts _ _ _ ok
  exact ⟨p,q,i,j,by omega,by omega⟩





structure Story where
  x : Placement
  banks : Banks
  whole : Rate
  old : Pair.Line
  buyer : Pair.Line
  special : Bool
  refunds : History

def facts (h : Story) : Cost.Facts := { Bank.source h.x with special := h.special }

def single (h : Story) := amount h.whole h.banks.was
def fees (h : Story) := h.old.invoice.charged + h.buyer.invoice.charged




def settled (h : Story) (t : Moment) (l : Pair.Line) (k : Key) (n : Nat) :=
  Whole.wholePosting h.x l.wire l.credit t && l.wire.number == k &&
  l.credit.number == k && l.credit.amount == n &&
  priced h.x h.banks l.tariff l.credit l.invoice

def Settled (h : Story) (t : Moment) (l : Pair.Line) (k : Key) (n : Nat) :=
  let i := l.wire
  let p := l.credit
  let c := l.invoice
  i.reference = h.x.m ∧ i.payer = h.x.m.debtor ∧ i.id ≠ h.x.m.id ∧
  h.x.m.date.earlier i.ordered = true ∧ i.ordered.through t = true ∧
  0 < i.amount ∧ i.amount ≤ h.x.r.b.units ∧ p.id ≠ i.id ∧ p.id ≠ h.x.m.id ∧
  p.order = i.id ∧ p.reference = h.x.m ∧ p.fromParty = h.x.m.debtor ∧
  p.unit = h.x.unit ∧ p.amount = i.amount ∧ i.ordered.through p.booked = true ∧
  p.booked.through t = true ∧ p.received = true ∧
  i.number = k ∧ p.number = k ∧ p.amount = n ∧
  Applies h.x h.banks l.tariff p.booked ∧ c.posting = p.id ∧ c.move = h.x.m ∧
  c.customer = h.x.m.debtor ∧ c.unit = h.x.unit ∧
  (∃ b, whereTo h.banks p.number = some b ∧ amount l.tariff b = c.charged) ∧
  amount l.tariff h.banks.was = c.usual

theorem settled_iff (h t l k n) : settled h t l k n = true ↔ Settled h t l k n := by
  simp [settled, Settled, Whole.wholePosting, price, and_assoc]

def ids (h : Story) :=
  [h.x.m.id,h.old.wire.id,h.old.credit.id,h.buyer.wire.id,h.buyer.credit.id]

def wires (h : Story) (t : Moment) (s : Share) :=
  Many.distinct (ids h) && h.old.wire.ordered.earlier h.old.credit.booked &&
  h.old.credit.booked.earlier h.buyer.wire.ordered &&
  h.buyer.wire.ordered.earlier h.buyer.credit.booked &&
  appliesTo h.x h.banks h.whole h.old.credit.booked &&
  settled h t h.old h.x.former s.prior.b.units &&
  settled h t h.buyer h.x.current s.acquired.b.units

def Wires (h : Story) (t : Moment) (s : Share) :=
  Many.Distinct (ids h) ∧ h.old.wire.ordered.earlier h.old.credit.booked = true ∧
  h.old.credit.booked.earlier h.buyer.wire.ordered = true ∧
  h.buyer.wire.ordered.earlier h.buyer.credit.booked = true ∧
  Applies h.x h.banks h.whole h.old.credit.booked ∧
  Settled h t h.old h.x.former s.prior.b.units ∧
  Settled h t h.buyer h.x.current s.acquired.b.units

theorem wires_iff (h t s) : wires h t s = true ↔ Wires h t s := by
  simp only [wires, Wires, Bool.and_eq_true, Many.distinct_iff, scope, settled_iff, and_assoc]

theorem two_credits {h t s} (title : Title h.x t s) (w : Wires h t s) :
    h.old.credit.received = true ∧ h.buyer.credit.received = true ∧
    h.old.credit.id ≠ h.buyer.credit.id ∧
    owner h.x h.old.credit.number = some h.x.m.old ∧
    owner h.x h.buyer.credit.number = some h.x.m.next ∧
    h.old.credit.amount = s.prior.b.units ∧ h.buyer.credit.amount = s.acquired.b.units ∧
    h.old.credit.amount + h.buyer.credit.amount = h.x.r.b.units := by
  obtain ⟨d,_,_,_,_,a,b⟩ := w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ra,_,ia,pa,_⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rb,_,ib,pb,_⟩ := b
  have dif := title.2.2.1
  refine ⟨ra,rb,?_,(account _ _ _ dif).mpr (.inl ⟨ia,rfl⟩),
    (account _ _ _ dif).mpr (.inr ⟨ib,rfl⟩),pa,pb,?_⟩
  · rw [← Many.distinct_iff] at d
    simp [ids, Many.distinct] at d
    exact d.2.2.1.2
  · rw [pa,pb,(shares title).1]

end Dogma.Cession.TransferTariff
