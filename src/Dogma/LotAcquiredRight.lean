import Dogma.LotAcquired
import Dogma.RightInstead






set_option autoImplicit false
namespace Dogma.LotAcquired
open Cession SecurityInKind SecuritiesPerformance
open Substitute.Receipt



structure Specification where
  debt : Bond
  subject : Right
  face : Nat
  agreed : Evidence

structure Tender where
  file : Case
  scale : Scale
  cut : Moment
  terms : Item Specification
  act : Act
  contract : Closing.Assignment




def matchesTerms (p : Tender) :=
  let b := p.file.original.b
  let a := p.contract
  let w := p.terms.what
  let e := p.act.raw.delivery
  p.file.prior.isEmpty && p.terms.deal == b.deal && p.terms.time.through e.time &&
  w.agreed == .yes && w.debt == b && w.subject == a.right &&
  b.object == .right a.right.b.key && a.right.b.key != b.key &&
  decide (0 < w.face ∧ b.units * w.face = a.right.b.units ∧
    e.what.units * w.face = a.bargain.quantity) &&
  a.move.id == e.uid && a.move.date == e.time &&
  a.move.old == e.what.giver && a.move.next == e.what.recipient &&
  Many.distinct ([b.key,b.source,p.terms.uid,p.scale.uid,p.file.grant.uid,
    a.right.b.key,a.right.b.source] ++ ids p.act)

def MatchesTerms (p : Tender) :=
  let b := p.file.original.b
  let a := p.contract
  let w := p.terms.what
  let e := p.act.raw.delivery
  p.file.prior = [] ∧ p.terms.deal = b.deal ∧ p.terms.time.through e.time = true ∧
  w.agreed = .yes ∧ w.debt = b ∧ w.subject = a.right ∧
  b.object = .right a.right.b.key ∧ a.right.b.key ≠ b.key ∧
  0 < w.face ∧ b.units * w.face = a.right.b.units ∧
  e.what.units * w.face = a.bargain.quantity ∧
  a.move.id = e.uid ∧ a.move.date = e.time ∧
  a.move.old = e.what.giver ∧ a.move.next = e.what.recipient ∧
  Many.Distinct ([b.key,b.source,p.terms.uid,p.scale.uid,p.file.grant.uid,
    a.right.b.key,a.right.b.source] ++ ids p.act)

theorem matchesTerms_iff (p) : matchesTerms p = true ↔ MatchesTerms p := by
  cases h : p.file.prior <;> simp [matchesTerms,MatchesTerms,h,List.isEmpty,Many.distinct_iff,and_assoc]

def inventory (p : Tender) :=
  let h := p.file.stock
  h.bookEntrySecurity == .no && h.issue == p.contract.right.b.key &&
  h.ownership == .yes && h.disposal == .yes && h.asOf.through p.contract.move.date &&
  h.available == p.contract.right.b.units && h.debit.holder == p.contract.move.old &&
  h.credit.holder == p.contract.move.next

def Inventory (p : Tender) :=
  let h := p.file.stock
  h.bookEntrySecurity = .no ∧ h.issue = p.contract.right.b.key ∧
  h.ownership = .yes ∧ h.disposal = .yes ∧ h.asOf.through p.contract.move.date = true ∧
  h.available = p.contract.right.b.units ∧ h.debit.holder = p.contract.move.old ∧
  h.credit.holder = p.contract.move.next

theorem inventory_iff (p) : inventory p = true ↔ Inventory p := by
  simp [inventory,Inventory,and_assoc]

def assign (a : Closing.Assignment) : Option Share :=
  if Closing.authorize a then
    match Closing.pass a with
    | .shifted v => some v
    | _ => none
  else none

def Assigned (a : Closing.Assignment) (v : Share) :=
  Closing.authorize a = true ∧
  Votes.lawfulSubject a.right a.move a.bargain.quantity a.facts = true ∧
  Votes.Permitted a.right a.move a.bargain.quantity a.facts ∧
  Change a.right ⟨a.move,.agreement a.bargain,some a.move.date⟩ a.move.date true v

theorem assign_iff (a v) : assign a = some v ↔ Assigned a v := by
  have g : assign a = some v ↔ Closing.authorize a = true ∧ Closing.pass a = .shifted v := by
    unfold assign
    cases Closing.authorize a <;> cases Closing.pass a <;> simp
  simp [g,Assigned,Closing.pass,Votes.title_iff]

def deliver (p : Tender) : Option (Share × Award) :=
  if matchesTerms p && inventory p then do
    let v ← assign p.contract
    let z ← part p.file p.scale p.cut p.file.original 0 p.act
    return (v,z)
  else none

def Delivered (p : Tender) (v : Share) (z : Award) :=
  MatchesTerms p ∧ Inventory p ∧ Assigned p.contract v ∧
  Passes p.file p.scale p.cut p.file.original 0 p.act z

theorem deliver_iff (p v z) : deliver p = some (v,z) ↔ Delivered p v z := by
  unfold deliver Delivered
  split <;> simp_all [Bool.and_eq_true,matchesTerms_iff,inventory_iff,bind,Option.bind_eq_some,
    assign_iff,part_iff,Option.pure_def,and_assoc]

theorem deliverySize {a v} (h : Assigned a v) :
    v.acquired.b.units = a.bargain.quantity ∧
    v.prior.b.units + v.acquired.b.units = a.right.b.units ∧
    v.acquired = {a.right with b := {a.right.b with creditor := a.move.next, units := a.bargain.quantity}} ∧
    a.right.b.creditor = a.move.old ∧ v.source = a.move.id ∧ v.atDate = a.move.date := by
  obtain ⟨_,_,allowed,_,_,m,_,_,_,_,_,split⟩ := h
  have le := allowed.2.2.2.2.1
  change Split a.right a.move (min a.right.b.units a.bargain.quantity) v at split
  rw [Nat.min_eq_right le] at split
  have sum := (remains _ _ _ _ split le).1
  exact ⟨by rw [split.2.1],by omega,split.2.1,m.2.2.2.1,split.2.2⟩

theorem twoRights {p v z} (h : deliver p = some (v,z)) :
    v.acquired.b.key ≠ z.share.acquired.b.key ∧
    v.acquired.b.creditor = p.file.original.b.creditor ∧
    p.contract.right.b.creditor = z.share.acquired.b.creditor ∧
    v.acquired.b.units = p.act.raw.delivery.what.units * p.terms.what.face ∧
    v.prior.b.units + v.acquired.b.units = p.terms.what.subject.b.units ∧
    v.atDate = p.act.raw.delivery.time ∧ v.atDate.through z.share.atDate = true ∧
    z.share.acquired.b.units = p.act.raw.attributed ∧
    z.share.acquired.b.debtor = p.file.original.b.debtor ∧
    z.share.acquired.terms = p.file.original.terms ∧
    z.share.acquired.b.units * p.scale.what.price ≤ p.scale.what.ceiling := by
  obtain ⟨spec,_,a,b⟩ := (deliver_iff ..).mp h
  obtain ⟨_,_,_,_,_,subj,_,diff,_,_,face,_,day,giver,recip,_⟩ := spec
  obtain ⟨qty,sum,g,holder,_,d⟩ := deliverySize a
  obtain ⟨new,_,_,_,old,_,_,_,_,_,_,_,_,order,tm,_⟩ := partiesAndDate b
  have prior := b.2.2.1.1
  rw [prior] at old
  obtain ⟨_,q,_,_,_,_,_,limit,_⟩ := extent b
  rw [Nat.zero_add] at limit
  refine ⟨?_,?_,?_,qty.trans face.symm,by rw [subj]; exact sum,d.trans day,?_,q,?_,?_,by rwa [q]⟩
  · rw [g,new]; exact diff
  · rw [g]; exact recip.trans old.symm
  · rw [new]; exact holder.trans giver
  · rw [d,day,tm]; exact order
  · rw [new]
  · rw [new]



theorem whole {p v z} (h : deliver p = some (v,z)) :
    v.prior.b.units = 0 ↔ p.act.raw.delivery.what.units = p.file.original.b.units := by
  obtain ⟨spec,_,a,_⟩ := (deliver_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,pos,full,qty,_⟩ := spec
  obtain ⟨n,sum,_⟩ := deliverySize a
  constructor
  · intro zero
    apply Nat.eq_of_mul_eq_mul_right pos
    omega
  · intro all
    rw [all] at qty
    omega

theorem noShortTransfer (p : Tender) (unit : p.file.original.b.units = 1)
    (short : p.contract.bargain.quantity < p.contract.right.b.units) :
    deliver p = none := by
  cases h : deliver p with
  | none => rfl
  | some w =>
    obtain ⟨v,z⟩ := w
    obtain ⟨spec,_,_,b⟩ := (deliver_iff ..).mp h
    obtain ⟨_,_,_,_,_,_,_,_,_,full,qty,_⟩ := spec
    rw [unit,Nat.one_mul] at full
    obtain ⟨pos,e,le,hi,_⟩ := extent b
    have positive : 1 ≤ p.act.raw.delivery.what.units := by omega
    have enough := Nat.mul_le_mul_right p.terms.what.face positive
    rw [Nat.one_mul] at enough
    omega

end Dogma.LotAcquired
