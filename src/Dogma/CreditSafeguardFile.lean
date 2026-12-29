import Dogma.CreditSafeguardSale
import Dogma.SecurityReading



set_option autoImplicit false
namespace Dogma.CreditSafeguard
open Competition Replacement

structure Dossier where
  file : Selected.File
  inventory : Attach.Inventory
  market : Market
  deriving Repr

structure Instruction where
  caller : Person
  debt : Key
  asset : Key
  deriving Repr, DecidableEq

abbrev Order := Item Instruction

def rights (p : Portion) : Rights := ⟨p.remaining,p.acquired.units⟩



theorem inventory_iff (q : Selected.File) (i : Attach.Inventory) (p : Portion) (cap : Nat)
    (token : Selected.token q = some p) (amount : q.collateral.amount = some cap)
    (order : q.priority = .originalFirst) :
    (∃ b, b ∈ Selected.inventory q i) ↔
      Attach.audit q.transition q.f q.limit q.terms i = some p ∧
      Attach.entry i q.terms = some q.collateral ∧
      Book.verified q.f q.limit q.terms q.collateral = true := by
  have link : Book.verified q.f q.limit q.terms q.collateral = true ↔
      Selected.attached q := by
    simp only [Book.verified, Bool.and_eq_true, beq_iff_eq,
      Cession.Bundle.present_iff, Selected.attached, and_assoc]
  rw [link]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨u,a,t⟩ := Selected.consistent _ _ _ h
    obtain ⟨_,e,s,_⟩ := (Selected.deposited ..).mp h
    have eq := Option.some.inj (t.symm.trans token)
    exact ⟨eq ▸ a,e,s⟩
  · rintro ⟨a,e,s⟩
    refine ⟨Pools.guaranteeFirst (rights p) p.terms.security.isSome cap q.funds,
      (Selected.deposited ..).mpr ⟨⟨p,a⟩,e,s,cap,p,amount,token,?_⟩⟩
    rw [order, ← both_iff, Pools.canonical]
    rfl



def documented (d : Dossier) (p : Portion) (cap : Nat) : Bool :=
  let q := d.file
  q.priority == Priority.originalFirst &&
    Attach.audit q.transition q.f q.limit q.terms d.inventory == some p &&
    Attach.entry d.inventory q.terms == some q.collateral &&
    Book.verified q.f q.limit q.terms q.collateral &&
    Cession.onMoney q.f.bond &&
    decide (0 < p.remaining ∧ 0 < p.acquired.units ∧ 0 < cap) &&
    q.collateral.kind == Cession.Bundle.Link.collateral &&
    p.terms.security == some q.collateral.term.key &&
    d.market.deal == q.f.bond.deal && d.market.asset == q.collateral.term.key &&
    !(q.collateral.ended.any (·.through d.market.close))

def title (d : Dossier) : Option (Portion × Nat) := do
  let p ← Selected.token d.file
  let cap ← d.file.collateral.amount
  if documented d p cap then some (p,cap) else none

def Title (d : Dossier) (p : Portion) (cap : Nat) : Prop :=
  let q := d.file
  Selected.token q = some p ∧ q.collateral.amount = some cap ∧
    q.priority = .originalFirst ∧ (∃ b, b ∈ Selected.inventory q d.inventory) ∧
    (q.f.bond.conduct = .doAct ∧ ∃ c, q.f.bond.object = .money c) ∧
    0 < p.remaining ∧ 0 < p.acquired.units ∧ 0 < cap ∧
    q.collateral.kind = .collateral ∧ p.terms.security = some q.collateral.term.key ∧
    d.market.deal = q.f.bond.deal ∧ d.market.asset = q.collateral.term.key ∧
    ∀ t, q.collateral.ended = some t → t.through d.market.close = false

theorem title_iff (d p cap) : title d = some (p,cap) ↔ Title d p cap := by
  have money : Cession.onMoney d.file.f.bond = true ↔
      d.file.f.bond.conduct = .doAct ∧ ∃ c, d.file.f.bond.object = .money c := by
    cases o : d.file.f.bond.object <;> simp [Cession.onMoney,o]
  have life : (!d.file.collateral.ended.any (·.through d.market.close)) = true ↔
      ∀ t, d.file.collateral.ended = some t → t.through d.market.close = false := by
    cases d.file.collateral.ended <;> simp [Option.any]
  have prelim : title d = some (p,cap) ↔ Selected.token d.file = some p ∧
      d.file.collateral.amount = some cap ∧ documented d p cap = true := by
    cases t : Selected.token d.file <;> cases a : d.file.collateral.amount <;>
      simp [title,t,a]
    constructor
    · rintro ⟨h,rfl,rfl⟩
      exact ⟨rfl,rfl,h⟩
    · rintro ⟨rfl,rfl,h⟩
      exact ⟨h,rfl,rfl⟩
  rw [prelim,Title]
  refine and_congr_right fun tk => and_congr_right fun amt => ?_
  simp only [documented,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,money,life,and_assoc]
  refine and_congr_right fun pr => ?_
  rw [inventory_iff _ _ _ _ tk amt pr]
  simp only [and_assoc]



theorem established (d p cap) (h : Title d p cap) :
    let f := d.file.f
    p.predecessor = f.bond.creditor ∧ p.acquired.creditor = f.person ∧
    p.predecessor ≠ p.acquired.creditor ∧ p.acquired.key = f.bond.key ∧
    p.acquired.debtor = f.bond.debtor ∧ p.acquired.source = f.bond.source ∧
    p.remaining + f.paid = f.bond.units ∧
    0 < p.remaining ∧ 0 < p.acquired.units ∧ p.acquired.units ≤ f.paid ∧
    p.terms.due = f.t.due ∧ p.terms.security = some d.market.asset ∧
    ∃ a ∈ Attach.acquired d.file.f d.inventory,
      a.term.key = d.market.asset ∧ a.holder = f.person ∧ Cession.Bundle.secures a.kind = true := by
  obtain ⟨tk,amt,pr,inv,_,k,t,_,_,sec,_,asset,_⟩ := h
  obtain ⟨audit,_⟩ := (inventory_iff _ _ _ _ tk amt pr).mp inv
  obtain ⟨_,_,due,key,src,deb,person,_,_,refs⟩ := Attach.attachedTo _ _ _ _ _ _ audit
  have issue := ((Benefit.produced ..).mp tk).2
  obtain ⟨_,_,_,_,_,pred,paid,_⟩ := (issue_iff ..).mp issue
  have different := (threePeople _ _ _ _ _ issue).2.2
  have bound := (no_double issue).1
  have cover := sec.trans (congrArg some asset.symm)
  obtain ⟨a,m,ke,sc⟩ := (refs _).2 cover
  exact ⟨pred,person,by rw [pred,person]; exact Ne.symm different,
    key,deb,src,paid,k,t,by omega,due,cover,a,m,ke,(Attach.owner _ _ _ m).1,sc⟩

def cutoff (d : Dossier) (e : Option Order) : Moment :=
  (e.map Item.time).getD d.market.close



def matchesOrder (d : Dossier) (p : Portion) (e : Option Order) : Bool :=
  e.all fun a => a.uid != d.file.f.act.uid && a.deal == d.market.deal &&
    a.what.caller == p.acquired.creditor && a.what.debt == p.acquired.key &&
    a.what.asset == d.market.asset

def Timely (d : Dossier) (p : Portion) (e : Option Order) : Prop :=
  (∀ a, e = some a → a.uid ≠ d.file.f.act.uid ∧ a.deal = d.market.deal ∧
    a.what.caller = p.acquired.creditor ∧ a.what.debt = p.acquired.key ∧
    a.what.asset = d.market.asset) ∧
  d.file.f.act.time.earlier (cutoff d e) = true ∧ p.terms.due.through (cutoff d e) = true ∧
  (cutoff d e).through d.market.close = true ∧
  ∃ b ∈ d.market.bids, b.opens.through (cutoff d e) = true ∧ 0 < b.price

def executable (d : Dossier) (p : Portion) (e : Option Order) :=
  matchesOrder d p e && d.file.f.act.time.earlier (cutoff d e) &&
    p.terms.due.through (cutoff d e) && (cutoff d e).through d.market.close &&
    decide (0 < best (cutoff d e) d.market.bids)

theorem executable_iff (d p e) : executable d p e = true ↔ Timely d p e := by
  simp only [executable,Timely,Bool.and_eq_true,decide_eq_true_eq,positive_iff,and_assoc]
  cases e <;> simp [matchesOrder,Option.all,and_assoc]

theorem without_order (d p e) (h : Timely d p e) : Timely d p none := by
  obtain ⟨_,fromPay,fromDue,limit,sale⟩ := h
  have pos := (positive_iff ..).mpr sale
  have enough := (positive_iff ..).mp (Nat.lt_of_lt_of_le pos (best_mono _ limit))
  refine ⟨by simp,?_,?_,?_,enough⟩
  · change d.file.f.act.time.earlier d.market.close = true
    rw [Moment.before_iff] at fromPay ⊢
    rw [Moment.through_iff] at limit
    omega
  · change p.terms.due.through d.market.close = true
    rw [Moment.through_iff] at fromDue limit ⊢
    omega
  · change d.market.close.through d.market.close = true
    simp [Moment.through]

end Dogma.CreditSafeguard
