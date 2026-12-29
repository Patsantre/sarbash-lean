import Dogma.OffsetReversion
import Dogma.Performance
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.Against
open Passive



structure Project where
  job : Bond
  delivered : Item Delivery
  result : Nat
  priceKey : Key
  agreedPrice : Nat
  currency : Nat
  signed : Evidence
  accepted : Evidence

namespace Project
def debt (p : Project) : Bond :=
  ⟨p.priceKey,p.job.deal,p.job.key,.agreement,p.job.creditor,p.job.debtor,
    .doAct,.money p.currency,p.agreedPrice⟩

def matchesCase (p : Project) (a : Case) :=
  a.loan.file.group.formation == .borrowing && a.loan.file.basis == .agreement &&
  a.loan.file.object == .money p.currency && a.loan.file.group.payers.member a.via &&
  p.job.deal != a.loan.file.deal && p.job.key != a.loan.file.key && p.job.key != p.priceKey &&
  p.job.basis == .agreement && p.job.object == .work p.result &&
  p.job.debtor == a.via && p.job.creditor == a.loan.file.group.holders.one &&
  p.signed == .yes && p.accepted == .yes && p.job.direct p.delivered &&
  p.delivered.what.units == p.job.units && decide (0 < p.agreedPrice) &&
  a.price.b == p.debt && p.delivered.uid != a.said.uid && p.delivered.time.earlier a.said.time

theorem origin (p a) : matchesCase p a=true ↔
    a.loan.file.group.formation = .borrowing ∧ a.loan.file.basis = .agreement ∧
    a.loan.file.object = .money p.currency ∧ a.via ∈ a.loan.file.group.payers.ids ∧
    p.job.deal ≠ a.loan.file.deal ∧ p.job.key ≠ a.loan.file.key ∧ p.job.key ≠ p.priceKey ∧
    p.job.basis = .agreement ∧ p.job.object = .work p.result ∧
    p.job.debtor = a.via ∧ p.job.creditor = a.loan.file.group.holders.one ∧
    p.signed = .yes ∧ p.accepted = .yes ∧ Qualifies p.job p.delivered ∧
    p.delivered.what.units = p.job.units ∧ 0 < p.agreedPrice ∧
    a.price.b = p.debt ∧ p.delivered.uid ≠ a.said.uid ∧ p.delivered.time.earlier a.said.time=true := by
  simp [matchesCase,Parties.member_iff,direct_iff,and_assoc]

def run (p : Project) (v : View) (a : Case) (cut : Moment) (es : List Step) :=
  if p.matchesCase a && a.said.time.through cut &&
    es.all (fun e => e.uid != p.delivered.uid &&
      (forWork a cut e == 0 || p.delivered.time.earlier e.time))
  then ledger v a cut es else none

theorem exact (p v a t es r) : run p v a t es=some r ↔
    p.matchesCase a=true ∧ a.said.time.through t=true ∧
    (∀ e ∈ es, e.uid ≠ p.delivered.uid ∧
      (forWork a t e=0 ∨ p.delivered.time.earlier e.time=true)) ∧
    ledger v a t es=some r := by
  simp [run,List.all_eq_true,and_assoc,ite_eq_right_iff]
  split
  · next k => exact ⟨fun r => ⟨k.1,k.2.1,k.2.2,r⟩,fun w => w.2.2.2⟩
  · next k => exact iff_of_false (by intro h;cases h) (fun w => k ⟨w.1,w.2.1,w.2.2.1⟩)

theorem balance (p v a t es r) (h : run p v a t es=some r) :
    a.price.b.basis=.agreement ∧ a.price.b.deal ≠ a.loan.file.deal ∧
    a.price.b.debtor=a.loan.file.group.holders.one ∧ a.price.b.creditor=a.via ∧
    r.counter + r.used + min (feePaid a t es) p.agreedPrice = p.agreedPrice := by
  obtain ⟨w,_,_,k⟩ := (exact ..).mp h
  obtain ⟨_,_,_,_,u,_,_,_,_,q,j,_,_,_,_,_,l,_⟩ := (origin ..).mp w
  have g := (priceBound _ _ _ _ _ k).1
  rw [l] at g ⊢
  exact ⟨rfl,u,j,q,g⟩
end Project
end Dogma.Plural.Against
