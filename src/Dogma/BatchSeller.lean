import Dogma.BatchCases




set_option autoImplicit false
namespace Dogma.Exchange.Batch

def exitLimit (o : Order) (z : Totals) (u : Moment) :=
  supplyLimit {o with rules:={o.rules with suspend:=o.rules.abandon}} z u

theorem exit_iff (o z u n) : exitLimit o z u=some n ↔
    o.sequence=.advance ∧ divisible o=true ∧ o.due.earlier u=true ∧
    (o.awaitWhole=false ∨ z.paid=o.cash.units) ∧
    z.paid/o.unitPrice * o.unitPrice=z.paid ∧
    (if z.paid=o.cash.units then 0
       else min (o.lot.units-z.taken) (ceiling o.rules.abandon (o.lot.units-z.paid/o.unitPrice)))=n :=
  supply_iff _ _ _ _

structure Remainder where
  supplied : Nat
  stillDue : Nat
  released : Nat
  surplus : Nat
  deriving Repr, DecidableEq

def bookSale (o : Order) (z : Totals) (qty : Nat) : Remainder :=
  ⟨z.taken,o.lot.units-z.taken-qty,qty,z.paid-((o.lot.units-qty)*o.unitPrice)⟩

def ceased (o : Order) (xs : Entries) (t : Moment) (h : Hold) : Option Remainder := do
  let before ← totals o xs h.delivery.time
  let n ← exitLimit o before h.delivery.time
  let z ← totals o xs t
  if distinctNotice xs t h && directed o.lot h.delivery t &&
      decide (0<h.amount ∧ h.amount≤n ∧ z.taken+h.amount≤o.lot.units) then
    some (bookSale o z h.amount)
  else none

theorem notice_iff (o xs t h w) :
    ceased o xs t h=some w ↔
    ∃ before, totals o xs h.delivery.time=some before ∧
      ∃ n, exitLimit o before h.delivery.time=some n ∧
        ∃ z, totals o xs t=some z ∧ distinctNotice xs t h=true ∧ directed o.lot h.delivery t=true ∧
          0<h.amount ∧ h.amount≤n ∧ z.taken+h.amount≤o.lot.units ∧ bookSale o z h.amount=w := by
  simp [ceased,bind,Option.bind_eq_some,and_assoc]

theorem irreversible (o xs t h w) (pass : ceased o xs t h=some w) :
    directed o.lot h.delivery t=true ∧ w.released=h.amount ∧ 0<w.released ∧
    w.supplied+w.stillDue+w.released=o.lot.units ∧
    (volume o.cash t xs=(o.lot.units-w.released)*o.unitPrice+w.surplus ∨ w.surplus=0) := by
  obtain ⟨_,_,_,_,z,r,_,d,pos,_,b,rfl⟩ := (notice_iff ..).mp pass
  have g := (received_iff ..).mpr ((totals_iff ..).mp r).2.2
  rw [g]
  exact ⟨d,rfl,pos,by simp [bookSale];omega,by simp only [bookSale];omega⟩

theorem frozen (o xs ys t u h x y)
    (a : ceased o xs t h=some x) (b : ceased o ys u h=some y) :
    x.released=y.released := (irreversible _ _ _ _ _ a).2.1.trans (irreversible _ _ _ _ _ b).2.1.symm

theorem ordinaryExit (o xs t h w z)
    (k : totals o xs h.delivery.time=some z)
    (ok : ceased o xs t h=some w) (law : o.rules.abandon={}) :
    w.released ≤ o.lot.units - z.paid/o.unitPrice := by
  obtain ⟨_,a,n,u,_,_,_,_,_,b,_,rfl⟩ := (notice_iff ..).mp ok
  cases a.symm.trans k
  have x := ((exit_iff ..).mp u).2.2.2.2.2
  simp only [bookSale]
  simp [law,ceiling] at x
  split at x <;> omega

namespace Trials
def renounce (o : Order) (xs : Entries) (n : Nat) :=
  ceased o xs cut (stand n)

theorem supplier :
    exitLimit pre ⟨0,40⟩ cut=some 60 ∧
    renounce pre (record 0 40) 60=some ⟨0,40,60,0⟩ ∧
    renounce pre afterCash 60=some ⟨10,30,60,0⟩ ∧
    renounce pre (record 0 40) 61=none ∧
    renounce waitCash (record 0 40) 60=none ∧
    renounce (sale 100 2 .advance) (record 0 41) 60=none ∧
    renounce {pre with rules:={abandon:={mandatory:=some 20}}} (record 0 40) 60=none ∧
    renounce {pre with rules:={suspend:={mandatory:=some 20}}} (record 0 40) 60=some ⟨0,40,60,0⟩ ∧
    ceased pre (record 0 40) cut (hold 60)=none ∧
    ceased pre (record 0 40) cut {stand 60 with delivery:={(stand 60).delivery with uid:=2}}=none ∧
    ceased pre (record 0 40) ⟨1,8⟩ (stand 60)=none ∧
    reserved pre laterCash cut .buyer (some (stand 60))=some 0 ∧
    renounce pre laterCash 60=some ⟨0,40,60,60⟩ := by decide

def trial (v : Barrier) (begins : Bool) (qty received : Nat) (o := pre) (hand := true) :=
  sue v o {offerStarts:=begins} (record 0 received) cut
    {pending:=some (sent (price 100) qty 3 ⟨2,1⟩),physicallyTransferred:=hand}
    (goodsClaim o 100) none

theorem separateStart :
    trial .handed false 100 0=some .early ∧ trial .handed false 99 1=some .pass ∧
    trial .handed true 100 0=some .pass ∧ trial .handed true 99 1=some .pass ∧
    trial .accepted true 100 0=some .early ∧ trial .accepted true 99 1=some .insufficient ∧
    trial .handed true 100 0 pre false=some .early ∧
    trial .tender true 100 0 pre false=some .pass ∧
    trial .tender false 100 0=some .early ∧ trial .tender true 100 0 waitCash=some .early ∧
    trial .tender true 99 1 waitCash=some .early ∧ totals pre [] cut=some ⟨0,0⟩ ∧
    demandLot pre (record 0 40 ++ [sent (price 100) 60 2 ⟨3,1⟩]) 40=some .pass := by decide
end Trials
end Dogma.Exchange.Batch
