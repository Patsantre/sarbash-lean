import Dogma.GainMoved
import Dogma.Defects
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.One.GainReturn.Movement
open Priority

structure Return where
  accepted : List (Item Delivery)
  offer : Item Delivery
  search : Inquiry := gap
  exceptions : Exceptions := {}

def file (p : Pair) (k : Option Nat) (x : Return) : File :=
  ⟨entry p k,x.accepted,x.offer,x.search,x.exceptions⟩

def assessed (p : Pair) (k : Option Nat) (x : Return) :=
  if sound p then some (answer (file p k x)) else none

theorem fromPayment (p k x b a d) :
    assessed p k x=some (.examined b a d) ↔
      Actual p ∧ ∃ l n, k=some l ∧ 0<n ∧ l+n=decrease p ∧ b=returned p n ∧
      Proper (file p k x) b ∧ Subsidiary .gain x.search ∧
      (∃ v, Received b x.offer.time x.accepted v ∧ Balances b.units v a) ∧
      partialRefusal a.openAmount x.offer.what.units x.exceptions=d := by
  rw [assessed,Defects.if_result,actual,Option.some.injEq,examined_iff]
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨⟨⟨l,w,m⟩,r,s,v⟩,u⟩
    change k=some l at w
    subst k
    obtain ⟨n,j,e,t⟩ := (full p l b h).mp ((Gain.recover_iff ..).mpr m)
    exact ⟨l,n,rfl,j,e,t,r,s,v,u⟩
  rintro ⟨l,n,rfl,j,e,t,r,s,v,u⟩
  have q := (full p l b h).mpr ⟨n,j,e,t⟩
  exact ⟨⟨⟨l,rfl,(Gain.recover_iff ..).mp q⟩,r,s,v⟩,u⟩

inductive Decision where
  | entriesDisagree | conflictingEvidence | differentCase
  | reply (r : Reply)
  deriving DecidableEq,Repr

def investigate (p : Pair) (j : Inventory) (x : Return) :=
  if !sound p then Decision.entriesDisagree
  else if j.complete=.conflict then .conflictingEvidence
  else if j.date≠p.debit.wire.time ∨ j.complete≠.yes then .reply .missingBasis
  else if noneOwed p j then .reply (answer (file p (some 0) x))
  else .differentCase

theorem diagnosis (p j x b a v) :
    investigate p j x=.reply (.examined b a v) ↔
    Absent p j ∧ assessed p (some 0) x=some (.examined b a v) := by
  by_cases g : j.date=p.debit.wire.time
  · cases k : j.complete <;> cases h : sound p <;>
      simp [investigate,k,h,g,assessed,←absence,noneOwed]
    cases y : j.rights.any (adverse p) <;> simp [y]
  cases k : j.complete <;> cases h : sound p <;> simp [investigate,k,h,g,assessed,Absent]

theorem receipt (p j x b a v) (h : investigate p j x=.reply (.examined b a v)) :
    Actual p ∧ Absent p j ∧ b=returned p (decrease p) ∧
    ∃ n, Received b x.offer.time x.accepted n ∧
      a.credited+a.extra=n ∧ a.credited+a.openAmount=decrease p ∧
      a.credited+a.openAmount=increase p := by
  obtain ⟨z,k⟩ := (diagnosis ..).mp h
  obtain ⟨g,l,n,w,_,pays,q,_,_,⟨m,pay,bal⟩,_⟩ := (fromPayment ..).mp k
  cases Option.some.inj w
  simp at pays
  subst n
  obtain ⟨d,e,_⟩ := bal
  rw [q] at d
  change a.credited+a.openAmount=decrease p at d
  exact ⟨g,z,q,m,pay,e,d,d.trans (mirrored p g).2.2.1⟩

end Dogma.One.GainReturn.Movement
