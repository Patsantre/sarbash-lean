import Dogma.Recipient
import Dogma.PartRisk
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Agency
open Recipient




def present (b : Bond) (e : Item Delivery) (m : Mandate) :=
  m.who==e.what.recipient && m.byWhom==b.creditor && m.which==b.key &&
    m.deal==b.deal && m.capacity.onDate e.time==.valid

def address (f : File) (e : Item Delivery) :=
  e.deal==f.bond.deal && e.what.forKey==f.bond.key &&
    e.what.giver != e.what.recipient && f.bond.creditor != f.bond.debtor &&
    (e.what.recipient==f.bond.creditor || f.mandates.any (present f.bond e))

def Addressed (f : File) (e : Item Delivery) :=
  e.deal=f.bond.deal ∧ e.what.forKey=f.bond.key ∧ e.what.giver≠e.what.recipient ∧
    f.bond.creditor≠f.bond.debtor ∧
    (e.what.recipient=f.bond.creditor ∨ ∃ m∈f.mandates,m.who=e.what.recipient ∧
      m.byWhom=f.bond.creditor ∧ m.which=f.bond.key ∧ m.deal=f.bond.deal ∧
      m.capacity.onDate e.time=.valid)

theorem address_iff (f e) : address f e=true ↔ Addressed f e := by
  simp [address,Addressed,List.any_eq_true,present,and_assoc]

theorem receivedAt (v f e) (a : Addressed f e) : atSource v f e=true := by
  apply (source_iff ..).mpr
  rcases a.2.2.2.2 with h|⟨m,u,i,j,k,d,y⟩
  · exact .inl h
  · exact .inr (.inl ⟨m,u,i,j,k,d,.inl y⟩)



def asCreditor (b : Bond) (e : Item Delivery) :=
  {e with what:={e.what with recipient:=b.creditor}}

theorem intact (b e) :
    (asCreditor b e).uid=e.uid ∧ (asCreditor b e).deal=e.deal ∧ (asCreditor b e).time=e.time ∧
    (asCreditor b e).what.forKey=e.what.forKey ∧ (asCreditor b e).what.giver=e.what.giver ∧
    (asCreditor b e).what.object=e.what.object ∧ (asCreditor b e).what.units=e.what.units :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem direct (f e) :
    (towards f e).direct e=f.bond.direct (asCreditor f.bond e) := by
  simp [Bond.direct,towards,asCreditor]

theorem route (v f e t) (a : Addressed f e) (p : Qualifies f.bond (asCreditor f.bond e)) :
    routed v f e [] t=some (settle f.bond.units (if e.time.through t then e.what.units else 0)) := by
  cases h : e.time.through t <;>
    simp [routed,direct,(direct_iff ..).mpr p,Trace.ordered,flow,h,receivedAt v _ _ a]



def recognized (v : Reading) (f : File) (e : Item Delivery) :=
  e.what.giver != e.what.recipient && (towards f e).direct e && atSource v f e

theorem recognized_iff (v f e) : recognized v f e=true ↔
    e.what.giver≠e.what.recipient ∧ Qualifies f.bond (asCreditor f.bond e) ∧ Protected v f e := by
  simp [recognized,direct,direct_iff,source_iff,and_assoc]

theorem routedPayment (v f e t) (a : recognized v f e=true) :
    routed v f e [] t=some (settle f.bond.units (if e.time.through t then e.what.units else 0)) := by
  obtain ⟨_,p,u⟩ := (recognized_iff ..).mp a
  cases h : e.time.through t <;>
    simp [routed,direct,(direct_iff ..).mpr p,Trace.ordered,flow,h,(source_iff ..).mpr u]

end Dogma.Agency
