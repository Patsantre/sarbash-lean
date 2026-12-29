import Dogma.AgencyAddress
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Agency
open Recipient Instalments
open Instalments.Risk (Review Denial)

def addressedEvent (b : Bond) (e : Quality.Event) :=
  {e with act:=asCreditor b e.act}



def part (f : File) (p : Policy) (e : Quality.Event) (t : Moment) (xs : List (Item Denial)) :=
  if address f e.act then Risk.check p f.bond (addressedEvent f.bond e) t xs else none

theorem reviewed (f p e t xs z) : part f p e t xs=some z ↔
    Addressed f e.act ∧ Risk.check p f.bond (addressedEvent f.bond e) t xs=some z := by
  rw [←address_iff]
  unfold part
  split <;> simp_all

theorem condition (f p e t xs z) (h : part f p e t xs=some z) :
    z.required=true ↔
      (∃ k∈p.provisions, (p.sources=.citation ∨ k.basis≠.act) ∧ Matches e.act k) ∨
      (p.threshold=.strengthen ∧ p.inconvenience=false) := by
  obtain ⟨_,u,_,_,_,rfl⟩ := (Risk.linked ..).mp ((reviewed ..).mp h).2
  simp only [Risk.data,beq_iff_eq,required_iff,u,true_and]
  simp [Policy.forDebt,List.mem_filter,and_assoc,Matches,addressedEvent,asCreditor]

theorem denial (f p e t xs z) (h : part f p e t xs=some z) (v : p.threshold=.ordinary) :
    z.creditorUsedRight=true ↔
    (e.received=false ∧ ∃ x∈xs, x.uid≠e.act.uid ∧ x.deal=f.bond.deal ∧
      x.what.proposal=e.act.uid ∧ x.what.creditor=f.bond.creditor ∧
      x.what.toWhom=f.bond.debtor ∧ e.act.time.earlier x.time=true ∧ x.time.through t=true) ∧
    ¬∃ k∈p.provisions, (p.sources=.citation ∨ k.basis≠.act) ∧ Matches e.act k := by
  rw [(Risk.manifest _ _ _ _ _ _ ((reviewed ..).mp h).2 v).1,Risk.denies]
  rfl

theorem payment (v f p e t xs z) (h : part f p e t xs=some z) :
    (e.received=false → z.remaining=f.bond.units) ∧
    (e.received=true →
      z.remaining=f.bond.units-e.act.what.units ∧
      routed v f e.act [] t=some (settle f.bond.units e.act.what.units)) := by
  obtain ⟨a,c⟩ := (reviewed ..).mp h
  have d := (Risk.linked ..).mp c
  have r := Risk.remaining _ _ _ _ _ _ c
  change z.remaining=(if e.received then f.bond.units-e.act.what.units else f.bond.units) at r
  have seen : e.act.time.through t=true := d.2.2.1
  constructor
  · intro no; simpa [no] using r
  · intro yes
    exact ⟨by simpa [yes] using r,by simpa [seen] using route v f e.act t a d.2.1.1⟩

end Dogma.Agency
