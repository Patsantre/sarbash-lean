import Dogma.AgencyAddress
import Dogma.ForeignTender
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Agency.Other
open Actor Foreign
def target (r : Frame) :=
  {r with proposal:=asCreditor r.principal r.proposal}



def routedThreat (r : Frame) (h : Threat) :=
  {h with offer:=(target r).proposal}

def mapped (t : Tender) :=
  {t with frame:=target t.frame,
          threats:=(t.threats.filter (imminent t.frame)).map (routedThreat t.frame)}

theorem threat (t : Tender) :
    (mapped t).threats.any (imminent (mapped t).frame)=t.threats.any (imminent t.frame) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mapped,List.any_eq_true,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,⟨h,⟨a,b⟩,_⟩,_⟩
    exact ⟨h,a,b⟩
  · rintro ⟨h,a,b⟩
    refine ⟨_,⟨h,⟨a,b⟩,rfl⟩,(danger_iff ..).mpr ?_⟩
    obtain ⟨p,q,d,c,w,x,y,_⟩ := (danger_iff ..).mp b
    exact ⟨p,q,d,c,w,x,y,rfl⟩

theorem preserved (v t) :
    (mapped t).frame.assigned=t.frame.assigned ∧
    (mapped t).overdue=t.overdue ∧ (mapped t).frame.remote=t.frame.remote ∧
    (mapped t).frame.intact=t.frame.intact ∧ grounds v (mapped t)=grounds v t := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  unfold grounds
  rw [threat]
  rfl

theorem cause (v t a) : Cause v (mapped t) a ↔ Cause v t a := by
  rw [←grounds_iff,←grounds_iff,(preserved v t).2.2.2.2]

def gate (f : Recipient.File) (t : Tender) :=
  f.bond==t.frame.principal && address f t.frame.proposal &&
    t.frame.proposal.what.recipient != t.frame.principal.debtor && t.frame.intact

def Linked (f : Recipient.File) (t : Tender) :=
  f.bond=t.frame.principal ∧ Addressed f t.frame.proposal ∧
    t.frame.proposal.what.recipient ≠ t.frame.principal.debtor ∧ t.frame.intact=true

theorem gate_iff (f t) : gate f t=true ↔ Linked f t := by
  simp [gate,Linked,address_iff,and_assoc]

def duty (f : Recipient.File) (v : Reading) (t : Tender) :=
  if gate f t then some (must v (mapped t)) else none

theorem required (f v t) : duty f v t=some true ↔
    Linked f t ∧ Proper (mapped t) ∧ ∃ a,Cause v t a := by
  cases h : gate f t <;> simp [duty,←gate_iff,h,required_iff,cause]

theorem receipt (f t) (a : Linked f t) : Addressed f t.frame.asDebtor := by
  rcases a with ⟨_,⟨x,y,_,z,d⟩,u,_⟩
  exact ⟨x,y,Ne.symm u,z,d⟩

theorem credited (v f t got atTime) (a : Linked f t) (r : taken (mapped t) got=true) :
    got=true ∧ Outsider t.frame ∧
    Recipient.routed v f t.frame.asDebtor [] atTime =
      some (settle t.frame.principal.units
        (if t.frame.proposal.time.through atTime then t.frame.proposal.what.units else 0)) := by
  obtain ⟨p,q,x⟩ := (receipt_iff ..).mp r
  refine ⟨x,p,?_⟩
  have k : Qualifies f.bond (asCreditor f.bond t.frame.asDebtor) := by
    rw [a.1]
    exact q.1
  have e := route v f t.frame.asDebtor atTime (receipt f t a) k
  rw [a.1] at e
  exact e

end Dogma.Agency.Other
