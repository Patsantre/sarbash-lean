import Dogma.CompleteRestraint
set_option autoImplicit false
namespace Dogma.Fulfilment




structure Piece where
  event : Quality.Event
  soundQuality : Evidence

structure Positive where
  terms : Quality.Order
  allowParts : Bool
  complete : Bool
  events : List Piece

def entries (p : Positive) (t : Moment) :=
  p.events.filter (fun x => x.event.act.time.through t)

def delivered (p : Positive) (t : Moment) :=
  (entries p t).filter (fun x => x.event.received)

def paper (x : Piece) := x.event.act

def unitOrder (o : Quality.Order) (x : Piece) :=
  {o with claim:={o.claim with units:=x.event.act.what.units}}

def good (v : Standard.Reading) (o : Quality.Order) (x : Piece) :=
  (Quality.inspect v (unitOrder o x) x.event).finished && x.soundQuality == .yes

def Good (v : Standard.Reading) (o : Quality.Order) (x : Piece) :=
  Qualifies o.claim x.event.act ∧ x.event.act.time.through o.due=true ∧
    Standard.Allowed v o.atPlace x.event.place ∧ x.event.received=true ∧ x.soundQuality=.yes

theorem good_iff (v o x) : good v o x=true ↔ Good v o x := by
  have e : Qualifies (unitOrder o x).claim x.event.act ↔ Qualifies o.claim x.event.act := by
    simp [unitOrder,Qualifies,Owes]
  simp [good,Good,Quality.complete_iff,Quality.Exact,e,unitOrder,Owes,Qualifies,
    Moment.through_iff,and_assoc]

def performance (v : Standard.Reading) (p : Positive) (t : Moment) :=
  let xs := delivered p t
  let b := p.terms.claim
  b.debtor != b.creditor && b.conduct == .doAct && decide (0<b.units) && p.complete &&
  Trace.ordered ((entries p t).map paper) &&
  (p.allowParts || xs.length==1) && xs.all (good v p.terms) &&
  volume b t (xs.map paper) == b.units

def Proper (v : Standard.Reading) (p : Positive) (t : Moment) :=
  let b := p.terms.claim
  b.debtor≠b.creditor ∧ b.conduct=.doAct ∧ 0<b.units ∧ p.complete=true ∧
  Trace.Admissible ((entries p t).map paper) ∧
  (p.allowParts=true ∨ (delivered p t).length=1) ∧
  (∀ x∈delivered p t, Good v p.terms x) ∧
  Received b t ((delivered p t).map paper) b.units

theorem proper_iff (v p t) : performance v p t=true ↔ Proper v p t := by
  simp [performance,Proper,Trace.ordered_iff,List.all_eq_true,good_iff,received_iff,and_assoc]

theorem covered {v p t} (h : performance v p t=true) :
    let b := p.terms.claim
    let es := (delivered p t).map paper
    balance b t es=⟨b.units,0,0⟩ ∧
    (∀ x∈delivered p t, x.event.received=true ∧ x.event.act.time.through t=true) ∧
    es≠[] := by
  obtain ⟨_,_,n,_,_,_,_,k⟩ := (proper_iff ..).mp h
  have s := (received_iff ..).mpr k
  refine ⟨?_,?_,?_⟩
  · simp [balance,s,settle]
  · intro x m
    simp only [delivered,entries,List.mem_filter] at m
    exact ⟨m.2,m.1.2⟩
  · intro z
    rw [z,volume] at s
    omega

theorem distinct {v p t} (h : performance v p t=true) {x y}
    (m : x∈delivered p t) (n : y∈delivered p t) (e : x.event.act.uid=y.event.act.uid) :
    x.event.act=y.event.act := by
  obtain ⟨_,_,_,_,order,_⟩ := (proper_iff ..).mp h
  exact Trace.unique_id order
    (List.mem_map.mpr ⟨x,(List.mem_filter.mp m).1,rfl⟩)
    (List.mem_map.mpr ⟨y,(List.mem_filter.mp n).1,rfl⟩) e

end Dogma.Fulfilment
