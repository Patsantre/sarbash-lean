import Dogma.CededRider
set_option autoImplicit false
namespace Dogma.Cession.CededRecords.Rider

variable (f : File) (r : Riders) (v : Reading)

def supplied (a : Line) := f.log.any (usable f r v a)
def GivenHere (a : Line) := ∃ x ∈ f.log, Fits f r v a x

theorem given_iff (a) : supplied f r v a=true ↔ GivenHere f r v a := by
  simp only [supplied,GivenHere,List.any_eq_true,usable_iff]

def state (a : Line) :=
  if !required f a then Fate.outside
  else if supplied f r v a then .delivered
  else if closed f a then .pending else .unverified

theorem state_iff (a) :
    (state f r v a=.outside ↔ ¬Required f a) ∧
    (state f r v a=.delivered ↔ Required f a ∧ GivenHere f r v a) ∧
    (state f r v a=.pending ↔ Required f a ∧ ¬GivenHere f r v a ∧ Closed f a) ∧
    (state f r v a=.unverified ↔ Required f a ∧ ¬GivenHere f r v a ∧ ¬Closed f a) := by
  rw [←required_iff,←given_iff,←closed_iff]
  unfold state
  cases required f a <;> cases supplied f r v a <;> cases closed f a <;> decide

def timely (a : Line) (d : Moment) :=
  f.log.any (fun x => usable f r v a x && x.received.through d)
def Within (a : Line) (d : Moment) :=
  ∃ x ∈ f.log, Fits f r v a x ∧ x.received.through d=true

theorem onTime (a d) : timely f r v a d=true ↔ Within f r v a d := by
  simp only [timely,Within,List.any_eq_true,Bool.and_eq_true,usable_iff]

def elapsed (a : Line) (d : Moment) : Evidence :=
  if !f.lot.m.date.through d || !f.cut.through f.seen then .conflict
  else if !d.earlier f.cut then .unknown
  else if timely f r v a d then .no
  else if closed f a then .yes else .unknown

def Miss (a : Line) (d : Moment) :=
  f.lot.m.date.through d=true ∧ f.cut.through f.seen=true ∧ d.earlier f.cut=true ∧
  Closed f a ∧ ¬Within f r v a d

theorem elapsed_iff (a d) : elapsed f r v a d=.yes ↔ Miss f r v a d := by
  rw [Miss,←closed_iff,←onTime]
  unfold elapsed
  cases f.lot.m.date.through d <;> cases f.cut.through f.seen <;>
    cases d.earlier f.cut <;> cases timely f r v a d <;> cases closed f a <;> decide

structure Entry where
  item : Line
  status : Fate
  proof : List Arrival
  due : Option Moment
  missed : Option Evidence

def entry (a : Line) : Entry :=
  ⟨a,state f r v a,if required f a then f.log.filter (usable f r v a) else [],
    deadline f a,(deadline f a).map (elapsed f r v a)⟩

theorem receipts (a x) : x ∈ (entry f r v a).proof ↔
    Required f a ∧ x ∈ f.log ∧ Fits f r v a x := by
  unfold entry
  cases h : required f a <;> simp [←required_iff,h,List.mem_filter,usable_iff]

theorem breach (a) : (entry f r v a).missed=some .yes ↔
    ∃ d, Due f a d ∧ Miss f r v a d := by
  simp only [entry,←deadline_iff,←elapsed_iff]
  cases deadline f a <;> simp

theorem classicalReading (a) : (entry f r .preserve a).status=fate f a ∧
    (entry f r .preserve a).missed=late f a := by
  have h (d) : timely f r .preserve a d=inTime f a d := by
    apply Bool.eq_iff_iff.mpr
    simp only [inTime,timely,List.any_eq_true,handed_iff,Bool.and_eq_true,old,counts_iff,and_assoc]
  have u : usable f r .preserve a=counts f a := funext (old f r a)
  have t : elapsed f r .preserve a=lateAt f a := by
    funext d
    simp only [elapsed,lateAt,h]
  simp only [entry,state,supplied,u,fate,proved,late,t,and_self]

theorem safe (a) (ok : state f r .strict a=.delivered) : fate f a=.delivered := by
  obtain ⟨req,x,mem,h⟩ := ((state_iff f r .strict a).2.1.mp ok)
  exact (fate_iff f a).2.1.mpr ⟨req,x,mem,h.1⟩

end Dogma.Cession.CededRecords.Rider
