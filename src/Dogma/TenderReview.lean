import Dogma.TenderReviewHistory


set_option autoImplicit false
namespace Dogma.Cession.OwnDelivery.Tender.Later
open Mail Redress

def fileAt (f : File) (t : Moment) (raw : Cooperate.Receiver.File) (v : Option Estimate) :=
  (filing f t raw v,review f.initial f.box t f.trail)

def together (f : File) (t : Moment) (raw : Cooperate.Receiver.File) (v : Option Estimate) :=
  match fileAt f t raw v with
  | (some a,some z) => some (a,z)
  | _ => none

theorem both (f t raw v a z) : together f t raw v = some (a,z) ↔
    filing f t raw v = some a ∧ review f.initial f.box t f.trail = some z := by
  unfold together fileAt
  cases filing f t raw v <;> cases review f.initial f.box t f.trail <;> simp

theorem exactResult (f t raw v a z) : together f t raw v = some (a,z) ↔
    (∃ s, Facts f t s ∧ raw.issue = matter f s ∧
      Cooperate.Receiver.Linked raw (Defence.Failure.calendar s f.act) t ∧
      Matched f t ∧ Allowed f t ⟨raw.issue,Cooperate.Receiver.reply raw t⟩ v a) ∧
    Trace.Admissible (seen f.trail t) ∧ History f.box (beginAt f.initial) (seen f.trail t) z := by
  rw [both,filing_iff,Mail.checked]
  rfl

theorem refusal (f t raw v) : together f t raw v = none ↔
    filing f t raw v = none ∨ review f.initial f.box t f.trail = none := by
  unfold together fileAt
  cases filing f t raw v <;> cases review f.initial f.box t f.trail <;> simp

theorem oneHistory {f t raw v a z} (ok : together f t raw v = some (a,z)) :
    ∃ s ys, Facts f t s ∧ a.performance = some s.current.b ∧
    seen f.trail t = seen f.trail f.act.whenDue ++ ys ∧ History f.box s ys z ∧
    assigned z = assigned s ∧ paid z = paid s + cash ys ∧
    z.current.b.units + z.toHolder + z.toOthers = f.initial.b.units := by
  have live := ((both ..).mp ok).2
  obtain ⟨⟨s,h,_,_,_,a1,_⟩,_⟩ := (exactResult ..).mp ok
  obtain ⟨ys,e,b,c,d⟩ := continuation f _ _ _ z h.2.2.1 h.1 live
  obtain ⟨w,k⟩ := (Mail.checked ..).mp h.1
  exact ⟨s,ys,h,(a1 _).mpr ⟨h.2.2.1,w,s,k,rfl⟩,e,b,c,d,
    (no_duplicate _ _ _ _ _ live).1⟩

theorem noReuse {f t raw v a z} (ok : together f t raw v = some (a,z))
    (x y : Item Action) (hx : x ∈ f.trail) (hy : y ∈ f.trail)
    (tx : x.time.through t = true) (ty : y.time.through t = true) (num : x.uid = y.uid) :
    x = y := by
  exact Trace.unique_id ((exactResult ..).mp ok).2.1
    (List.mem_filter.mpr ⟨hx,tx⟩) (List.mem_filter.mpr ⟨hy,ty⟩) num

end Dogma.Cession.OwnDelivery.Tender.Later
