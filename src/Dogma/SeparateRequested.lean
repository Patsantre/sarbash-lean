import Dogma.SeparateIssue
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)

namespace Scope
open Only (Part Rule total)

variable {v : Reading} {i : Integrated.Request} {s : Packet} {q : Question}
    {f : Frame} {ys : List Rated} {u : Bases.Finding}



theorem share_iff (m : Published v i s q f ys u) (r : Rule) (p : Part) :
    (∃ n, decidePart r u.course p = .ordinary (.includePart n)) ↔
      Share q s ys u.course p := by
  have validY (y : Cell) (h : rows u.course p.origin = [y]) :
      Valid v s q (digest s.asOf ys) y := by
    have a : y ∈ rows u.course p.origin := by simp [h]
    obtain ⟨_,_,_,⟨_,_,_,j⟩,_⟩ := (criterion ..).mp m
    exact localValid _ _ _ _ _ j _ (List.mem_filter.mp a).1
  rw [locate]
  constructor
  · rintro ⟨y,h,z⟩
    obtain ⟨t,j,k,l,d,c,a,b,g,e⟩ := (local_iff ..).mp z
    obtain ⟨no,yes⟩ := (restitution (validY y h) ..).mp g
    have dup := yes
    obtain ⟨_,_,_,_,_,_,d0,c0,_⟩ := dup
    rw [← k] at d0
    rw [← l] at c0
    subst d; subst c
    exact ⟨t,j,y,a,b,h,no,yes,e⟩
  · rintro ⟨t,j,y,a,b,h,no,yes,e⟩
    have dup := yes
    obtain ⟨_,_,_,_,_,_,d0,c0,_⟩ := dup
    exact ⟨y,h,(local_iff ..).mpr ⟨t,j,d0,c0,_,_,a,b,
      (restitution (validY y h) ..).mpr ⟨no,yes⟩,e⟩⟩

def passes (r xs p) :=
  match decidePart r xs p with
  | .ordinary (.includePart _) => true
  | _ => false

def asOne (p : Part) (ps : List Part) := {p with amount:=total p.origin ps}
def joined (r xs) (ps : List Part) :=
  !ps.isEmpty && ps.all fun p => decide (0 < p.amount) && passes r xs (asOne p ps)

def Permitted (q s ys xs) (ps : List Part) :=
  ps ≠ [] ∧ ∀ p ∈ ps, 0 < p.amount ∧ Share q s ys xs (asOne p ps)

theorem allowed (m : Published v i s q f ys u) (r : Rule) (ps : List Part) :
    joined r u.course ps = true ↔ Permitted q s ys u.course ps := by
  have pass (p : Part) : passes r u.course p = true ↔ Share q s ys u.course p := by
    rw [← share_iff m r p,passes]
    cases decidePart r u.course p with
    | retained => simp
    | ordinary a => cases a <;> simp
  have empty : (!ps.isEmpty) = true ↔ ps ≠ [] := by cases ps <;> simp [List.isEmpty]
  simp only [joined,Permitted,Bool.and_eq_true,empty,List.all_eq_true,decide_eq_true_eq,pass]

theorem bound (m : Published v i s q f ys u) (r : Rule) (ps : List Part)
    (h : joined r u.course ps = true) (p : Part) (e : p ∈ ps) :
    ∃ y n, rows u.course p.origin = [y] ∧
      y.facts.noRetention = true ∧ y.history.pick q.plan.election = some .repeatRegress ∧
      Cause y.history.file q.plan.trigger y.history.e.claim.limit n ∧
      y.history.returned + total p.origin ps ≤ n := by
  obtain ⟨_,_,_,y,n,a,b,no,k,u'⟩ := ((allowed m r ps).mp h).2 p e
  obtain ⟨pick,_,_,_,_,cause,_,_,eq⟩ := k
  change total p.origin ps ≤ a at u'
  exact ⟨y,n,b,no,pick,cause,by rw [← eq];exact Nat.add_le_add_left u' _⟩

theorem readings (m : Published v i s q f ys u) (ps : List Part) :
    joined .exclusive u.course ps = joined .object u.course ps :=
  Bool.eq_iff_iff.mpr ((allowed m .exclusive ps).trans (allowed m .object ps).symm)
end Scope

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
