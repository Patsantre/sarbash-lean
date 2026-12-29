import Dogma.ReplaceValue



set_option autoImplicit false
namespace Dogma.Injury.Replace.Units
structure File where
  original : Contract
  records : List (Item Delivery)
  cut : Moment
  seen : Moment
  deriving Repr, DecidableEq

def credit (f : File) := volume f.original.duty f.original.stopped f.records

def admissible (f : File) :=
  f.original.venue.claim==f.original.duty && Trace.ordered f.records &&
    f.records.all (fun p => !f.original.duty.direct p || f.original.venue.born.through p.time) &&
    decide (credit f<f.original.duty.units)

def rest (f : File) : Contract :=
  let c := f.original
  let d := {c.duty with units:=c.duty.units-credit f}
  {c with duty:=d,venue:={c.venue with claim:=d}}

def select (f : File) (r : Request) (d : Access) (qs : List Spot) (a : Option Elsewhere) :=
  if admissible f then run r (rest f) f.cut f.seen d qs a else []

theorem selected (f r d qs a z) : z ∈ select f r d qs a ↔
    f.original.venue.claim=f.original.duty ∧ Trace.Admissible f.records ∧
    (∀ p ∈ f.records, Qualifies f.original.duty p → f.original.venue.born.through p.time=true) ∧
    credit f<f.original.duty.units ∧ justified r (rest f) f.cut f.seen d qs a z := by
  have h (p : Item Delivery) :
      (!f.original.duty.direct p || f.original.venue.born.through p.time)=true ↔
        (Qualifies f.original.duty p → f.original.venue.born.through p.time=true) := by
    rw [← direct_iff]
    cases f.original.duty.direct p <;> simp
  simp only [select,Price.on,admissible,Bool.and_eq_true,beq_iff_eq,
    Trace.ordered_iff,List.all_eq_true,h,decide_eq_true_eq,run_iff,and_assoc]

theorem whole (f r d qs a z) (ok : z ∈ select f r d qs a) :
    ∃ n, Received f.original.duty f.original.stopped f.records n ∧
      n<f.original.duty.units ∧ n+z.replaced+z.indexed+z.uncovered=f.original.duty.units ∧
      target (rest f)=target f.original := by
  obtain ⟨_,_,_,lt,h⟩ := (selected ..).mp ok
  have u := noDuplicate _ _ _ _ _ _ _ _ ((run_iff ..).mpr h)
  change z.replaced+z.indexed+z.uncovered=f.original.duty.units-credit f at u
  exact ⟨credit f,(received_iff ..).mp rfl,lt,by omega,rfl⟩

theorem noMore (f r d qs a z) (ok : z ∈ select f r (.agreed d) qs a) :
    credit f+d.qty≤f.original.duty.units ∧ z.replaced=d.qty := by
  obtain ⟨_,_,_,lt,_,_,q,p,i,k⟩ := (selected ..).mp ok
  rcases (covers ..).mp i with ⟨no,_⟩|⟨w,e,_,_,b,g,_⟩
  · contradiction
  cases e
  obtain ⟨_,_,_,_,_,_,_,m,_⟩ := (concrete ..).mp b
  change d.qty≤f.original.duty.units-credit f at m
  refine ⟨by omega,?_⟩
  rcases k with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact g

theorem noInference (f r qs a) : select f r .uncertain qs a=[] := by
  simp [select,run,isolated]
end Dogma.Injury.Replace.Units
