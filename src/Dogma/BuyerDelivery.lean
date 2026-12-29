import Dogma.BuyerDeadline
import Dogma.Quality
import Dogma.ElectionClock




set_option autoImplicit false
namespace Dogma.Alternative.Buyer.Receipt

def product := owes bake original

def linked (e : Quality.Event) (f : File) (xs : List Event) (t : Moment) :=
  product.direct e.act && e.received && e.act.what.units==product.units &&
  e.act.time==remedies.fromTime && e.act.time.through t &&
  xs.all coherent && EventKeys.distinct (xs.map Item.uid) &&
  xs.all (fun x => x.uid != e.act.uid) &&
  (Clock.timeline .reached t xs).all (fun x => x.time != e.act.time) &&
  f.invoices.all (fun b => b.uid != e.act.uid && b.time != e.act.time) &&
  EventKeys.disjoint xs f.invoices

def Same (e : Quality.Event) (f : File) (xs : List Event) (t : Moment) :=
  Qualifies product e.act ∧ e.received=true ∧ e.act.what.units=product.units ∧
  e.act.time=remedies.fromTime ∧ e.act.time.through t=true ∧
  (∀ x ∈ xs, coherent x=true) ∧ EventKeys.Unique (xs.map Item.uid) ∧
  (∀ x ∈ xs, x.uid≠e.act.uid) ∧
  (∀ x ∈ Clock.timeline .reached t xs, x.time≠e.act.time) ∧
  (∀ b ∈ f.invoices, b.uid≠e.act.uid ∧ b.time≠e.act.time) ∧
  (∀ x ∈ xs, ∀ b ∈ f.invoices, x.uid≠b.uid)

theorem linked_iff (e f xs t) : linked e f xs t=true ↔ Same e f xs t := by
  simp [linked,Same,direct_iff,List.all_eq_true,EventKeys.distinct_iff,EventKeys.disjoint_iff,and_assoc]



def options (e : Quality.Event) (defect : Evidence) (f : File) (xs : List Event) (t : Moment) :
    Option (List (Bool × Option Action)) :=
  if linked e f xs t then
    some (defect.options.map fun bad =>
      (bad,if bad then choose f .defective (Clock.timeline .reached t xs) t else none))
  else none

theorem projected (e defect f xs t bad z) :
    (∃ os, options e defect f xs t=some os ∧ (bad,z)∈os) ↔
      Same e f xs t ∧ defect.allows bad=true ∧
      (if bad then choose f .defective (Clock.timeline .reached t xs) t else none)=z := by
  unfold options
  rw [← linked_iff]
  cases linked e f xs t <;> simp [List.mem_map,Evidence.option_iff,and_assoc]
  constructor
  · rintro ⟨a,h,rfl,g⟩; exact ⟨h,g⟩
  · rintro ⟨h,g⟩; exact ⟨bad,h,rfl,g⟩

theorem buyer (e defect f xs t z) (h : z≠.undecided) :
    (∃ os, options e defect f xs t=some os ∧ (true,some z)∈os) ↔
      let ys := Clock.timeline .reached t xs
      Same e f xs t ∧ defect.allows true=true ∧ Trace.Admissible f.invoices ∧
      (∀ x ∈ ys, ∀ b ∈ f.invoices, x.uid≠b.uid) ∧
      ∃ x, Well remedies t ys ∧ Decisive {} remedies t ys x ∧
        x.what.actor=remedies.k ∧ response f x.what.act x.time t=some z := by
  simp only [projected,if_true,remedy_iff _ _ _ _ h]

end Dogma.Alternative.Buyer.Receipt
