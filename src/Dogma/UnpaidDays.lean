import Dogma.RateSelection




set_option autoImplicit false
namespace Dogma.Interest.Deferred

theorem unpaid {s m k z} (h : estimate s m .received=some (k,z)) (q : Nat)
    (a : s.delivery.time.day≤q) (b : q<k) :
    ∃ u, PricePeriod.principal (file s) q=some u ∧ 0<u := by
  obtain ⟨_,_,finishedAt,due⟩ := (calculated ..).mp h
  obtain ⟨_,ok⟩ := everyDay due q a (by simp [fromDay]; omega)
  rcases ok with ⟨zero,_⟩ | ⟨u,_,bal,pos,_⟩
  · have small := ((PricePeriod.finished ..).mp finishedAt).2.2.2 q a b
    obtain ⟨_,_,_,_,_,_,n,x,_,paid,applied,eq⟩ := (capital_iff ..).mp zero
    rw [(received_iff ..).mpr paid] at small
    have low : n < s.project.terms.price := small
    have total := applied.2.1
    change s.project.terms.price - x.capital=0 at eq
    unfold Components.Parts.total at total
    omega
  · exact ⟨u,bal,pos⟩

theorem positiveDaily {s k z} (h : run s .omitted=some (k,z)) (q : Nat)
    (a : s.delivery.time.day≤q) (b : q<k) :
    ∃ u, PricePeriod.principal (file s) q=some u ∧ 0<u ∧ ∃ x,
      s.table.filter (fun r =>
        r.kind==.refinancing && decide (r.since≤q ∧ q<r.before))=[x] ∧
      dayCharge (PricePeriod.principal (file s)) (forDay .omitted s.table) q=some (u*x.value) := by
  have est : estimate s .citation .received=some (k,z) := by
    unfold run at h
    split at h
    · exact h
    · contradiction
  obtain ⟨u,bal,pos⟩ := unpaid est q a b
  exact ⟨u,bal,pos,days h q u a b bal pos⟩

namespace Tests
def four := {full with payments:=[pay 3 15 1,pay 4 35 4,pay 5 30 5,pay 6 20 8]}
def gap4 := {four with table:=[{early with before:=4},late]}
def gap7 := {four with table:=[early,{late with before:=7}]}

theorem intervals :
    run four .omitted=some (8,425) ∧ estimate four .citation .overdue=some (8,120) ∧
    run gap4 .omitted=none ∧ estimate gap4 .citation .overdue=some (8,120) ∧
    run gap7 .omitted=none ∧ estimate gap7 .citation .overdue=none ∧
    run (edit {four with table:=[]} signed) (.stated 3)=some (8,1095) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Interest.Deferred
