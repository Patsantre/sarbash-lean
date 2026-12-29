import Dogma.RefusedDeposit
import Dogma.DepositDirections


set_option autoImplicit false
namespace Dogma.Deposit.Price

def possible (r : Route) (d : Contribution) (xs : Tape) (t : Moment) (k : Payee) :=
  hear r (some d) xs t==some (.lodged .held) &&
    Directions.available (file r d) d xs t k

theorem request (r d xs t k) : possible r d xs t k=true ↔
    hear r (some d) xs t=some (.lodged .held) ∧
    Directions.available (file r d) d xs t k=true := by simp [possible]

theorem consistent (r p xs t s) (h : hear r p xs t=some (.lodged s)) :
    ∀ e ∈ part xs t, e.what.move=.clear → ∀ v, r.ends=some v → v=e.time := by
  obtain ⟨_,_,_,_,_,a,_⟩ := (depositedAt ..).mp h
  exact ((sameEnd_iff ..).mp a).1

theorem once (r p xs t s) (h : hear r p xs t=some (.lodged s)) :
    ∀ e ∈ part xs t, ∀ b ∈ part xs t, e.what.move=.clear → b.what.move=.clear → e=b := by
  obtain ⟨_,_,_,_,_,a,_⟩ := (depositedAt ..).mp h
  exact ((sameEnd_iff ..).mp a).2

theorem whenSeller (r d xs t) (ok : possible r d xs t .seller=true) :
    ∃ e ∈ part xs t, e.what.move=.clear ∧
      ∀ v, r.ends=some v → v=e.time ∧ v.through t=true := by
  obtain ⟨h,z⟩ := (request ..).mp ok
  have no : compulsory (file r d)=false := by simp [compulsory,file,Option.any]
  obtain ⟨_,_,_,e,m,u,b⟩ := (Directions.creditor _ _ _ _ no).mp z
  have mem := (part_iff ..).mpr (And.intro m u)
  refine ⟨e,mem,b,?_⟩
  intro v k
  have eq := consistent _ _ _ _ _ h e mem b v k
  exact ⟨eq,eq.symm ▸ u⟩

theorem disbursed (r p xs t) (h : hear r p xs t=some (.lodged (.out .seller))) :
    ∃ e ∈ part xs t, ∃ a ∈ part xs t, a.what.move=.clear ∧
      a.time.earlier e.time=true ∧ (∀ v, r.ends=some v → v=a.time) ∧
      ∃ o n, e.what.move=.paid .seller o n := by
  obtain ⟨_,d,_,_,_,_,_,_,w⟩ := (depositedAt ..).mp h
  obtain ⟨e,paid,⟨o,n,pay⟩,ok⟩ := w
  have em : e ∈ part xs t := (List.mem_filter.mp
    (show e ∈ payments (part xs t) by simp [paid])).1
  have no : compulsory (file r d)=false := by simp [compulsory,file,Option.any]
  simp only [authorizes,pay,Bool.and_eq_true,after_clear _ _ no] at ok
  obtain ⟨⟨a,m,c⟩,_⟩ := ok
  obtain ⟨am,early⟩ := List.mem_filter.mp m
  exact ⟨e,em,a,am,c,early,consistent _ _ _ _ _ h a am c,o,n,pay⟩
end Dogma.Deposit.Price
