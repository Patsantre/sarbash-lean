import Dogma.ImpedimentTrials
set_option autoImplicit false
namespace Dogma.Impediment.OffsetPrice

open Price



structure Figures where
  kept : Nat
  beforePrice : Nat
  deriving Repr, DecidableEq

def available (a : Sale) (e : Loss) (t : Moment) (x : Risk) (z : Redress.Loss) :=
  if applies a e t && x.faultByCreditor && !x.debtor &&
    z.id != a.counter.key && a.counter.object == .money z.currency then
    (damages a.owed e t x .creditor z a.paid).map fun n =>
      Figures.mk (barred .specificFault a e t x) n
  else none

theorem available_iff (a e t x z b) : available a e t x z=some b ↔
    Domain a e t ∧ x.faultByCreditor=true ∧ x.debtor=false ∧
    z.id≠a.counter.key ∧ a.counter.object=.money z.currency ∧
    damages a.owed e t x .creditor z a.paid=some b.beforePrice ∧
    b.kept=(receipts a e).credited := by
  obtain ⟨retained,price⟩ := b
  rw [←domain]
  unfold available
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true,show (!x.debtor)=true ↔ x.debtor=false from by cases x.debtor <;> decide,bne_iff_ne,beq_iff_eq,and_assoc] at h
  · simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,barred,eq_comm (a:=retained) (b:=(receipts a e).credited)]
  · exact iff_of_false (by intro u;cases u)
      (fun u => h ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1⟩)

def grant (b : Figures) (loss common : Nat) :=
  if common≤min b.kept loss then some (b.beforePrice-common) else none

def award (a e t x z common) :=
  (available a e t x z).bind fun b => grant b z.units common

def uncertain (a e t x z) :=
  (available a e t x z).map fun b => (b.beforePrice-min b.kept z.units,b.beforePrice)

theorem award_iff (a e t x z common n) : award a e t x z common=some n ↔
    ∃ b, available a e t x z=some b ∧ common≤b.kept ∧ common≤z.units ∧
      n=b.beforePrice-common := by
  simp only [award,Option.bind_eq_some,grant,Nat.le_min]
  constructor
  · rintro ⟨b,h,k⟩;split at k
    · rename_i m;cases k;exact ⟨b,h,m.1,m.2,rfl⟩
    · cases k
  · rintro ⟨b,h,j,k,rfl⟩;exact ⟨b,h,if_pos ⟨j,k⟩⟩

theorem interval (a e t x z n) :
    (∃ common, award a e t x z common=some n) ↔
      ∃ l u, uncertain a e t x z=some (l,u) ∧ l ≤ n ∧ n ≤ u := by
  cases h : available a e t x z with
  | none => simp [award_iff,uncertain,h]
  | some b =>
    simp only [award_iff,uncertain,h,Option.some.injEq,Option.map,Prod.mk.injEq]
    constructor
    · rintro ⟨c,w,rfl,k,m,rfl⟩
      exact ⟨_,_,⟨rfl,rfl⟩,by omega,by omega⟩
    · rintro ⟨l,u,⟨rfl,rfl⟩,k,m⟩
      exact ⟨b.beforePrice-n,b,rfl,by omega,by omega,by omega⟩

theorem noDouble (a e t x z common n) (ok : award a e t x z common=some n) :
    common ≤ barred .specificFault a e t x ∧
    ∃ k, Received (Redress.newDuty (incident e .creditor) z) t
      (a.paid.filter fun u => z.atTime.through u.time) k ∧
        n=uncovered z.units (receipts a e).credited common k ∧
        n+min z.units (common+k)=z.units := by
  obtain ⟨b,w,c,_,rfl⟩ := (award_iff ..).mp ok
  obtain ⟨d,f,_,_,_,v,m⟩ := (available_iff ..).mp w
  rw [m] at c
  have g := (domain ..).mpr d
  obtain ⟨y,⟨_,_,_,rfl⟩,_,k,p,l⟩ := (Impediment.exact ..).mp v
  change z.units-k=b.beforePrice at l
  refine ⟨by simp [barred,g,f,c],k,p,?_,?_⟩
  · simp only [uncovered];omega
  · omega

namespace Tests
open Trials
def one (p r : Nat) : Sale :=
  {deal p with paid:=[cash p,{instalment with what:={instalment.what with units:=r}}]}
def harm := {out with units:=18}
theorem unified :
    uncertain (one 12 5) lost t buyer harm=some (1,13) ∧
    award (one 12 5) lost t buyer harm 12=some 1 ∧
    award (one 12 5) lost t buyer harm 0=some 13 ∧
    award (one 12 5) lost t buyer harm 7=some 6 ∧
    award (one 12 5) lost t buyer harm 13=none ∧
    award (one 120006 5) lost t buyer harm 18=some 0 ∧
    award (one 120006 5) lost t buyer harm 19=none ∧
    award (one 12 5) lost t seller harm 0=none ∧
    award (one 12 5) lost t buyer {harm with units:=0} 0=none ∧
    award (one 12 5) lost t buyer {harm with id:=8} 0=none ∧
    award (one 12 5) lost t buyer {harm with currency:=2} 0=none ∧
    award {one 12 5 with paid:=[cash 12,instalment,instalment]} lost t buyer harm 0=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Impediment.OffsetPrice
