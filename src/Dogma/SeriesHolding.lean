import Dogma.SeriesChoice
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Repeat.Common.Series.Dates
open Life Life.Ledger Revision Integrated



def agrees (f : File) (a b : Series.Entry) :=
  let x := a.history
  let y := b.history
  origin a==origin b && x.e.obligation==y.e.obligation && x.e.second==y.e.second &&
    x.e.claim.limit==y.e.claim.limit && a.row.facts==b.row.facts && a.row.rights==b.row.rights &&
    ((picked f a).isNone || picked f a==picked f b) &&
    decide (x.cash.fromCreditor≤y.cash.fromCreditor ∧ x.cash.fromDebtor≤y.cash.fromDebtor ∧
      x.returned≤y.returned) &&
    x.actual.payments.all fun m => decide (m ∈ y.actual.payments)

def Extends (f : File) (a b : Series.Entry) :=
  let x := a.history
  let y := b.history
  origin a=origin b ∧ x.e.obligation=y.e.obligation ∧ x.e.second=y.e.second ∧
    x.e.claim.limit=y.e.claim.limit ∧ a.row.facts=b.row.facts ∧ a.row.rights=b.row.rights ∧
    (∀ p, picked f a=some p → picked f b=some p) ∧
    x.cash.fromCreditor≤y.cash.fromCreditor ∧ x.cash.fromDebtor≤y.cash.fromDebtor ∧
    x.returned≤y.returned ∧ ∀ m ∈ x.actual.payments, m ∈ y.actual.payments

theorem agrees_iff (f a b) : agrees f a b=true ↔ Extends f a b := by
  have same (v w : Option Path) :
      (v.isNone || v==w)=true ↔ ∀ p, v=some p → w=some p := by
    cases v with
    | none => simp
    | some t => simp only [Option.isNone,Bool.false_or,beq_iff_eq,Option.some.injEq]; exact ⟨fun h _ e => by cases e; exact h.symm,fun h => (h _ rfl).symm⟩
  simp only [agrees,Extends,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    same,and_assoc]

def carries (f : File) (u v : Version) :=
  u.course.all fun a => v.course.any (agrees f a)

theorem carries_iff (f u v) :
    carries f u v=true ↔ ∀ a ∈ u.course, ∃ b ∈ v.course, Extends f a b := by
  simp [carries,List.all_eq_true,List.any_eq_true,agrees_iff]

theorem choice (f : File) (u v : Version) (ok : carries f u v=true)
    (a : Series.Entry) (mem : a ∈ u.course) (p : Path) (old : picked f a=some p) :
    ∃ b ∈ v.course, origin a=origin b ∧ picked f b=some p ∧
      a.history.cash.fromCreditor≤b.history.cash.fromCreditor ∧
      a.history.cash.fromDebtor≤b.history.cash.fromDebtor ∧
      a.history.returned≤b.history.returned ∧
      ∀ m ∈ a.history.actual.payments, m ∈ b.history.actual.payments := by
  obtain ⟨b,h,k,_,_,_,_,_,j,g⟩ := (carries_iff ..).mp ok _ mem
  exact ⟨b,h,k,j _ old,g⟩

theorem fitsLater (f : File) (u v : Version) (ok : carries f u v=true)
    (hu : u.available=joint f u.course) (hv : v.available=joint f v.course)
    (non : u.course≠[]) (p : Path) (k : p ∈ v.available) : p ∈ u.available := by
  rw [hu,joint_iff]
  rw [hv,joint_iff] at k
  refine ⟨non,?_⟩
  intro a mem
  obtain ⟨b,j,_,_,_,_,_,rights,e,_⟩ := (carries_iff ..).mp ok _ mem
  obtain ⟨g,h⟩ := k.2 b j
  exact ⟨fun q y => g q (e q y),by rw [rights]; exact h⟩

end Dogma.Repeat.Common.Series.Dates
