import Dogma.PledgeTrials
import Dogma.Mortal
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance
open Collateral


def covered (b : Case) := Volume.value b.claim b.payment.i.covers
def cap (b : Case) := min (covered b) (remaining b.payment)
def simple (b : Case) := min b.payment.primary.b.units (remaining b.payment)

theorem bounds (b z) (ok : titleOf b=some z) :
    z.successor.units=b.payment.paid.attributed ∧
    z.held+z.successor.units=b.payment.primary.b.units ∧
    z.successor.units≤cap b ∧ cap b≤simple b ∧
    (simple b=cap b ↔ simple b≤covered b) := by
  obtain ⟨within,_,law,eq⟩ := (Papers.convey_iff ..).mp ok
  have h := (title ..).mpr ⟨law,eq⟩
  obtain ⟨_,_,_,_,_,_,a,c,_⟩ := extent _ _ _ h
  have h1 : b.payment.paid.attributed≤covered b := (Papers.held _ _ _ within).1
  have h2 : covered b ≤ b.payment.primary.b.units := by
    rw [((Papers.bound_iff ..).mp within).2.2.1,←(Volume.whole _).1]
    exact Volume.boundary ..
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,l,_,_⟩ := law
  unfold cap simple
  omega

theorem qualified (b z) (ok : titleOf b=some z)
    (s : Rank.Estate) (live : s.passes=true) (accepted : s.accepted=true)
    (known : s.death.through b.cut=true) (r)
    (small : r≤Rank.possible s b.payment.paid.attributed) :
    Rank.dossier s b.cut b.payment.primary.b.units (cap b) b.payment.paid.attributed r=
      some (cap b,z.held,z.successor.units,
        Rank.possible s z.successor.units-r,z.successor.units-r) := by
  obtain ⟨p,d,u,v,_⟩ := bounds _ _ ok
  have lo : cap b ≤ b.payment.primary.b.units := Nat.le_trans v (Nat.min_le_left ..)
  have eq : b.payment.primary.b.units-b.payment.paid.attributed=z.held := by omega
  rw [p] at u ⊢
  simp [Rank.dossier,live,accepted,known,eq,small,Nat.min_eq_right lo,u]

structure Record where
  report : Mortal.Death
  nature : Mortal.Profile
  estate : Rank.Estate
  fromHeir : Nat
  deriving Repr, DecidableEq



def Ready (b : Case) (w : Record) :=
  w.report.happened=w.estate.death ∧
  Mortal.phase b.payment.primary.b w.nature .debtor w.report b.cut w.estate.passes=.estate ∧
  w.estate.accepted=true ∧ w.estate.heir≠b.payment.primary.b.debtor ∧
  w.estate.heir≠b.payment.primary.b.creditor ∧ w.estate.heir≠b.payment.i.surety ∧
  w.estate.spentElsewhere≤w.estate.inherited ∧
  w.fromHeir≤Rank.possible w.estate b.payment.paid.attributed ∧
  Mortal.permits w.nature .creditor .singular=true
instance (b w) : Decidable (Ready b w) := by unfold Ready;infer_instance

def assess (b : Case) (w : Record) :=
  (titleOf b).bind fun z =>
  if Ready b w then
    (Rank.dossier w.estate b.cut b.payment.primary.b.units (cap b)
      b.payment.paid.attributed w.fromHeir).map fun x =>
        (w.estate.heir,z.successor.creditor,
         w.estate.death.through z.date,z.date.through w.estate.death,x)
  else none

theorem ready_iff (b w) : Ready b w ↔
    w.report.happened=w.estate.death ∧ b.payment.primary.b.debtor=w.report.who ∧
    w.estate.death.through b.cut=true ∧ w.estate.passes=true ∧
    w.nature.debtor.personal=false ∧ w.nature.debtor.otherwise=false ∧
    w.estate.accepted=true ∧ w.estate.heir≠b.payment.primary.b.debtor ∧
    w.estate.heir≠b.payment.primary.b.creditor ∧ w.estate.heir≠b.payment.i.surety ∧
    w.estate.spentElsewhere≤w.estate.inherited ∧
    w.fromHeir≤b.payment.paid.attributed ∧
    w.fromHeir+w.estate.spentElsewhere≤w.estate.inherited ∧
    Mortal.permits w.nature .creditor .singular=true := by
  by_cases h : w.report.happened=w.estate.death
  · simp only [Ready,Mortal.succession,Mortal.party,Mortal.nature,h,true_and,and_assoc,
      Rank.possible,Rank.remaining,Nat.le_min]
    refine and_congr_right fun _ => ?_
    repeat' first | apply and_congr_right; intro
    exact and_congr (by omega) Iff.rfl
  · simp [Ready,h]

theorem inspect_iff (b w answer) : assess b w=some answer ↔
    Ready b w ∧ ∃ z, titleOf b=some z ∧
    answer=(w.estate.heir,z.successor.creditor,w.estate.death.through z.date,
      z.date.through w.estate.death,cap b,z.held,z.successor.units,
      Rank.possible w.estate z.successor.units-w.fromHeir,z.successor.units-w.fromHeir) := by
  cases h : titleOf b with
  | none => simp [assess,h]
  | some z =>
    by_cases e : Ready b w
    · obtain ⟨_,_,a,c,_,_,d,_⟩ := (ready_iff b w).mp e
      have k := qualified _ _ h w.estate c d a w.fromHeir e.2.2.2.2.2.2.2.1
      simp [assess,h,e,k,eq_comm]
    · simp [assess,h,e]
end Dogma.Personal.Transfer.Inheritance
