import Dogma.ImpedimentChronology
import Dogma.ImpedimentLoading


set_option autoImplicit false
namespace Dogma.Impediment.Price.Record
open Surveys

def checked (u v : Survey) (a : Sale) (e : Loss) (t : Moment) :=
  linked u v t && examine u==.possible && examine v==.physicalLoss &&
  a.owed==origin u && e==v.loss && Counter.remainsDue a e

def Verified (u v : Survey) (a : Sale) (e : Loss) (t : Moment) :=
  linked u v t=true ∧ (∃ p ∈ u.routes, Meets u.duty u.personal p) ∧
  v.complete=true ∧ v.permanent=true ∧
  (¬∃ p ∈ v.routes, Meets v.duty v.personal {p with legal:=true}) ∧
  a.owed=origin u ∧ e=v.loss ∧ a.owed.b.units=1 ∧
  volume a.owed.b e.when (earlier a e)=0

theorem physical (u v a e t) : checked u v a e t=true ↔ Verified u v a e t := by
  simp only [checked,Verified,Bool.and_eq_true,beq_iff_eq,Counter.remainsDue,can,lost,and_assoc]

theorem actual (r x u v a e t) (h : Verified u v a e t) :
    outcome r u v t x=some (settleLoss r x) ∧ decideAt r a.owed e t x=some (settleLoss r x) := by
  have k := (physical ..).mpr h
  simp only [checked,Bool.and_eq_true,beq_iff_eq,and_assoc] at k
  obtain ⟨l,i,j,p,q,_⟩ := k
  have d : outcome r u v t x=some (settleLoss r x) := by simp [outcome,l,i,j]
  exact ⟨d, by rw [p,q]; exact compatible _ _ _ _ _ _ d⟩

def retained (u v a e t x) :=
  if checked u v a e t then Counter.evaluate a e t x else none

def assess (u v w) (f : Loading.Docket) (z : Redress.Loss) (common : Nat) :=
  if checked u v f.contract f.event f.seen then Loading.compare w f z common else none

theorem goods (u v a e t x b n) : retained u v a e t x=some (b,n) ↔
    Verified u v a e t ∧ Counter.evaluate a e t x=some (b,n) := by
  cases k : checked u v a e t <;> simp [retained,← physical,k]

theorem price (u v w f z c k n) : assess u v w f z c=some (k,n) ↔
    Verified u v f.contract f.event f.seen ∧ Loading.compare w f z c=some (k,n) := by
  cases h : checked u v f.contract f.event f.seen <;> simp [assess,← physical,h]

theorem joint (u v w f z c k n) (h : assess u v w f z c=some (k,n)) :
    Verified u v f.contract f.event f.seen ∧ Loading.finding w f=.yes ∧
    k=(receipts f.contract f.event).credited ∧ c≤k ∧ c≤z.units ∧
    (∃ p, damages f.contract.owed f.event f.seen Loading.risk .creditor z f.contract.paid=some p ∧
      n=p-c) := by
  obtain ⟨d,b⟩ := (price ..).mp h
  exact ⟨d,(Loading.preventDouble _ _ _ _ _ _ b).2⟩
end Dogma.Impediment.Price.Record
