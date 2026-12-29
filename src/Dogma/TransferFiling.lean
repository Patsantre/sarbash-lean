import Dogma.TransferPrescription



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Prescription.Filing
open Collateral

structure Writ where
  byWhom : Person
  against : Person
  key : Key
  filed : Moment
  deriving Repr, DecidableEq

def Counts (v : Construction) (z : Result) (k n : Nat) (w : Writ) (s : Nat) (u : Mark) :=
  u.key=(identity v z k).1 ∧ u.author=z.successor.debtor ∧ u.effective=true ∧
  s≤u.time.day ∧ u.time.day<s+n ∧ u.time.earlier w.filed=true ∧
  (v=.substitute → z.date.earlier u.time=true)
instance (v z k n w s u) : Decidable (Counts v z k n w s u) := by
  unfold Counts; infer_instance

def renew (v : Construction) (z : Result) (k n : Nat) (w : Writ) : Nat → List Mark → Nat
  | s,[] => s
  | s,u::us => renew v z k n w (if Counts v z k n w s u then u.time.day else s) us

inductive Chain (v : Construction) (z : Result) (k n : Nat) (w : Writ) :
    Nat → List Mark → Nat → Prop
  | nil (s) : Chain v z k n w s [] s
  | effective {s u us d} : Counts v z k n w s u →
      Chain v z k n w u.time.day us d → Chain v z k n w s (u::us) d
  | skip {s u us d} : ¬Counts v z k n w s u →
      Chain v z k n w s us d → Chain v z k n w s (u::us) d

theorem chain (v z k n w s us d) :
    renew v z k n w s us=d ↔ Chain v z k n w s us d := by
  constructor
  · rintro rfl
    induction us generalizing s with
    | nil => exact .nil _
    | cons u us ih =>
      rw [renew]
      split
      · exact .effective (by assumption) (ih _)
      · exact .skip (by assumption) (ih _)
  intro h
  induction h with
  | nil => rfl
  | effective yes _ ih => rw [renew,if_pos yes,ih]
  | skip no _ ih => rw [renew,if_neg no,ih]

theorem noShorter (v z k n w s us) : s≤renew v z k n w s us := by
  induction us generalizing s with
  | nil => exact Nat.le_refl s
  | cons u us ih =>
    rw [renew]
    split
    · rename_i h
      exact Nat.le_trans h.2.2.2.1 (ih _)
    · exact ih _

def series (z : Result) (w : Writ) : List Mark → Bool
  | [] => true
  | u::us => u.time != z.date && u.time != w.filed &&
      us.all (fun t => u.time.earlier t.time) && series z w us

def Proper (v : Construction) (z : Result) (k f n : Nat) (w : Writ) (t : Moment) (us : List Mark) :=
  0<n ∧ f≤z.date.day ∧ (v=.substitute → z.held=0 ∧ z.successor.key≠k) ∧
  w.byWhom=z.successor.creditor ∧ w.against=z.successor.debtor ∧
  w.key=(identity v z k).1 ∧ z.date.earlier w.filed=true ∧ w.filed.through t=true ∧
  series z w us=true
instance (v z k f n w t us) : Decidable (Proper v z k f n w t us) := by
  unfold Proper; infer_instance

theorem rejects (v b k f n m) (h : ¬available v b k) :
    Prescription.report v b k f n m=none := by
  cases e : Prescription.report v b k f n m with
  | none => rfl
  | some r =>
    obtain ⟨_,_,a,_⟩ := (report_iff ..).mp e
    exact (h a).elim

def answer (v : Construction) (b : Case) (k f n : Nat) (w : Writ) (us : List Mark) :=
  (titleOf b).bind fun z =>
    if Proper v z k f n w b.cut us ∧ available v b k then
      let s := renew v z k n w (origin v z f) us
      some (identity v z k,s,decide (w.filed.day<s+n))
    else none

theorem result_iff (v b k f n w us i d q) :
    answer v b k f n w us=some (i,d,q) ↔
    ∃ z, titleOf b=some z ∧ (Proper v z k f n w b.cut us ∧ available v b k) ∧
      i=identity v z k ∧ Chain v z k n w (origin v z f) us d ∧
      (q=true ↔ w.filed.day<d+n) := by
  simp only [answer,Option.bind_eq_some]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [←chain]
  split
  · rename_i good
    simp only [good,true_and,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,by simp⟩
    rintro ⟨rfl,rfl,h⟩
    exact ⟨rfl,rfl,by cases q <;> simp_all⟩
  · rename_i bad; simp [bad]

theorem distinct (b k f n w us i d q) (h : answer .substitute b k f n w us=some (i,d,q)) :
    w.key=k ∧ k≠b.payment.i.id ∧ k≠b.payment.primary.b.key ∧
      b.payment.primary.terms.security≠some k := by
  obtain ⟨z,_,⟨a,g⟩,_⟩ := (result_iff ..).mp h
  exact ⟨a.2.2.2.2.2.1,g rfl⟩

theorem safe (b k f n w us i d q) (ans : answer .law b k f n w us=some (i,d,q))
    (inTime : w.filed.day<f+n) : q=true := by
  obtain ⟨z,_,_,_,hist,u⟩ := (result_iff ..).mp ans
  have longer := noShorter .law z k n w (origin .law z f) us
  rw [(chain ..).mpr hist] at longer
  exact u.mpr (Nat.lt_of_lt_of_le inTime (Nat.add_le_add_right longer n))

theorem singleton (v z k f n w u) (ok : series z w [u]=true) :
    renew v z k n w (origin v z f) [u]=reset v z k f n w.filed (some u) := by
  simp only [series,Bool.and_eq_true,bne_iff_ne] at ok
  have ne := ok.1.1
  have same : Counts v z k n w (origin v z f) u ↔ Uses v z k f n w.filed u := by
    simp [Counts,Uses,Moment.through,Ne.symm ne.1,ne.2]
  simp [renew,reset,same]
end Dogma.Personal.Transfer.Prescription.Filing
