import Dogma.CededRecordsTerm
set_option autoImplicit false
namespace Dogma.Cession.CededRecords.Rider
open Obligations.IndependentGuarantee.Presentation (CopyForm)




structure Riders where
  only : List Signature := []
  also : List Signature := []

inductive Reading where | preserve | strict
  deriving DecidableEq

def optionFor (a : Line) : Option CopyForm :=
  match a.ref.material with
  | .document _ => a.terms.extra
  | .information _ => none

def ratify (f : File) (a : Line) (s : List Signature) :=
  (optionFor a).isSome && agreed f a && agreed {f with signs:=s} a

def Joint (f : File) (a : Line) (s : List Signature) :=
  (∃ i k, a.ref.material=.document i ∧ a.terms.extra=some k) ∧
    Agreed f a ∧ Agreed {f with signs:=s} a

theorem ratified (f a s) : ratify f a s=true ↔ Joint f a s := by
  unfold ratify Joint
  have eq : (optionFor a).isSome=true ↔
      ∃ i k, a.ref.material=.document i ∧ a.terms.extra=some k := by
    unfold optionFor
    cases a.ref.material <;> simp [Option.isSome_iff_exists]
  simp only [Bool.and_eq_true,both,eq,and_assoc]

def Consistent (f : File) (r : Riders) (a : Line) :=
  ¬ (Joint f a r.only ∧ Joint f a r.also)

def clear (f : File) (r : Riders) (a : Line) :=
  !(ratify f a r.only && ratify f a r.also)

theorem clear_iff (f r a) : clear f r a=true ↔ Consistent f r a := by
  simp only [clear,Consistent,Bool.not_eq_true',←Bool.not_eq_true,
    Bool.and_eq_true,ratified]

def usable (f : File) (r : Riders) (v : Reading) (a : Line) (x : Arrival) :=
  counts f a x && (!(v == .strict && ratify f a r.only) || x.form == a.terms.extra)

def Fits (f : File) (r : Riders) (v : Reading) (a : Line) (x : Arrival) :=
  Delivered f a x ∧ (v=.strict → Joint f a r.only → x.form=a.terms.extra)

theorem usable_iff (f r v a x) : usable f r v a x=true ↔ Fits f r v a x := by
  rw [usable,Bool.and_eq_true,counts_iff,Bool.or_eq_true]
  simp only [Bool.not_eq_true',←Bool.not_eq_true,Bool.and_eq_true,beq_iff_eq,ratified,Fits]
  by_cases z : v=.strict <;> by_cases t : Joint f a r.only <;> simp [z,t]

theorem uniqueLine {f g r t v u a b x}
    (h : usable f r v a x=true) (k : usable g t u b x=true) :
    f.lot=g.lot ∧ a.ref=b.ref :=
  exclusive (Bool.and_eq_true _ _ |>.mp h).1 (Bool.and_eq_true _ _ |>.mp k).1

theorem mandatory {f r a x i k}
    (h : usable f r .strict a x=true) (doc : a.ref.material=.document i)
    (extra : a.terms.extra=some k) (sig : Agreed f a)
    (more : Agreed {f with signs:=r.only} a) : x.form=some k :=
  (((usable_iff ..).mp h).2 rfl ⟨⟨i,k,doc,extra⟩,sig,more⟩).trans extra

theorem fallback {f r a} (x) (missing : ¬ Joint f a r.only) :
    usable f r .strict a x=counts f a x := by
  simp [usable, show ratify f a r.only=false from
    Bool.eq_false_iff.mpr (mt (ratified ..).mp missing)]

theorem old (f r a x) : usable f r .preserve a x=counts f a x := by
  simp [usable,show (Reading.preserve == .strict)=false from rfl]

end Dogma.Cession.CededRecords.Rider
