import Dogma.PieceOrderRule
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Amount.PieceOrder
open Components MixedPayment

theorem Steps.origin {xs p es j} (h : Steps xs p es j) {n u x} (a : Posted j n u x) :
    ∃ e ∈ es, e.uid=u ∧ x.total=e.what.units := by
  induction h generalizing n u x with
  | done => cases a
  | @next n u es z book h _ ih =>
    cases a with
    | here => exact ⟨u,.head _,rfl,fullDebit h⟩
    | later l =>
      obtain ⟨e,m,v⟩ := ih l
      exact ⟨e,.tail _ m,v⟩

theorem Steps.once {xs p es j} (h : Steps xs p es j) (ordered : Trace.Admissible es)
    {n m u x y} (a : Posted j n u x) (b : Posted j m u y) : n=m ∧ x=y := by
  induction h generalizing n m u x y with
  | done => cases a
  | @next p e es z book _ later ih =>
    cases ordered with
    | cons _ _ good sep =>
      have absent {i w} (v : Posted book i e.uid w) : False := by
        obtain ⟨d,hd,id,_⟩ := later.origin v
        exact (sep d hd).1 id.symm
      cases a with
      | here =>
        cases b with
        | here => exact ⟨rfl,rfl⟩
        | later v => exact False.elim (absent v)
      | later v =>
        cases b with
        | here => exact False.elim (absent v)
        | later w =>
          obtain ⟨rfl,rfl⟩ := ih good v w
          exact ⟨rfl,rfl⟩

theorem unit_once {f d b j} (h : evaluate f (.parts d .yes)=some (b,j)) {n m uid x y unit i k}
    (a : Posted j n uid x) (c : Posted j m uid y)
    (u : Assigned x unit i) (v : Assigned y unit k) : n=m ∧ i=k := by
  obtain ⟨_,facts,_,steps⟩ := (effective_iff ..).mp h
  obtain ⟨rfl,rfl⟩ := steps.once facts.1 a c
  exact ⟨rfl,no_double u v⟩

theorem all_units {f d b j} (h : evaluate f (.parts d .yes)=some (b,j))
    {n uid x} (a : Posted j n uid x) :
    ∃ e ∈ f.payments, e.uid=uid ∧ ∀ unit, unit<e.what.units ↔ ∃ i, Assigned x unit i := by
  obtain ⟨_,_,_,steps⟩ := (effective_iff ..).mp h
  obtain ⟨e,m,id,size⟩ := steps.origin a
  exact ⟨e,m,id,fun unit => by rw [assigned_iff,size]⟩

theorem result {f d b j} (h : evaluate f (.parts d .yes)=some (b,j)) :
    let p := gross f.payments
    let z := d.what.lots
    j.remaining=some (leaves z p) ∧
    (leaves z p).total+p=f.bond.units ∧
    add (atAmount z p) (leaves z p)=f.debt.parts ∧ Funded z p (atAmount z p) := by
  obtain ⟨doc,m,_,steps⟩ := (effective_iff ..).mp h
  have k := eligible doc m
  have e := Nat.le_of_lt k.1
  obtain ⟨_,rfl⟩ := steps.invert
  refine ⟨by simp only [outstanding,Nat.zero_add],?_,?_,fills _ _ e⟩
  · exact (residue _ _ e).trans k.2
  · exact (exhausted _ _ e).trans doc.2.2.2.2.2.2.1

theorem sameAmount {f g d b c j k}
    (h : evaluate f (.parts d .yes)=some (b,j))
    (u : evaluate g (.parts d .yes)=some (c,k))
    (cash : gross f.payments=gross g.payments) :
    b=c ∧ j.remaining=k.remaining := by
  have a := (effective_iff ..).mp h
  have z := (effective_iff ..).mp u
  exact ⟨a.2.2.1.trans z.2.2.1.symm,by rw [(result h).1,(result u).1,cash]⟩

end Dogma.Amount.PieceOrder
