import Dogma.DirectAfterReturn



set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration.Direct.Crossing
open Mercy.Notice Ledger


def apart (j : Journal) (u : Moment) :=
  j.d.receipt.time != u && j.xs.all (fun x => x.time != u) &&
    j.paid.all (fun x => x.time != u)

def Apart (j : Journal) (u : Moment) :=
  j.d.receipt.time ≠ u ∧ (∀ x ∈ j.xs, x.time ≠ u) ∧ (∀ x ∈ j.paid, x.time ≠ u)

theorem apart_iff (j u) : apart j u=true ↔ Apart j u := by
  simp only [apart,Apart,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,and_assoc]



def listed (j : Journal) (t : Moment) (m : Forgiveness.File) (k : Nat) :=
  decide (0 < k ∧ k ≤ j.f.debt.units) &&
  EventKeys.distinct (jointKeys j.d j.xs m ++ j.paid.map Item.uid) &&
  m.message.time.through t && apart j m.message.time &&
  match m.delivery with
  | none => m.mailed.isEmpty
  | some u => u.through t && apart j u && m.mailed.all (fun w =>
      Forgiveness.replies j.f.debt m w && w.time.through t && apart j w.time)



def born (j : Journal) (m : Forgiveness.File) :=
  j.f.context.visit.claim.born.through m.message.time

def logged (j : Journal) (t : Moment) (m : Forgiveness.File) (k : Nat) :=
  born j m && listed j t m k

def Logged (j : Journal) (t : Moment) (m : Forgiveness.File) (k : Nat) :=
  j.f.context.visit.claim.born.through m.message.time = true ∧
  0 < k ∧ k ≤ j.f.debt.units ∧
  EventKeys.Unique (jointKeys j.d j.xs m ++ j.paid.map Item.uid) ∧
  m.message.time.through t=true ∧ Apart j m.message.time ∧
  ((m.delivery=none ∧ m.mailed=[]) ∨
   ∃ u, m.delivery=some u ∧ u.through t=true ∧ Apart j u ∧
      ∀ w ∈ m.mailed, Forgiveness.replies j.f.debt m w=true ∧
        w.time.through t=true ∧ Apart j w.time)

theorem logged_iff (j t m k) : logged j t m k=true ↔ Logged j t m k := by
  have empty (xs : List (Item Forgiveness.Rejection)) : xs.isEmpty = true ↔ xs = [] := by
    cases xs <;> simp [List.isEmpty]
  cases e : m.delivery <;>
    simp [logged,born,listed,Logged,EventKeys.distinct_iff,List.all_eq_true,e,empty,apart_iff,and_assoc]

def posted (j : Journal) (t : Moment) (m : Forgiveness.File) (k : Nat) :=
  if check j.f j.d j.xs t==some (.out .buyer) && plain j t && logged j t m k then
    issue .throughEnd .final (detail (file j m k)) t t
  else none

def Proved (j : Journal) (t : Moment) (m : Forgiveness.File) (k : Nat) (f : Forgiveness.Finding) (z : Sheet) :=
  Accounted j.f j.d j.xs t (.out .buyer) ∧ Regular j t ∧ Logged j t m k ∧
  (∀ e ∈ j.paid, nonoverlap (detail (file j m k)) e=true) ∧
  readAt .throughEnd j.f.debt m t=some f ∧
  figure (detail (file j m k)) t (since .final f)=z

private theorem choose {α : Type} (P : Prop) [Decidable P] (x : Option α) (p : α) :
    (if P then x else none) = some p ↔ P ∧ x = some p := by split <;> simp_all

theorem posted_iff (j t m k f z) :
    posted j t m k=some (f,z) ↔ Proved j t m k f z := by
  simp only [posted,choose,Bool.and_eq_true,beq_iff_eq,check_iff,
    regular_iff,logged_iff,calculated,Proved,Moment.through,and_assoc]
  constructor
  · rintro ⟨w,i,l,_,_,y,q,r⟩
    exact ⟨w,i,l,y,q,r⟩
  rintro ⟨w,i,l,y,q,r⟩
  exact ⟨w,i,l,by simp,i.2.2.2.1,y,q,r⟩

theorem refunded {j t m k f z} (p : Proved j t m k f z) :
    (∀ s, check j.f j.d j.xs t=some s → settled j.f s=0) ∧
    (∀ a ∈ payments j.xs, ∀ e ∈ j.paid, a.time.earlier e.time = true) := by
  have ok : calculate j t .noLetter=some (base j t) :=
    (plain_iff j t .noLetter _ rfl).mpr ⟨p.1,p.2.1,(cash_iff ..).mp rfl⟩
  have h := consequences (s:=.noLetter) (j:=j) (t:=t) rfl ok
  exact ⟨h.1,h.2.1⟩

theorem noDelivery {j t m k f z} (p : Proved j t m k f z) (n : m.delivery=none) :
    f=.unreceived ∧ z=base j t ∧ calculate j t .noLetter=some z := by
  obtain ⟨w,i,_,_,h,y⟩ := p
  simp [readAt,n] at h
  obtain ⟨_,rfl⟩ := h
  have e : base j t=z := y
  exact ⟨rfl,e.symm,(plain_iff j t .noLetter z rfl).mpr ⟨w,i,(cash_iff ..).mp e⟩⟩

end Dogma.Deposit.Returned.Registration.Direct.Crossing
