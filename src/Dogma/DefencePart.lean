import Dogma.DefenceAfterPaymentBridge




set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Fraction
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

structure Dossier where
  ref : Reference
  issue : Defect
  whole : Evidence
  complete : Evidence
  cash : List (Item Delivery)
  deriving Repr, DecidableEq

def seen (p : Dossier) (r : Item Bond) :=
  p.cash.filter fun e => e.time.through r.time

def paid (p : Dossier) (r : Item Bond) (b : Bond) := volume b r.time (seen p r)

def proper (c : Cover) (a : Joint) (h : History) (r : Item Bond) (d : Defect)
    (p : Dossier) (b : Bond) :=
  p.ref == reference c h.raw && p.issue == d && p.whole == .yes && p.complete == .yes &&
  {b with units:=r.what.units} == r.what && decide (0 < r.what.units) &&
  Trace.ordered (seen p r) &&
  ((seen p r).all fun e => b.direct e && a.actual.time.earlier e.time &&
    e.time.earlier r.time && e.uid != r.uid &&
    decide (e.uid ∉ a.actual.uid :: (serials h.raw ++ a.previous.map Item.uid))) &&
  decide (paid p r b + r.what.units ≤ b.units)

def WithinTitle (c : Cover) (a : Joint) (h : History) (r : Item Bond) (d : Defect)
    (p : Dossier) (b : Bond) :=
  p.ref = reference c h.raw ∧ p.issue = d ∧ p.whole = .yes ∧ p.complete = .yes ∧
  {b with units:=r.what.units} = r.what ∧ 0 < r.what.units ∧
  Trace.Admissible (seen p r) ∧
  (∀ e ∈ seen p r, Qualifies b e ∧ a.actual.time.earlier e.time = true ∧
    e.time.earlier r.time = true ∧ e.uid ≠ r.uid ∧
    e.uid ∉ a.actual.uid :: (serials h.raw ++ a.previous.map Item.uid)) ∧
  ∃ n, Received b r.time (seen p r) n ∧ n + r.what.units ≤ b.units

theorem proper_iff (c a h r d p b) :
    proper c a h r d p b = true ↔ WithinTitle c a h r d p b := by
  simp only [proper,WithinTitle,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
    List.all_eq_true,direct_iff,decide_eq_true_eq,←received_iff,exists_eq_left',paid,and_assoc]

def Admitted (c : Cover) (a : Joint) (h : History) (x : Filing) (r : Item Bond)
    (d : Defect) (p : Dossier) (b : Bond) :=
  Registered c h ∧ Presented c h.raw x ∧ Later c a h.raw r ∧ d ∈ h.raw.issues ∧
  Title c a h b ∧ WithinTitle c a h r d p b



def inspect (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) : Option (Bond × Bool) := do
  if registered c h = true ∧ x = filing c h.raw ∧ Later c a h.raw r ∧ d ∈ h.raw.issues then
    let y ← Portion.review c a (before c h) w v
    if proper c a h r d p y.title.successor then some (y.title.successor,decide (d ∈ y.lost))
    else none
  else none

theorem inspect_iff (c a h x w v r d p b k) :
    inspect c a h x w v r d p = some (b,k) ↔
    Admitted c a h x r d p b ∧ (k = true ↔ Forfeit c h w v d) := by
  constructor
  · unfold inspect
    split
    · next t =>
      simp only [bind,Option.bind_eq_some]
      rintro ⟨y,u,g⟩
      split at g
      · next j =>
        cases g
        have reg := (registered_iff ..).mp t.1
        refine ⟨⟨reg,(filing_iff ..).mp t.2.1,t.2.2.1,t.2.2.2,
          (AfterPayment.title_iff reg a w v _).mp ⟨y,u,rfl⟩,(proper_iff ..).mp j⟩,?_⟩
        rw [decide_eq_true_eq,(Portion.lists u d).1,held_iff]
        rfl
      · contradiction
    · simp
  · rintro ⟨⟨reg,f,l,i,t,bound⟩,loss⟩
    obtain ⟨y,u,rfl⟩ := (AfterPayment.title_iff reg a w v _).mpr t
    have g : decide (d ∈ y.lost) = k := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,loss,(Portion.lists u d).1,held_iff]
      rfl
    simp [inspect,(registered_iff ..).mpr reg,(filing_iff ..).mpr f,l,i,u,
      (proper_iff ..).mpr bound,g]

theorem allocation {c a h x r d p b} (u : Admitted c a h x r d p b) :
    b.units = OriginalReceipt.booked c a ∧
    (balance b r.time (seen p r)).openAmount + paid p r b = b.units ∧
    r.what.units ≤ (balance b r.time (seen p r)).openAmount ∧
    0 < r.what.units := by
  obtain ⟨_,_,_,_,t,k⟩ := u
  obtain ⟨z,v,w⟩ := (OriginalReceipt.grounded_iff ..).mpr t.2.1
  have n := (OriginalReceipt.amounts v).2.2.2.2.1
  obtain ⟨_,_,_,_,_,pos,_,_,m,u,q⟩ := k
  have hm := (received_iff ..).mpr u
  simp only [balance,paid,settle,hm]
  exact ⟨w.symm.trans n,by omega,by omega,pos⟩

theorem distinct {c a h x r d p b} (u : Admitted c a h x r d p b) {e j}
    (i : e ∈ seen p r) (m : j ∈ seen p r) (eq : e.uid = j.uid) : e = j :=
  by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,order,_⟩ := u
    exact Trace.unique_id order i m eq

end Dogma.Personal.Alert.AfterPayment.Fraction
