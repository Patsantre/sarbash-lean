import Dogma.EarnestReturnCash
import Dogma.EarnestClock



set_option autoImplicit false
namespace Dogma.Earnest.Bargain.Course
open Restore (Ending Events)
structure History where
  sale : Case
  ends : List Ending
  back : Events
  complete : Dogma.Evidence
  key : Key
  allegation : Right.Incident

def known (h : History) (t : Moment) := h.ends.filter (fun e => e.atTime.through t)
def paidBack (h : History) (t : Moment) := h.back.filter (fun e => e.time.through t)

def restitution (h : History) (t d : Moment) (r : Reach) (v : Syntax) :=
  if h.complete=.yes then
    match known h t with
    | [e] => Restore.balance h.sale e t d r v h.back
    | _ => none
  else none

def retain (h : History) (t d : Moment) :=
  if h.complete=.yes ∧ (known h t).isEmpty=true ∧ (paidBack h t).isEmpty=true ∧
      order h.sale t=true then
    Clock.review h.sale h.key h.allegation t d
  else none

theorem restitution_iff (h t d r v y) : restitution h t d r v=some y ↔
    h.complete=.yes ∧ ∃ e, known h t=[e] ∧
    Restore.balance h.sale e t d r v h.back=some y := by
  cases f : known h t with
  | nil => simp [restitution,f]
  | cons e l => cases l <;> by_cases k : h.complete=.yes <;> simp [restitution,f,k]

theorem retained (h t d a) : retain h t d=some a ↔
    h.complete=.yes ∧ known h t=[] ∧ paidBack h t=[] ∧
    order h.sale t=true ∧ Clock.review h.sale h.key h.allegation t d=some a := by
  cases g : known h t <;> cases f : paidBack h t <;> by_cases k : h.complete=.yes <;>
    simp [retain,g,f,k,List.isEmpty]
  split <;> simp_all

theorem badLog {h : History} {t : Moment} (w : order h.sale t=false) (d : Moment) :
    retain h t d=none := by simp [retain,w]

theorem separate {h t d r v y} (w : restitution h t d r v=some y)
    {u} (f : t.through u=true) (cut) :
    retain h u cut=none ∧
    y.2.1+y.2.2=h.sale.folder.payment.sum ∧
    y.1.creditor=h.sale.folder.payment.payer ∧ y.1.debtor=h.sale.folder.payment.recipient := by
  obtain ⟨_,e,g,k⟩ := (restitution_iff ..).mp w
  have mem : e ∈ known h t := by simp [g]
  obtain ⟨m,s⟩ := List.mem_filter.mp mem
  have lt : e.atTime.through u=true := by
    simp only [Moment.through_iff] at s f ⊢;omega
  have now : e ∈ known h u := List.mem_filter.mpr ⟨m,lt⟩
  obtain ⟨a,_,_,_,z⟩ := (Restore.paidBack ..).mp k
  obtain ⟨_,_,_,c⟩ := (Restore.award ..).mp a
  refine ⟨?_,z.trans (Restore.parties a).2.1,by rw [c];rfl,by rw [c];rfl⟩
  cases q : retain h u cut with
  | none => rfl
  | some p =>
    have no := ((retained ..).mp q).2.1
    simp [no] at now

theorem blocked {h t d a} (g : retain h t d=some a) :
    (∀ e ∈ h.ends, e.atTime.through t=false) ∧
    (∀ e ∈ h.back, e.time.through t=false) ∧
    a.components.retained=h.sale.folder.payment.sum := by
  obtain ⟨_,p,q,_,k⟩ := (retained ..).mp g
  refine ⟨?_,?_,(Clock.budget k).2.1⟩
  · intro e m
    rw [Bool.eq_false_iff]
    intro f;have i : e ∈ known h t := List.mem_filter.mpr ⟨m,f⟩
    simp [p] at i
  · intro e m
    rw [Bool.eq_false_iff]
    intro f;have i : e ∈ paidBack h t := List.mem_filter.mpr ⟨m,f⟩
    simp [q] at i
end Dogma.Earnest.Bargain.Course
