import Dogma.DefenceAfterPayment




set_option autoImplicit false

namespace Dogma.Personal.Alert.NoticeRevision
open Arrangement
open Transfer.SuretyOutcome (Cover)
open AfterPayment (reference)



structure Edition where
  call : Key
  number : Key
  pact : Pact
  closed : Option Moment := none
  deriving DecidableEq, Repr

def Edition.address (e : Edition) : AfterPayment.Reference :=
  ⟨e.pact.principal,e.pact.undertaking,e.pact.surety,e.call⟩

structure Input where
  file : File
  filing : Portion.Filing
  basis : Basis
  view : View
  register : List Edition
  deriving DecidableEq, Repr

def localAt (x : AfterPayment.Reference) (t : Moment) (e : Edition) :=
  e.address == x && e.pact.agreed.earlier t

def current (t : Moment) (e : Edition) := e.closed.all (t.through ·)

def proper (x : AfterPayment.Reference) (e : Edition) :=
  e.pact.debtor == x.debt.debtor && e.pact.effective == .yes &&
  e.closed.all (e.pact.agreed.earlier ·)



def select (x : AfterPayment.Reference) (t : Moment) (es : List Edition) : Option (Option Edition) :=
  let seen := es.filter (localAt x t)
  if EventKeys.distinct (seen.map Edition.number) && seen.all (proper x) then
    match seen.filter (current t) with
    | [] => some none
    | [e] => some (some e)
    | _ => none
  else none

def Visible (x : AfterPayment.Reference) (t : Moment) (e : Edition) :=
  e.address = x ∧ e.pact.agreed.earlier t = true

def Live (x : AfterPayment.Reference) (t : Moment) (e : Edition) :=
  Visible x t e ∧ ∀ u, e.closed = some u → t.through u = true

def Sound (x : AfterPayment.Reference) (t : Moment) (es : List Edition) :=
  EventKeys.Unique ((es.filter (localAt x t)).map Edition.number) ∧
  ∀ e ∈ es, Visible x t e → e.pact.debtor = x.debt.debtor ∧ e.pact.effective = .yes ∧
    ∀ u, e.closed = some u → e.pact.agreed.earlier u = true



def Chosen (x : AfterPayment.Reference) (t : Moment) (es : List Edition) (p : Option Edition) :=
  Sound x t es ∧ ∀ e, p = some e ↔ e ∈ es ∧ Live x t e

theorem local_iff (x t e) : localAt x t e = true ↔ Visible x t e := by
  simp [localAt,Visible]

theorem proper_iff (x e) : proper x e = true ↔
    e.pact.debtor = x.debt.debtor ∧ e.pact.effective = .yes ∧
    ∀ u, e.closed = some u → e.pact.agreed.earlier u = true := by
  cases h : e.closed <;> simp [proper,h,Option.all,and_assoc]

theorem sound_iff (x t es) :
    (EventKeys.distinct ((es.filter (localAt x t)).map Edition.number) &&
      (es.filter (localAt x t)).all (proper x)) = true ↔ Sound x t es := by
  simp only [Bool.and_eq_true,EventKeys.distinct_iff,List.all_eq_true,List.mem_filter,
    local_iff,proper_iff,Sound,and_imp]

theorem live_iff (x t) (es : List Edition) (e) :
    e ∈ (es.filter (localAt x t)).filter (current t) ↔ e ∈ es ∧ Live x t e := by
  cases h : e.closed <;> simp [List.mem_filter,local_iff,current,Live,h,Option.all,and_assoc]

theorem select_iff (x t es p) : select x t es = some p ↔ Chosen x t es p := by
  unfold select Chosen
  simp only [← live_iff]
  split
  · next h =>
    have good := (sound_iff ..).mp h
    rw [and_iff_right good]
    have u := Arrangement.Source.Surplus.filterOnce _ good.1 (current t)
    cases he : (es.filter (localAt x t)).filter (current t) with
    | nil => cases p <;> simp
    | cons e rest =>
      cases rest with
      | nil =>
        cases p <;> simp [eq_comm]
        exact ⟨by rintro rfl; simp,fun k => (k _).mp rfl⟩
      | cons d ds =>
        rw [he] at u
        have ne : e.number ∉ d.number :: ds.map Edition.number := by
          cases u with | add a _ => exact a
        refine ⟨fun h => by contradiction,fun k => ?_⟩
        have a := (k e).mpr (by simp)
        have b := (k d).mpr (by simp)
        cases Option.some.inj (a.symm.trans b)
        exact (ne (by simp)).elim
  · next h =>
    exact ⟨fun k => by contradiction,fun k => (h ((sound_iff ..).mpr k.1)).elim⟩

theorem unique {x t es p q} (a : Chosen x t es p) (b : Chosen x t es q) : p = q :=
  Option.some.inj (((select_iff ..).mpr a).symm.trans ((select_iff ..).mpr b))

theorem conflict {x t es e d} (a : e ∈ es ∧ Live x t e)
    (b : d ∈ es ∧ Live x t d) (ne : e ≠ d) : select x t es = none := by
  cases h : select x t es with
  | none => rfl
  | some p =>
    have k := ((select_iff ..).mp h).2
    exact (ne (Option.some.inj (((k e).mpr a).symm.trans ((k d).mpr b)))).elim

theorem ignore {x t e} (h : ¬ Visible x t e) (es) :
    select x t (e :: es) = select x t es := by
  have bad := mt (local_iff x t e).mp h
  simp only [select,List.filter_cons,if_neg bad]

def choice (c : Cover) (s : Input) :=
  select (reference c s.file) s.file.stop s.register

abbrev Selected (c : Cover) (s : Input) :=
  Chosen (reference c s.file) s.file.stop s.register

theorem address_iff (c) (s : Input) (e) : Visible (reference c s.file) s.file.stop e ↔
    e.pact.principal = c.original ∧ e.pact.undertaking = c.i.id ∧
    e.pact.surety = c.i.surety ∧ e.call = s.file.p.callId ∧
    e.pact.agreed.earlier s.file.stop = true := by
  simp [Visible,Edition.address,reference,and_assoc]

theorem parties {c s e} (h : Selected c s (some e)) :
    e.pact.principal = c.original ∧ e.pact.undertaking = c.i.id ∧
    e.pact.debtor = c.original.debtor ∧ e.pact.surety = c.i.surety ∧
    e.call = s.file.p.callId ∧ e.pact.agreed.earlier s.file.stop = true ∧
    e.pact.effective = .yes := by
  obtain ⟨m,u,_⟩ := (h.2 e).mp rfl
  obtain ⟨d,k,_⟩ := h.1.2 e m u
  obtain ⟨b,i,p,j,t⟩ := (address_iff ..).mp u
  exact ⟨b,i,d,p,j,t,k⟩

end Dogma.Personal.Alert.NoticeRevision
