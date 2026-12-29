import Dogma.SupplyCourt



set_option autoImplicit false
namespace Dogma.Redress.Release.Document
open Exchange.Batch (seen Entries)

structure Sale where
  f : File
  promised : Key
  document : Key
  thing : Key
  limit : Moment
  closed : Option Moment
  deriving DecidableEq, Repr

def promise (s : Sale) :=
  {s.f.main with key:=s.promised,object:=.other s.document}

def history (s : Sale) (t : Moment) (ys : Entries) :=
  let x := s.f
  let xs := seen ys t
  valid x t xs && x.main.basis==.agreement && x.main.conduct==.doAct &&
  x.main.debtor != x.main.creditor && x.main.object==.thing s.thing && x.main.units==1 &&
  x.incident.debt==promise s && x.incident.debt.key != x.main.key && x.incident.kind==.missing &&
  s.limit.earlier x.incident.event && volume (promise s) x.incident.event xs==0 &&
  x.coverage != .conflict && decide (volume x.main t xs≤1) && decide (volume (promise s) t xs≤1) && xs.all (fun e =>
    Court.fits x e && (e.deal != x.main.deal ||
      (((e.what.forKey != x.main.key && e.what.object != x.main.object) || x.main.direct e) &&
       ((e.what.forKey != s.promised && e.what.object != Object.other s.document) ||
        ((promise s).direct e && e.what.units==1)))))

def Original (s : Sale) (t : Moment) (ys : Entries) :=
  let x := s.f
  let xs := seen ys t
  Permitted x t xs ∧ x.main.basis=.agreement ∧ x.main.conduct=.doAct ∧
  x.main.debtor≠x.main.creditor ∧ x.main.object=.thing s.thing ∧ x.main.units=1 ∧
  x.incident.debt=promise s ∧ x.incident.debt.key≠x.main.key ∧ x.incident.kind=.missing ∧
  s.limit.earlier x.incident.event=true ∧ Received (promise s) x.incident.event xs 0 ∧
  x.coverage≠.conflict ∧ volume x.main t xs≤1 ∧ volume (promise s) t xs≤1 ∧ ∀ e ∈ xs,
    Court.fits x e=true ∧ (e.deal≠x.main.deal ∨
      (e.what.forKey≠x.main.key ∧ e.what.object≠x.main.object ∨ Qualifies x.main e) ∧
      (e.what.forKey≠s.promised ∧ e.what.object≠Object.other s.document ∨
       Qualifies (promise s) e ∧ e.what.units=1))

theorem correct (s t ys) : history s t ys=true ↔ Original s t ys := by
  simp [history,Original,valid_iff,← received_iff,List.all_eq_true,direct_iff,and_assoc]

theorem single (s t ys) (h : history s t ys=true) :
    volume s.f.main t (seen ys t)≤1 ∧ volume (promise s) t (seen ys t)≤1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,n,p,_⟩ := (correct ..).mp h
  exact ⟨n,p⟩

theorem bound (s t ys) (ok : history s t ys=true) :
    s.f.incident.debt.key=s.promised ∧ s.promised≠s.f.main.key ∧
    Received (promise s) s.f.incident.event (seen ys t) 0 := by
  obtain ⟨_,_,_,_,_,_,g,h,_,_,k,_⟩ := (correct ..).mp ok
  have j : s.f.incident.debt.key=s.promised := congrArg Bond.key g
  exact ⟨j,by rwa [←j],k⟩

theorem unaffected (s t ys a v) (p : history s t ys=true) (r : s.f.arrangement=.usual) :
    released a v s.f t (seen ys t)=.no := by
  have h := (correct ..).mp p
  obtain ⟨valid',_,_,_,_,_,_,d,_,_,_,u,_⟩ := h
  have n : s.f.incident.debt≠s.f.main := fun q => d (congrArg Bond.key q)
  have b : ordinary s.f.arrangement s.f.incident s.f.main=false := by
    simp [r,ordinary,n]
  simp only [released,b,← valid_iff] at *
  rw [if_pos valid']
  cases e : s.f.coverage <;> first | rfl | exact (u e).elim

def outstanding (s : Sale) (t : Moment) (ys : Entries) (a : Reading := .both) :=
  let xs := seen ys t
  if history s t ys then
    some (ledger s.f t xs, Evidence.conclude (released a .distinct s.f t xs).options fun done =>
      !done && s.closed.all (t.earlier ·) && decide (0<(balance s.f.main t xs).openAmount))
  else none

theorem mismatch (s t ys a) (bad : s.f.incident.debt.key≠s.promised) :
    outstanding s t ys a=none := by
  have n : history s t ys=false := by
    rw [←Bool.not_eq_true]
    exact fun h => bad (bound s t ys h).1
  simp [outstanding,n]

theorem left (s t ys a w r) (p : s.f.arrangement=.usual) :
    outstanding s t ys a=some (w,r) ↔
    Original s t ys ∧ ledger s.f t (seen ys t)=w ∧
      (r=.yes ∧ (∀ d,s.closed=some d → t.earlier d=true) ∧ Received s.f.main t (seen ys t) 0 ∨
       r=.no ∧ ((∃ d,s.closed=some d ∧ t.earlier d=false) ∨ Received s.f.main t (seen ys t) 1)) := by
  cases q : history s t ys with
  | false => simp [outstanding,←correct,q]
  | true =>
    have g := (correct ..).mp q
    obtain ⟨_,_,_,_,_,u,_,_,_,_,_,_,n,_⟩ := g
    have z := unaffected s t ys a .distinct q p
    have j (b c : Bool) : (Evidence.conclude Evidence.no.options fun y => !y && b && c) =
        (if b && c then Evidence.yes else .no) := by cases b <;> cases c <;> rfl
    simp only [outstanding,q,if_true,z,j,Option.some.injEq,Prod.mk.injEq,(correct ..).mp q,true_and,
      balance,settle,u,← received_iff]
    have e : volume s.f.main t (seen ys t)=0 ∨ volume s.f.main t (seen ys t)=1 := by omega
    cases s.closed with
    | none => rcases e with e|e <;> simp [e,Option.all] <;> simp [@eq_comm Evidence _ r]
    | some d =>
      cases q' : t.earlier d <;> rcases e with e|e <;> simp [q',e,Option.all] <;> simp [@eq_comm Evidence _ r]

end Dogma.Redress.Release.Document
