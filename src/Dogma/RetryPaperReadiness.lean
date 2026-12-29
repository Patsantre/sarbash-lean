import Dogma.RetryPaperDemand






set_option autoImplicit false
namespace Dogma.RetryPaper.Readiness
open Redress Redress.Cooperate

structure OfferToSign where
  address : Receipt.Address
  units : Nat
  available : Bool
  deriving Repr, DecidableEq

abbrev Log := List OfferToSign

def directed (f : File) (e : Pair) (u : Moment) (x : OfferToSign) :=
  let a := x.address
  e.2.denial.act == .issue && x.available && x.units == e.1.act.what.units &&
    a.debt == f.debt.key && a.event == e.1.act.uid && a.sender == f.debt.creditor &&
    a.recipient == f.debt.debtor && a.whenAt.through u

def Suitable (f : File) (e : Pair) (u : Moment) (x : OfferToSign) :=
  e.2.denial.act = .issue ∧ x.available = true ∧ x.units = e.1.act.what.units ∧
    x.address.debt = f.debt.key ∧ x.address.event = e.1.act.uid ∧
    x.address.sender = f.debt.creditor ∧ x.address.recipient = f.debt.debtor ∧
    x.address.whenAt.through u = true

theorem directed_iff (f e u x) : directed f e u x = true ↔ Suitable f e u x := by
  simp [directed,Suitable,and_assoc]

def waiting (f : File) (xs : Log) (e : Pair) (u : Moment) :=
  xs.all fun x => !(directed f e u x && (start e).earlier x.address.whenAt)

def Pending (f : File) (xs : Log) (e : Pair) (u : Moment) :=
  ∀ x ∈ xs, Suitable f e u x → (start e).earlier x.address.whenAt = false

theorem waiting_iff (f xs e u) : waiting f xs e u = true ↔ Pending f xs e u := by
  have z (a b : Bool) : (!(a && b)) = true ↔ (a = true → b = false) := by
    cases a <;> cases b <;> simp
  simp only [waiting,Pending,List.all_eq_true,z,directed_iff]

def apart (f : File) (xs : Log) (u : Moment) :=
  (pairs f).all fun e =>
    !(held f e u).isSome || xs.all fun x =>
      !directed f e u x || x.address.whenAt != start e

def Ordered (f : File) (xs : Log) (u : Moment) :=
  ∀ e ∈ pairs f, Active f e u → ∀ x ∈ xs, Suitable f e u x → x.address.whenAt ≠ start e

theorem apart_iff (f xs u) : apart f xs u = true ↔ Ordered f xs u := by
  have active (e) : (held f e u).isSome = true ↔ Active f e u := by
    have o (p : Option Nat) : p.isSome = true ↔ ∃ n, p = some n := by cases p <;> simp
    simp [o,held_iff]
  have orImp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> simp
  simp only [apart,Ordered,List.all_eq_true,orImp,active,directed_iff,bne_iff_ne]



def asOf (f : File) (xs : Log) (u : Moment) : Delay.Calendar :=
  {calendar f with barriers:=
    ((pairs f).filter (fun e => waiting f xs e u)).filterMap (interval f)}

def Shielded (f : File) (xs : Log) (i : Nat) (u : Moment) :=
  ∃ e ∈ pairs f, Active f e u ∧ Within f e i ∧ Pending f xs e u

theorem member (f xs u z) :
    z ∈ (asOf f xs u).barriers ↔
      ∃ e, (e ∈ pairs f ∧ Pending f xs e u) ∧ interval f e = some z := by
  simp only [asOf,Forfeit.mapped,List.mem_filter,waiting_iff]

theorem creditor (f xs u i) :
    Delay.creditor (asOf f xs u) i u = true ↔ Shielded f xs i u := by
  rw [Delay.creditor,Bool.and_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨_,z,m,k⟩
    obtain ⟨e,⟨p,w⟩,g⟩ := (member ..).mp m
    obtain ⟨a,o⟩ := (Bool.and_eq_true ..).mp k
    exact ⟨e,p,(live_iff ..).mp ⟨z,g,o⟩,(units_iff g i).mp a,w⟩
  rintro ⟨e,m,live,y,w⟩
  obtain ⟨z,g,o⟩ := (live_iff ..).mpr live
  have old : Shield f i u := ⟨e,(pairs_iff ..).mp m,live,y⟩
  have hi := ((Bool.and_eq_true ..).mp ((creditor_iff ..).mpr old)).1
  exact ⟨hi,z,(member ..).mpr ⟨e,⟨m,w⟩,g⟩,(Bool.and_eq_true ..).mpr ⟨(units_iff g i).mpr y,o⟩⟩

theorem paused (f xs u i) :
    Delay.paused (asOf f xs u) i u = true ↔ Shielded f xs i u := by
  rw [Delay.paused,List.any_eq_true]
  constructor
  · rintro ⟨z,m,k⟩
    obtain ⟨e,⟨p,w⟩,g⟩ := (member ..).mp m
    obtain ⟨⟨a,o⟩,_⟩ := (by simpa only [Bool.and_eq_true] using k :
      (Delay.affects f.debt i z = true ∧ Delay.ongoing z u = true) ∧ Delay.excuse z = true)
    exact ⟨e,p,(live_iff ..).mp ⟨z,g,o⟩,(units_iff g i).mp a,w⟩
  rintro ⟨e,m,live,y,w⟩
  obtain ⟨z,g,o⟩ := (live_iff ..).mpr live
  have ex : Delay.excuse z = true := by
    rw [← ((interval_iff ..).mp g).2.2]
    rfl
  exact ⟨z,(member ..).mpr ⟨e,⟨m,w⟩,g⟩,
    (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨(units_iff g i).mpr y,o⟩,ex⟩⟩

def Due (f : File) (i : Nat) (u : Moment) :=
  (i < f.debt.units ∧ (f.paid.what.units ≤ i ∨ u.earlier f.paid.time = true)) ∧
    f.due.earlier u = true

theorem debtor (f xs u i) :
    Delay.lateDebt (asOf f xs u) i u = true ↔ Due f i u ∧ ¬ Shielded f xs i u := by
  have o : Delay.openAt (asOf f xs u) i u = Delay.openAt (calendar f) i u := rfl
  simp only [Due,Delay.lateDebt,Delay.late,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,
    o,open_paid,Bool.not_eq_true',← Bool.not_eq_true (b:=Delay.paused (asOf f xs u) i u),
    paused,and_assoc]
  rfl

def inspect (s : Story) (xs : Log) (u : Moment) (i : Nat) : Option Result :=
  if apart s.file xs u then
    (read s u i).map fun z =>
      {z with
        creditorLate:=Delay.creditor (asOf s.file xs u) i u
        debtorLate:=Delay.lateDebt (asOf s.file xs u) i u}
  else none

def Findings (s : Story) (xs : Log) (u : Moment) (i : Nat) (z : Result) :=
  Admissible s.file ∧ s.file.paid.time.through u = true ∧ u.through s.file.cut = true ∧
  Ordered s.file xs u ∧
  z.money = account s.file u ∧ z.exposed = risk s.file u ∧ z.originalHeld = retained s.file u ∧
  z.received = arrivals s u ∧ z.overclaims = repeated s u ∧
  (z.creditorLate = true ↔ Shielded s.file xs i u) ∧
  (z.debtorLate = true ↔ Due s.file i u ∧ ¬ Shielded s.file xs i u)

theorem inspect_iff (s xs u i z) : inspect s xs u i = some z ↔ Findings s xs u i z := by
  unfold inspect Findings
  split
  · rename_i h
    have ord := (apart_iff ..).mp h
    constructor
    · intro v
      cases e : read s u i with
      | none => rw [e] at v; contradiction
      | some y =>
        obtain ⟨a,b,c,rfl⟩ := (read_iff ..).mp e
        simp only [e,Option.map,Option.some.injEq] at v
        subst z
        exact ⟨a,b,c,ord,rfl,rfl,rfl,rfl,rfl,creditor ..,debtor ..⟩
    · rintro ⟨a,b,c,_,m,n,o,p,q,r,t⟩
      rw [(read_iff s u i _).mpr ⟨a,b,c,rfl⟩]
      rw [← creditor] at r
      rw [← debtor] at t
      have r' := (Bool.eq_iff_iff ..).mpr r
      have t' := (Bool.eq_iff_iff ..).mpr t
      cases z
      simp only at m n o p q r' t'
      simp [m,n,o,p,q,r',t']
  · rename_i h
    simp [mt (apart_iff ..).mpr h]

theorem old (s u i) : inspect s [] u i = read s u i := by
  have all (p : List Pair) : p.filter (fun _ => true) = p := by
    induction p <;> simp_all
  have k : asOf s.file [] u = calendar s.file := by simp [asOf,waiting,all,calendar]
  have a : apart s.file [] u = true := by simp [apart]
  rw [inspect,if_pos a,k]
  cases h : read s u i with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,rfl⟩ := (read_iff ..).mp h
    rfl

end Dogma.RetryPaper.Readiness
