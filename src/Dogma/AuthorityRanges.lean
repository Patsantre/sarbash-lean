import Dogma.WaitingScopedRun




set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share.Ranges
open Company (Notice)
open Redress.Delay (Part)



abbrev Sheet := List (Option Part)

inductive Reading where
  | whole
  | portions (divisible : Evidence) (sheet : Notice → Sheet)

def valid (size : Nat) (xs : Sheet) :=
  !xs.isEmpty && xs.all fun x => x.any (·.fits size)

def Valid (size : Nat) (xs : Sheet) :=
  xs ≠ [] ∧ ∀ x ∈ xs, ∃ p : Part, x = some p ∧ p.lo < p.hi ∧ p.hi ≤ size

theorem valid_iff (size xs) : valid size xs = true ↔ Valid size xs := by
  have h (x : Option Part) :
      x.any (·.fits size) = true ↔ ∃ p : Part, x = some p ∧ p.lo < p.hi ∧ p.hi ≤ size := by
    cases x <;> simp [Option.any,Part.fits]
  cases xs <;> simp only [valid,Valid,List.all_eq_true,h,Bool.and_eq_true] <;> simp [List.isEmpty]

def hits (r : Reading) (n : Nat) (a : Notice) : Bool :=
  match r with
  | .whole => true
  | .portions _ d => (d a).any fun x => x.any (·.covers n)

def Hits (r : Reading) (n : Nat) (a : Notice) : Prop :=
  match r with
  | .whole => True
  | .portions _ d => ∃ p : Part, some p ∈ d a ∧ p.lo ≤ n ∧ n < p.hi

theorem hits_iff (r n a) : hits r n a = true ↔ Hits r n a := by
  cases r with
  | whole => exact iff_of_true rfl trivial
  | portions b d =>
    simp only [hits,Hits,List.any_eq_true]
    constructor
    · rintro ⟨x,m,h⟩
      cases x with
      | none => contradiction
      | some p => exact ⟨p,m,of_decide_eq_true h⟩
    · rintro ⟨p,m,h⟩
      exact ⟨some p,m,decide_eq_true h⟩



def complete (r : Reading) (f : File) (t : Moment) :=
  match r with
  | .whole => true
  | .portions b d => b == Evidence.yes && f.notices.all fun a =>
      !Scope.counts f t a || valid f.p.bond.units (d a)

def Complete (r : Reading) (f : File) (t : Moment) :=
  match r with
  | .whole => True
  | .portions b d => b = Evidence.yes ∧
      ∀ a ∈ f.notices, Reply f t a → Valid f.p.bond.units (d a)

theorem complete_iff (r f t) : complete r f t = true ↔ Complete r f t := by
  cases r with
  | whole => exact iff_of_true rfl trivial
  | portions b d =>
    have h (a : Notice) :
        (!Scope.counts f t a || valid f.p.bond.units (d a)) = true ↔
        (Reply f t a → Valid f.p.bond.units (d a)) := by
      rw [←Scope.counts_iff,←valid_iff]
      cases Scope.counts f t a <;> simp
    simp only [complete,Complete,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,h]


def focus (r : Reading) (f : File) (n : Nat) : File :=
  match r with
  | .whole => f
  | .portions b d => {f with notices := f.notices.filter (hits (.portions b d) n)}



def Confirmed (r : Reading) (f : File) (n : Nat) (t : Moment) :=
  ∃ a ∈ f.notices, Hits r n a ∧ Reply f t a

theorem confirmed_iff (r f n t) :
    received (focus r f n) t = true ↔ Confirmed r f n t := by
  rw [reply_iff]
  cases r <;> simp [focus,Confirmed,Hits,List.mem_filter,hits_iff,Reply,and_assoc]

def Entitled (r : Reading) (f : File) (n : Nat) (t : Moment) :=
  f.basis = .document ∧ Face f t ∧ f.p.lawException = false ∧
    f.p.handedByPrincipal = false ∧ f.p.named ∉ f.p.agreementNames ∧ ¬Confirmed r f n t

theorem right_iff (r f n t) : Right (focus r f n) t ↔ Entitled r f n t := by
  rw [Right,←reply_iff,confirmed_iff]
  cases r <;> rfl

theorem keep (r f n t u) (later : t.through u = true) (h : Confirmed r f n t) :
    Confirmed r f n u := by
  rw [←confirmed_iff] at h ⊢
  exact keepReply _ _ _ _ later (fun _ m => m) h


theorem since (r f n t u) (first : First (focus r f n) u) :
    Confirmed r f n t ↔ u.through t = true := by
  rw [←confirmed_iff,first_iff _ _ _ first]


def legacy : Scope.Reading → Reading
  | .whole => .whole
  | .portions b d => .portions b fun a => [(d a).map fun u => ⟨u.1,u.2⟩]

theorem legacyFocus (v f n) : focus (legacy v) f n = Scope.focus v f n := by
  cases v with
  | whole => rfl
  | portions b d =>
    have h : hits (legacy (.portions b d)) n = Scope.relevantTo (.portions b d) n := by
      funext a
      cases e : d a <;> simp [legacy,hits,Scope.relevantTo,e,Option.any,Part.covers]
    exact congrArg (fun g => {f with notices := f.notices.filter g}) h

theorem legacyComplete (v f t) : complete (legacy v) f t = Scope.described v f t := by
  cases v with
  | whole => rfl
  | portions b d =>
    have h (a : Notice) :
        valid f.p.bond.units [(d a).map fun u => ⟨u.1,u.2⟩] =
          (d a).any (fun u => decide (u.1 < u.2 ∧ u.2 ≤ f.p.bond.units)) := by
      cases d a <;> simp [valid,Option.any,Part.fits,List.isEmpty]
    simp only [complete,legacy,Scope.described,h]


structure Same (r s : Reading) : Prop where
  inputs : ∀ f t, Complete r f t ↔ Complete s f t
  cover : ∀ n a, Hits r n a ↔ Hits s n a

theorem Same.check {r s} (h : Same r s) (f t) : complete r f t = complete s f t := by
  apply Bool.eq_iff_iff.mpr
  rw [complete_iff,complete_iff,h.inputs]

theorem Same.filtered {r s} (h : Same r s) (f n) : focus r f n = focus s f n := by
  have aux (v) : focus v f n = {f with notices := f.notices.filter (hits v n)} := by
    cases v with
    | portions => rfl
    | whole =>
      have eq : f.notices.filter (hits .whole n) = f.notices := by
        induction f.notices <;> simp_all [hits]
      rw [eq]; rfl
  have eq : hits r n = hits s n := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [hits_iff,hits_iff,h.cover]
  rw [aux r,aux s,eq]


theorem byMembership (b) (d e : Notice → Sheet)
    (h : ∀ a x, x ∈ d a ↔ x ∈ e a) : Same (.portions b d) (.portions b e) := by
  have nonempty (a) : d a ≠ [] ↔ e a ≠ [] := by
    have aux (xs : Sheet) : xs ≠ [] ↔ ∃ x, x ∈ xs := by cases xs <;> simp; exact ⟨_,.inl rfl⟩
    simp only [aux,h]
  constructor
  · intro f t
    simp only [Complete,Valid,nonempty,h]
  · intro n a
    simp only [Hits,h]

theorem duplicate (b) (d : Notice → Sheet) :
    Same (.portions b (fun a => d a ++ d a)) (.portions b d) := by
  apply byMembership
  intro a x
  have union (us vs : Sheet) : x ∈ us ++ vs ↔ x ∈ us ∨ x ∈ vs := by
    induction us <;> simp_all [or_assoc]
  simp only [union,or_self]

end Dogma.Verification.CitizenWait.Share.Ranges
