import Dogma.TeamAct




set_option autoImplicit false
namespace Dogma.Personal.Team.Book
open Act

structure Part where
  who : Person
  face : Nat
  deriving DecidableEq, Repr

inductive Change where | silent | common (whose : Person) | other
  deriving DecidableEq, Repr

structure Form where
  header : Terms
  parts : List Part
  limited : Bool
  change : Change
  deriving DecidableEq, Repr

abbrev Sign := Item (Person × Form)

def sum (f : Part → Nat) : List Part → Nat
  | [] => 0
  | x::xs => f x + sum f xs

def proper (v : Form) :=
  v.parts.map Part.who == v.header.members &&
  v.parts.all (fun z => decide (0<z.face)) &&
  sum Part.face v.parts == v.header.debt.units

def accepts (v : Form) (xs : List Sign) (t : Moment) (i : Person) :=
  xs.any fun x => x.time.through t && x.deal==v.header.debt.deal && x.what==(i,v)

def project (x : Sign) : Word := ⟨x.uid,x.deal,x.time,(x.what.1,x.what.2.header)⟩

def united (v : Form) (xs : List Sign) (t : Moment) :=
  proper v && common v.header (xs.map project) t &&
  (v.header.debt.creditor::v.header.members).all (accepts v xs t)

theorem united_iff (v xs t) :
    united v xs t=true ↔
    v.parts.map Part.who=v.header.members ∧ (∀ z ∈ v.parts, 0<z.face) ∧
    sum Part.face v.parts=v.header.debt.units ∧
    Given v.header (xs.map project) t ∧
    ∀ i ∈ v.header.debt.creditor::v.header.members,
      ∃ x ∈ xs, x.time.through t=true ∧ x.deal=v.header.debt.deal ∧ x.what=(i,v) := by
  have h (i) : accepts v xs t i = true ↔
      ∃ x ∈ xs, x.time.through t=true ∧ x.deal=v.header.debt.deal ∧ x.what=(i,v) := by
    simp [accepts,List.any_eq_true,and_assoc]
  simp only [united,proper,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq,common_iff,h,and_assoc]

inductive Rule where | all | each | overlap (slot : Person)
  deriving DecidableEq, Repr

def read (v : Form) : Option Rule :=
  match v.change with
  | .silent => some (if v.limited then .each else .all)
  | .common p =>
    if v.limited && decide (p ∈ v.header.members) &&
      v.parts.all (fun z => v.parts.all fun y => z.face==y.face)
    then some (.overlap p) else none
  | .other => none

theorem defaultFull (v) : read v=some .all ↔ v.limited=false ∧ v.change=.silent := by
  cases v with
  | mk a b c d => cases c <;> cases d <;> simp [read] <;> split <;> simp

theorem defaultParts (v) : read v=some .each ↔ v.limited=true ∧ v.change=.silent := by
  cases v with
  | mk a b c d => cases c <;> cases d <;> simp [read] <;> split <;> simp

theorem exception (v p) : read v=some (.overlap p) ↔
    v.limited=true ∧ v.change=.common p ∧ p ∈ v.header.members ∧
    ∀ z ∈ v.parts, ∀ y ∈ v.parts, z.face=y.face := by
  cases v with
  | mk a b c d =>
    cases c <;> cases d <;> simp [read,List.all_eq_true]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩; exact ⟨h,rfl⟩

def access (r : Rule) (d : Person) (ask : List Person) (x : Part) :=
  ask.any fun i => i==d || match r with
    | .all => true
    | .each => i==x.who
    | .overlap p => p==x.who

theorem access_iff (r d ask x) :
    access r d ask x = true ↔
    ∃ i ∈ ask, i=d ∨ r=.all ∨ (r=.each ∧ i=x.who) ∨ r=.overlap x.who := by
  cases r <;> simp [access,List.any_eq_true]

def capacity (r : Rule) (d : Person) (ask : List Person) (paid : Person → Nat)
    (xs : List Part) :=
  sum (fun x => if access r d ask x then x.face-paid x.who else 0) xs

def onAccount (v : Form) (xs : List Sign) (t : Moment) (r : Rule) (ask : List Person)
    (paid : Person → Nat) :=
  let b := v.header.debt
  united v xs t && read v==some r && !ask.isEmpty &&
    ask.all (fun i => decide (i ∈ b.debtor::v.header.members)) &&
    v.parts.all (fun z => decide (paid z.who ≤ z.face))

def available (v : Form) (xs : List Sign) (t : Moment) (ask : List Person)
    (paid : Person → Nat) : Option Nat :=
  (read v).bind fun r => if onAccount v xs t r ask paid then
    some (capacity r v.header.debt.debtor ask paid v.parts) else none

def CanAsk (v : Form) (xs : List Sign) (t : Moment) (r : Rule) (ask : List Person)
    (paid : Person → Nat) :=
  united v xs t=true ∧ read v=some r ∧ ask≠[] ∧
    (∀ i ∈ ask, i ∈ v.header.debt.debtor::v.header.members) ∧
    (∀ z ∈ v.parts, paid z.who ≤ z.face)

theorem onAccount_iff (v xs t r ask paid) :
    onAccount v xs t r ask paid=true ↔ CanAsk v xs t r ask paid := by
  cases ask <;> simp [onAccount,CanAsk,List.all_eq_true,List.isEmpty,and_assoc]

theorem available_iff (v xs t ask paid n) :
    available v xs t ask paid=some n ↔
    ∃ r, CanAsk v xs t r ask paid ∧ n=capacity r v.header.debt.debtor ask paid v.parts := by
  simp only [available,Option.bind_eq_some]
  constructor
  · rintro ⟨r,_,e⟩; split at e
    · exact ⟨r,(onAccount_iff ..).mp (by assumption), (Option.some.inj e).symm⟩
    · cases e
  · rintro ⟨r,h,rfl⟩;exact ⟨r,h.2.1,if_pos ((onAccount_iff ..).mpr h)⟩

theorem covered (r d ask paid xs) (h : ∀ z ∈ xs, paid z.who ≤ z.face) :
    capacity r d ask paid xs + sum (fun z => paid z.who) xs ≤ sum Part.face xs := by
  induction xs with
  | nil => simp [capacity,sum]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have l := ih h.2
    simp only [capacity,sum] at *
    split <;> omega

theorem limit {v xs t ask paid n} (h : available v xs t ask paid = some n) :
    n + sum (fun z => paid z.who) v.parts ≤ v.header.debt.units := by
  obtain ⟨r,g,rfl⟩ := (available_iff ..).mp h
  rw [←((united_iff ..).mp g.1).2.2.1]
  exact covered _ _ _ _ _ g.2.2.2.2

theorem full (r d ask paid xs) (h : r=Rule.all ∧ ask≠[] ∨ d ∈ ask) :
    capacity r d ask paid xs = sum (fun x => x.face-paid x.who) xs := by
  have k (x) : access r d ask x=true := by
    apply (access_iff ..).mpr
    rcases h with ⟨p,w⟩|q
    · cases ask with
      | nil => contradiction
      | cons i is => exact ⟨i,by simp,Or.inr (Or.inl p)⟩
    · exact ⟨d,q,Or.inl rfl⟩
  simp [capacity,k]

theorem joint (v xs t ask paid) (l : v.limited=false) (s : v.change=.silent)
    (u : united v xs t=true) (h : ask≠[])
    (a : ∀ i ∈ ask, i ∈ v.header.debt.debtor::v.header.members)
    (b : ∀ z ∈ v.parts, paid z.who ≤ z.face) :
    available v xs t ask paid=some (sum (fun z => z.face-paid z.who) v.parts) :=
  (available_iff ..).mpr ⟨.all,⟨u,(defaultFull _).mpr ⟨l,s⟩,h,a,b⟩,
    (full _ _ _ _ _ (.inl ⟨rfl,h⟩)).symm⟩
end Dogma.Personal.Team.Book
