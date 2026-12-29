import Dogma.LossRows
import Dogma.GPair



set_option autoImplicit false
namespace Dogma.Plural.ShareBack
open Passive

def contribution (f : File) (p q : Person) (t endAt : Moment) (e : Step) :=
  match e.what.act with
  | .paid who recipient kind n =>
    if e.deal == f.deal && e.what.which == f.key && internal f .payers p q &&
        who == q && recipient == p && kind == f.object && t.earlier e.time && e.time.through endAt
    then n else 0
  | _ => 0

def repaid (f : File) (p q : Person) (t endAt : Moment) : List Step → Nat
  | [] => 0
  | e::es => contribution f p q t endAt e + repaid f p q t endAt es

theorem no_double (b : Debt) (p q : Person) (t endAt : Moment) (e : Step) (h : Frame b.file)
    (k : 0 < contribution b.file p q t endAt e) : event b e = none := by
  cases a : e.what.act <;> simp [contribution,a] at k
  split at k
  · next ok =>
    simp only [Bool.and_eq_true,beq_iff_eq,inside] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨_d,_key⟩,⟨m,_,_⟩⟩,_⟩,r⟩,_⟩,_⟩,_⟩ := ok
    have out := h.2.2.1 p m
    have z : b.file.group.holders.member p = false := by
      rw [←Bool.not_eq_true,Parties.member_iff]; exact out
    simp [event,a,r,external,z]
  · contradiction

theorem unique_account (f : File) (p q x y : Person) (t u : Moment) (e : Step)
    (h : 0 < contribution f p q t u e) (k : 0 < contribution f x y t u e) :
    p = x ∧ q = y := by
  cases a : e.what.act <;> simp [contribution,a] at h k
  split at h <;> split at k <;> simp_all [and_assoc] <;> omega

def cleanBefore (f : File) (p q : Person) (t : Moment) (es : List Step) :=
  !es.any (fun e => e.time.through t && e.deal == f.deal && e.what.which == f.key &&
    match e.what.act with
    | .paid who recipient kind n => who == q && recipient == p && kind == f.object && decide (0 < n)
    | _ => false)

def account (b : Debt) (p q : Person) (t u : Moment) (es : List Step)
    (expense : Evidence) (terms : Terms) : Option Account := do
  if effective b.file p t terms ≠ effective b.file p u terms then none else
  if !(t.through u && cleanBefore b.file p q t es) then none else
    let .costs xs ← calculate b p t es expense terms | none
    let face ← find xs q
    return settle face (repaid b.file p q t u es)

theorem account_iff (b : Debt) (p q : Person) (t u : Moment) (es : List Step)
    (expense : Evidence) (terms : Terms) (a : Account) :
    account b p q t u es expense terms = some a ↔
      effective b.file p t terms = effective b.file p u terms ∧
      (t.through u = true ∧ cleanBefore b.file p q t es = true) ∧ ∃ xs n, calculate b p t es expense terms = some (.costs xs) ∧
        find xs q = some n ∧ Balances n (repaid b.file p q t u es) a := by
  unfold account
  by_cases he : effective b.file p t terms = effective b.file p u terms
  case neg => simp [he]
  simp only [he,ne_eq,not_true_eq_false,ite_false,true_and]
  rw [←Bool.and_eq_true]
  cases (t.through u && cleanBefore b.file p q t es) <;> simp [bind,Option.bind_eq_some,← settle_iff]
  cases calculate b p t es expense terms with
  | none => simp
  | some v => cases v <;> simp [bind,Option.bind_eq_some]

theorem repaid_append (f : File) (p q : Person) (t u : Moment) (es ys : List Step) :
    repaid f p q t u (es++ys) = repaid f p q t u es + repaid f p q t u ys := by
  induction es with
  | nil => simp [repaid]
  | cons e es ih => simp [repaid,ih,Nat.add_assoc]

theorem residual (n x y : Nat) :
    (settle n (x+y)).openAmount = (settle n x).openAmount - y ∧
      (settle n (x+y)).credited = (settle n x).credited + min y (settle n x).openAmount := by
  simp [settle];omega

end Dogma.Plural.ShareBack
