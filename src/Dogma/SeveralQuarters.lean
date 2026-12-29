import Dogma.TeamCashTests
import Dogma.TeamVersionTests




set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Quarters
open Account

structure Term where
  number : Key
  surety : Person
  wording : Change
  deriving Repr, DecidableEq

structure File where
  debt : Bond
  share : Nat
  entries : List Term
  signs : List Sign
  opened : Moment
  payments : List Line
  cut : Moment
  complete : Bool
  deriving Repr, DecidableEq

def names (f : File) := f.entries.map Term.surety
def parts (f : File) := (names f).map fun i => Part.mk i f.share
def draft (f : File) (a : Term) : Form :=
  ⟨⟨f.debt,[a.surety],a.number⟩,[⟨a.surety,f.share⟩],true,a.wording⟩

def early (f : File) := f.signs.filter fun x => x.time.through f.opened
def pair (f : File) (a : Term) :=
  let d := draft f a
  accepts d f.signs f.opened f.debt.creditor && accepts d f.signs f.opened a.surety &&
  (early f).all (fun x =>
    !(Edition.key x.what.2 == Edition.key d) || x.what.2 == d)

def Both (f : File) (a : Term) :=
  let d := draft f a
  (∃ x ∈ f.signs, x.time.through f.opened=true ∧ x.deal=f.debt.deal ∧
    x.what=(f.debt.creditor,d)) ∧
  (∃ x ∈ f.signs, x.time.through f.opened=true ∧ x.deal=f.debt.deal ∧
    x.what=(a.surety,d)) ∧
  ∀ x ∈ early f, Edition.key x.what.2 = Edition.key d → x.what.2=d

theorem pair_iff (f a) : pair f a=true ↔ Both f a := by
  simp only [pair,Both,accepts,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,and_assoc]
  have same (a b : Deal × Key × Key) (p : Prop) : (¬a=b ∨ p) ↔ (a=b → p) := by
    constructor
    · exact fun h t => h.resolve_left (fun n => n t)
    · intro h
      by_cases e : a=b
      · exact .inr (h e)
      · exact .inl e
  simp [draft,same]

def regular (f : File) :=
  f.complete && f.entries.length==4 && decide (0<f.share) &&
  sum Part.face (parts f) == f.debt.units &&
  EventKeys.distinct (f.debt.debtor::f.debt.creditor::names f) &&
  EventKeys.distinct (f.entries.map Term.number) &&
  Trace.ordered (early f) && f.entries.all (pair f)

def Group (f : File) :=
  f.complete=true ∧ f.entries.length=4 ∧ 0<f.share ∧
  sum Part.face (parts f) = f.debt.units ∧
  EventKeys.Unique (f.debt.debtor::f.debt.creditor::names f) ∧
  EventKeys.Unique (f.entries.map Term.number) ∧ Trace.Admissible (early f) ∧
  ∀ a ∈ f.entries, Both f a

theorem group_iff (f) : regular f=true ↔ Group f := by
  simp [regular,Group,EventKeys.distinct_iff,Trace.ordered_iff,List.all_eq_true,
    pair_iff,and_assoc]

def free (f : File) := f.entries.all (fun a => a.wording == .silent)
def agrees (f : File) : Rule → Bool
  | .all => false
  | .each => free f
  | .overlap i => decide (i ∈ names f) &&
      f.entries.all (fun a => a.wording == .silent || a.wording == .common i)

def Reading (f : File) : Rule → Prop
  | .all => False
  | .each => ∀ a ∈ f.entries, a.wording=.silent
  | .overlap i => i ∈ names f ∧ ∀ a ∈ f.entries, a.wording=.silent ∨ a.wording=.common i

theorem agrees_iff (f r) : agrees f r=true ↔ Reading f r := by
  cases r <;> simp [agrees,Reading,free,List.all_eq_true]



def table (f : File) : Form :=
  ⟨⟨f.debt,names f,0⟩,parts f,true,.silent⟩

def allowed (f : File) (r : Rule) (ask : List Person) :=
  regular f && agrees f r && !ask.isEmpty &&
  ask.all (fun i => decide (i ∈ f.debt.debtor::names f)) &&
  checks (table f) f.signs f.opened f.cut r f.payments &&
  (parts f).all (fun z => decide (paid f.payments f.cut z.who ≤ z.face))

def request (f : File) (r : Rule) (ask : List Person) :=
  if allowed f r ask then some (capacity r f.debt.debtor ask
    (paid f.payments f.cut) (parts f)) else none

def Standing (f : File) (r : Rule) (ask : List Person) :=
  Group f ∧ Reading f r ∧ ask≠[] ∧
  (∀ i ∈ ask, i ∈ f.debt.debtor::names f) ∧
  Fair (table f) f.signs f.opened f.cut r f.payments ∧
  ∀ z ∈ parts f, paid f.payments f.cut z.who ≤ z.face

theorem allowed_iff (f r ask) : allowed f r ask=true ↔ Standing f r ask := by
  cases ask <;> simp [allowed,List.isEmpty,Standing,group_iff,agrees_iff,List.all_eq_true,fair_iff,and_assoc]

theorem request_iff (f r ask n) : request f r ask=some n ↔
    Standing f r ask ∧ capacity r f.debt.debtor ask (paid f.payments f.cut) (parts f)=n := by
  simp only [request,←allowed_iff]
  split <;> simp_all
end Dogma.Personal.Team.Book.Quarters
