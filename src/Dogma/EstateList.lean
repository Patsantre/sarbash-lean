import Dogma.PromiseTitle
import Dogma.PromisePortfolio
import Dogma.EstatePrincipal
import Dogma.EventKeys





set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs
open Promise Promise.Portfolio
open Inheritance.File.Principal (inherited_iff)
structure Asset where
  portion : Key
  value : Nat
  deriving DecidableEq, Repr
structure Row where
  grant : Mortal.Assent
  assets : List Asset
  deriving DecidableEq, Repr
structure File where
  event : Mortal.Death
  shape : Mortal.Profile
  rows : List Row
  complete : Evidence
  verifiedTotal : Nat
  deriving DecidableEq, Repr

def keys : List Row → List Key
  | [] => []
  | r::rs => r.assets.map Asset.portion ++ keys rs

def usable (r : Row) := r.grant.value-r.grant.consumed
def limits (f : File) := f.rows.map usable
def estate (f : File) := total (limits f)
def account (x : DebtBalance) (f : File) : Mortal.Case :=
  ⟨x.principal,f.shape,.debtor,f.event,[]⟩
def came (x : DebtBalance) (r : Row) := {x.principal with debtor:=r.grant.heir}

def real (c : Cover) (x : DebtBalance) (a : Moment) (f : File) (r : Row) :=
  r.grant.heir != c.guaranty.surety &&
  total (r.assets.map Asset.value)==r.grant.value &&
  Mortal.enforce (account x f) r.grant a a true false false ==
    some (came x r,.separate,min x.principal.units (usable r))

def listed (c : Cover) (x : DebtBalance) (a : Moment) (f : File) :=
  f.complete==.yes && decide (f.rows≠[]) &&
  EventKeys.distinct (f.rows.map (fun r => r.grant.heir)) && EventKeys.distinct (keys f.rows) &&
  total (f.rows.map (fun r => r.grant.value))==f.verifiedTotal &&
  x.file.born.earlier f.event.happened && c.signed.earlier f.event.happened &&
  x.due==x.principal.units && c.spent==0 && x.component==.principal &&
  c.guaranty.route==.solidary && c.guaranty.id != x.principal.key &&
  Mortal.permits f.shape .creditor .singular && f.rows.all (real c x a f)

def openCase (c : Cover) (x : DebtBalance) (a : Moment) (f : File) :=
  if listed c x a f then recover c x a else none

theorem noSpend (c x a f) (ok : listed c x a f=true) :
    x.due=x.principal.units ∧ c.spent=0 := by
  simp only [listed,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  exact ⟨ok.2.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2.2.1⟩

theorem independent (c x a f r) :
    openCase c x a f=some r ↔ listed c x a f=true ∧
      Within c x a ∧ 0<amount (prepare c x a) x.due ∧
      r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,x.file.debt.key,
        .money x.currency,amount (prepare c x a) x.due⟩ := by
  cases k : listed c x a f <;> simp [openCase,k,recover_iff]

theorem changeOfAssets (c x a f g) (k : listed c x a f=true) (l : listed c x a g=true) :
    openCase c x a f=openCase c x a g := by simp [openCase,k,l]

theorem each (c x a f) (h : listed c x a f=true) :
    EventKeys.Unique (f.rows.map (fun r => r.grant.heir)) ∧ EventKeys.Unique (keys f.rows) ∧
    ∀ r ∈ f.rows, Mortal.Accepted f.event r.grant a a ∧
      Mortal.acquire (account x f) r.grant a a true=some (came x r) ∧
      Mortal.enforce (account x f) r.grant a a true false false=
        some (came x r,.separate,min x.principal.units (usable r)) ∧
      r.grant.heir≠c.guaranty.surety ∧ r.grant.heir≠x.principal.creditor := by
  simp only [listed,Bool.and_eq_true,EventKeys.distinct_iff,List.all_eq_true,and_assoc] at h
  obtain ⟨_,_,p,k,_,_,_,_,_,_,_,_,_,allRows⟩ := h
  refine ⟨p,k,?_⟩
  intro r mem
  have g := allRows r mem
  simp only [real,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at g
  obtain ⟨acc,apart,_⟩ := (Mortal.recovery ..).mp g.2
  obtain ⟨_,_,admitted,_⟩ := (Mortal.entitled ..).mp acc
  exact ⟨admitted,acc,g.2,g.1.1,apart⟩

theorem poolBound (c x a f) (h : listed c x a f=true) :
    estate f+total (f.rows.map (fun r => r.grant.consumed))=f.verifiedTotal := by
  have q := (each _ _ _ _ h).2.2
  simp only [listed,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  rw [←h.2.2.2.2.1]
  unfold estate limits
  have lim (r) (m : r∈f.rows) : r.grant.consumed≤r.grant.value :=
    (q r m).1.2.2.2.2.2.2.2.2.2
  clear q h
  generalize f.rows=rs at *
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have b := lim r (List.mem_cons_self ..)
    have z := ih (fun a m => lim a (List.mem_cons_of_mem _ m))
    simp only [List.map,total,usable]
    omega
end Dogma.Personal.Transfer.Heirs
