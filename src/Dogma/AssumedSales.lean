import Dogma.AssumedRoll
import Dogma.AssumedAged



set_option autoImplicit false
namespace Dogma.Assumption.Defence.Price
open Obligations.DebtAssumption
open Obligations.ClaimTransfer (Entry)
inductive Series where | same | independent deriving DecidableEq
abbrev Paid := Entry Key (Posting Key Person Nat)
abbrev Delivered := Entry Key Nat
def related (f : Defence.File) (c : Time) {α : Type} (e : Entry Key α) :=
  e.right=f.agreement.ref.debt ∧ e.time.before f.debt.time=false ∧ c.before e.time=false

def data (f : Defence.File) (c : Time) {α : Type} (e : Entry Key α) :=
  e.right==f.agreement.ref.debt && !e.time.before f.debt.time && !c.before e.time

def agrees (k : Series) (x : Delivered) (y : Paid) :=
  k==.independent || x.id != y.id

def sound (f : Defence.File) (p : Bill) (c : Time) (k : Series) :=
  let ys := f.debt.carried ++ f.journal
  let r := f.agreement.ref
  f.debt.includeOpening && f.debt.claim.monetary &&
    p.contract==r.contract && p.debt==r.debt && p.currency==f.debt.claim.item &&
    p.exchange.provider==r.creditor && p.exchange.customer==r.original &&
    p.exchange.total .customer==f.debt.claim.quantity &&
    ys.all (data f c) && p.delivered.all (fun x =>
      data f c x && decide (0<x.event) && ys.all (agrees k x))

def Compatible (f : Defence.File) (p : Bill) (c : Time) (k : Series) :=
  let ys := f.debt.carried ++ f.journal
  let r := f.agreement.ref
  f.debt.includeOpening=true ∧ f.debt.claim.monetary=true ∧
    p.contract=r.contract ∧ p.debt=r.debt ∧ p.currency=f.debt.claim.item ∧
    p.exchange.provider=r.creditor ∧ p.exchange.customer=r.original ∧
    p.exchange.total .customer=f.debt.claim.quantity ∧
    (∀ y∈ys,related f c y) ∧
    ∀ x∈p.delivered,related f c x ∧ 0<x.event ∧ ∀ y∈ys, k=.independent ∨ x.id≠y.id

theorem paired (f p c k) : sound f p c k=true ↔ Compatible f p c k := by
  simp [sound,Compatible,data,related,agrees,List.all_eq_true,and_assoc]



def inspect (f : Defence.File) (r : Rights Key Person) (p : Option Bill)
    (c s : Time) (k : Series) (plead : Bool) : Except Problem View :=
  Roll.useCase f c (if p.any (fun x => !sound f x c k) then .error .scope else
    review f r p c s plead)

theorem auditAt (f r p c s k plead a) :
    (∃ v, inspect f r p c s k plead=.ok v ∧ v.hearing=some a) ↔
      Roll.AtDate f c ∧ ∃ x z w,p=some x ∧ Compatible f x c k ∧ raw f r p c s plead=.ok z ∧ z.hearing=some a ∧
        windows f x c s=.ok (.determined w,.determined w) ∧ w.last<c.day := by
  cases g : Roll.clear f c with
  | false => simp [inspect,Roll.useCase,g,←Roll.names]
  | true =>
    cases p with
    | none => simp [inspect,Roll.useCase,g,←Roll.names,Option.any,observed]
    | some x =>
      cases h : sound f x c k <;> simp [inspect,Roll.useCase,g,←Roll.names,Option.any,h,←paired,observed]

theorem origin (f r p c s k plead a)
    (h : ∃ v, inspect f r p c s k plead=.ok v ∧ v.hearing=some a) :
    ∃ x,p=some x ∧ Compatible f x c k ∧
      f.priceClaims (money x) c s plead=.ok a ∧
      ∃ q,f.incomingPrincipal r none c s (fun _ => id)=.ok q := by
  obtain ⟨_,x,z,w,m,n,j,b,_⟩ := (auditAt ..).mp h
  obtain ⟨_,u,v⟩ := (separated ..).mp j
  rw [m] at v
  simp [b] at v
  obtain ⟨_,w,rfl⟩ := v
  exact ⟨x,m,n,w,_,u⟩
end Dogma.Assumption.Defence.Price
