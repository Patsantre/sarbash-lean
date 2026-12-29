import Dogma.HistoryBenefitsUse
import Dogma.ForfeitFile



set_option autoImplicit false
namespace Dogma.Personal.Transfer.HistoryBenefits

theorem not_capital (b : Collateral.Case) (m : Material) (p : 0<b.paid.penalty) :
    acquire b m=none := by
  cases e : acquire b m with
  | none => rfl
  | some s =>
    have eq := ((acquire_iff ..).mp e).1.2.2.2.1
    rw [eq] at p
    cases p

namespace Charges
open Forfeit.Law.File (Page Measured fits fits_iff)
open Forfeit.Law.File.Source (Basis issue canClaim Due)
open Obligations.Penalty (Selected)



def single (x : Page) : Option (Option Basis) :=
  match x.papers.law,x.papers.draft with
  | some _, none => some (some .law)
  | none, some _ => some (some .agreement)
  | none, none => some none
  | _, _ => none

def Sole (x : Page) : Basis → Prop
  | .law => (∃ s, x.papers.law=some s) ∧ x.papers.draft=none
  | .agreement => x.papers.law=none ∧ ∃ a, x.papers.draft=some a

theorem single_iff (x k) : single x=some (some k) ↔ Sole x k := by
  cases k <;> cases a : x.papers.law <;> cases b : x.papers.draft <;>
    simp [single,Sole,a,b]

def assessOne (x : Page) (k : Basis) : Option (Selected × Nat) := do
  let v ← issue x k
  let z := v.tariff.scaledAt x.incident.base
  if fits x ∧ x.calendar.debt.object=.money x.papers.coin ∧ z%10000=0 then
    some (v,z/10000)
  else none

def Charge (x : Page) (k : Basis) (v : Selected) (n : Nat) : Prop :=
  Due x k v ∧ Measured x ∧ x.calendar.debt.object=.money x.papers.coin ∧
  v.tariff.scaledAt x.incident.base=n*10000

theorem one_iff (x k v n) : assessOne x k=some (v,n) ↔ Charge x k v n := by
  simp only [assessOne,bind,Option.bind_eq_some,Charge,canClaim,←fits_iff]
  constructor
  · rintro ⟨s,h,e⟩
    split at e
    · next a =>
      cases e
      exact ⟨h,a.1,a.2.1,by omega⟩
    · cases e
  · rintro ⟨h,c,d,g⟩
    exact ⟨v,h,by rw [if_pos ⟨c,d,by omega⟩]; congr 2; omega⟩

def charge (x : Page) : Option (Option Selected × Nat) :=
  match single x with
  | none => none
  | some none => some (none,0)
  | some (some k) => (assessOne x k).map (fun p => (some p.1,p.2))

theorem charge_iff (x v n) : charge x=some (some v,n) ↔
    ∃ k, Sole x k ∧ Charge x k v n := by
  simp only [←single_iff,←one_iff]
  cases h : single x with
  | none => simp [charge,h]
  | some k =>
    cases k with
    | none => simp [charge,h]
    | some k =>
      cases e : assessOne x k with
      | none => simp [charge,h,e]
      | some p => cases p; simp [charge,h,e]

theorem source_iff {x v n} (ok : charge x=some (some v,n)) :
    (v.origin=.statute ↔ x.papers.law≠none) ∧
    (v.origin=.contract ↔ x.papers.draft≠none) := by
  obtain ⟨k,sole,⟨⟨g,_,q,_⟩,_⟩⟩ := (charge_iff ..).mp ok
  cases k with
  | law =>
    obtain ⟨s,p,_,_,rfl⟩ := (Forfeit.Law.File.Source.minimum ..).mp q
    simp [p,sole.2]
  | agreement =>
    obtain ⟨o,p,_,_,_,_,_,_,_,_,rfl⟩ := (Forfeit.Law.File.Source.direct ..).mp q
    simp [p,sole.1]

theorem bare_iff (x n) : charge x=some (none,n) ↔
    x.papers.law=none ∧ x.papers.draft=none ∧ n=0 := by
  cases a : x.papers.law <;> cases b : x.papers.draft <;>
    simp [charge,single,a,b,eq_comm (a:=n)]



def fine (x : Page) (v : Selected) (key n : Nat) :=
  Forfeit.debt (Forfeit.Law.File.Source.title x .delay v) key n

def Linked (x : Page) (f : Fund) (v : Selected) (n : Nat) : Prop :=
  let b := f.primary.b
  b.key≠x.calendar.debt.key ∧ b=fine x v b.key n ∧ f.secured=b ∧
  x.asOf.through f.move.date=true ∧ x.incident.file.breach.event.through f.primary.terms.due=true ∧
  f.primary.terms.due.through f.move.date=true ∧
  f.primary.terms.interestTerms=none ∧ f.primary.terms.security=none

instance (x f v n) : Decidable (Linked x f v n) := by unfold Linked; dsimp only; infer_instance

def account (f : Fund) (t : Moment) (n : Nat) : Collateral.Case :=
  ⟨.literal,f,⟨0,0,n,0,0⟩,⟨0,0,f.paid.attributed,0,0⟩,[],t⟩


def transfer (x : Page) (f : Fund) (t : Moment) : Option (Selected × Result) :=
  match charge x with
  | some (some v,n) =>
    if Linked x f v n then
      (Collateral.titleOf (account f t n)).map (fun z => (v,z))
    else none
  | _ => none

theorem transfer_iff (x f t v z) : transfer x f t=some (v,z) ↔
    ∃ k n, Sole x k ∧ Charge x k v n ∧ Linked x f v n ∧ Shift (account f t n) z := by
  constructor
  · intro h
    unfold transfer at h
    split at h
    · next u n e =>
      split at h
      · next l =>
        obtain ⟨k,a,b⟩ := (charge_iff ..).mp e
        cases c : Collateral.titleOf (account f t n) with
        | none => rw [c] at h; cases h
        | some y =>
          rw [c] at h
          cases h
          exact ⟨k,n,a,b,l,(shift_iff ..).mp c⟩
      · cases h
    · cases h
  · rintro ⟨k,n,a,b,l,s⟩
    have e := (charge_iff ..).mpr ⟨k,a,b⟩
    simp [transfer,e,l,(shift_iff ..).mpr s]

theorem limits {x f t v z} (ok : transfer x f t=some (v,z)) :
    z.successor.key≠x.calendar.debt.key ∧ z.successor.basis=.derived x.calendar.debt.key ∧
    z.successor.units=f.paid.attributed ∧
    (z.held+z.successor.units)*10000=v.tariff.scaledAt x.incident.base ∧
    (∀ m, acquire (account f t f.primary.b.units) m=none) := by
  obtain ⟨_,n,_,⟨_,measured,_,value⟩,link,_,_,law,sum,eq,_⟩ := (transfer_iff ..).mp ok
  have l : f.primary.b=fine x v f.primary.b.key n := link.2.1
  have amount : f.primary.b.units=n := congrArg Bond.units l
  have source : f.primary.b.basis=.derived x.calendar.debt.key := by
    have h : f.primary.b.basis=.derived x.incident.file.breach.debt.key := congrArg Bond.basis l
    rw [measured.1] at h
    exact h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,pos,_⟩,_⟩ := law
  change z.successor={f.primary.b with creditor:=f.i.surety,units:=f.paid.attributed} at eq
  change z.held+f.paid.attributed=f.primary.b.units at sum
  rw [eq]
  exact ⟨link.1,source,rfl,by simp only [sum,amount,value],fun m => not_capital _ m pos⟩

theorem without (x f t) (a : x.papers.law=none) (b : x.papers.draft=none) :
    charge x=some (none,0) ∧ transfer x f t=none := by
  have z := (bare_iff x 0).mpr ⟨a,b,rfl⟩
  exact ⟨z,by simp [transfer,z]⟩

end Charges
end Dogma.Personal.Transfer.HistoryBenefits
