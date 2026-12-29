import Dogma.RenewalEffect



set_option autoImplicit false
namespace Dogma.Renewal.Supplement
structure Fields where
  place : Key
  other : List Key
  deriving Repr, DecidableEq
structure Change where
  first : Fields
  second : Fields
  deriving Repr, DecidableEq
structure Annex where
  main : Pact
  record : Change
  debtor : Change
  creditor : Change
  deriving Repr, DecidableEq

def consistent (f : Annex) := f.debtor==f.record && f.creditor==f.record
def applyTo (v : Reading) (f : Annex) (t : Moment) :=
  let p := f.main
  consistent f && available p t &&
    (sufficient v p.first p.second || (v==Reading.broad && f.record.first != f.record.second))

def SameAct (f : Annex) (t : Moment) :=
  f.debtor=f.record ∧ f.creditor=f.record ∧ Common f.main t

theorem broad (f t) : applyTo .broad f t=true ↔
    SameAct f t ∧ (Different f.main.first f.main.second ∨ f.record.first≠f.record.second) := by
  simp [applyTo,consistent,SameAct,common_iff,meaning,and_assoc]
theorem narrow (f t) : applyTo .strict f t=true ↔
    SameAct f t ∧ f.main.first.kind≠f.main.second.kind := by
  simp [applyTo,consistent,SameAct,common_iff,sufficient,and_assoc]

theorem prior (v f t) (h : consistent f=true) (k : f.record.first=f.record.second) :
    applyTo v f t=renew v f.main t := by simp [applyTo,renew,h,k]

theorem casesDiffer (f t) : applyTo .broad f t≠applyTo .strict f t ↔
    SameAct f t ∧ (Different f.main.first f.main.second ∨ f.record.first≠f.record.second) ∧
      f.main.first.kind=f.main.second.kind := by
  by_cases k : f.main.first.kind=f.main.second.kind
  · have t1 : applyTo .strict f t=false := by simp [applyTo,sufficient,k]
    rw [t1];simp [broad,k]
  have h := (bne_iff_ne ..).mpr k
  simp [applyTo,sufficient,another,h,k]

def positions (v : Reading) (f : Annex) (t : Moment) :=
  if applyTo v f t then enforce f.main .substituted else enforce f.main .original

theorem firstGone (v f t) :
    f.main.first.b.key ∉ (positions v f t).map (fun z => z.b.key) ↔ applyTo v f t=true := by
  cases h : applyTo v f t
  · simp [positions,h,enforce]
  have a : Common f.main t := by
    simp only [applyTo,Bool.and_eq_true,common_iff] at h
    exact h.1.2
  have b := a.2.2.2.1
  simp [positions,h,enforce,b]
end Dogma.Renewal.Supplement
