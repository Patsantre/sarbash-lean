import Dogma.CommissionCause
set_option autoImplicit false
namespace Dogma.ByLaw.Failure.Cause
open Assumption.Defence (Time)
open Obligations



def courses (x : File) (q : Evidence) (ts : List (Time × Time)) :=
  q.options.map fun pre =>
    (pre,ts.map fun t => inspectAt {x with beforeEntries:=pre} t.1 t.2)

theorem series (x q ts pre ys) :
    (pre,ys) ∈ courses x q ts ↔
      q.allows pre=true ∧
        (ts.map fun t => inspectAt {x with beforeEntries:=pre} t.1 t.2)=ys := by
  simp [courses,List.mem_map,Evidence.option_iff]
  exact ⟨fun ⟨_,a,h,b⟩ => h ▸ And.intro a b,fun ⟨a,b⟩ => ⟨_,a,rfl,b⟩⟩

theorem boundary (x t s) :
    (incoming x s).ledger.opening=x.opening ∧
    (caseAt x t s).debt.time=x.opening ∧
    (incoming x s).ledger.opensBeforeEntries=x.beforeEntries ∧
    (caseAt x t s).debt.includeOpening=x.beforeEntries ∧
    (caseAt x t s).debt.carried=[] ∧ (caseAt x t s).journal=x.deliveries := by
  cases h : switch x t s <;> simp [caseAt,h,outgoing,incoming]

theorem moneyRows (x t s) :
    (incoming x s).ledger.paymentRows t =
      ClaimTransfer.rowsThrough x.right.key x.opening t x.money x.beforeEntries := rfl

theorem workRows (x t s) :
    let d := caseAt x t s
    ClaimTransfer.rowsThrough d.ref.debt d.debt.time t (d.debt.carried ++ d.journal) d.debt.includeOpening =
      ClaimTransfer.rowsThrough x.duty.key x.opening t x.deliveries x.beforeEntries := by
  cases h : switch x t s <;> simp [caseAt,h,outgoing]

theorem within (x t s z b) (ok : inspectAt x t s=some (z,b)) :
    0<z.priceLeft ∧ z.priceLeft≤x.right.units ∧ 0<z.dutyLeft ∧ z.dutyLeft≤x.duty.units := by
  obtain ⟨_,run,e⟩ := Option.map_eq_some.mp ok
  cases e
  obtain ⟨_,a,_,_,r,_,_,_,k,p,q,rfl⟩ := (calculated ..).mp run
  have l : a.remaining + a.discharged=x.right.units := a.balanced
  have u := ((caseAt x t s).balanceBound _ _ _ _ k).1
  rw [(preserved ..).1] at u
  exact ⟨p,Nat.le.intro l,q,u⟩

end Dogma.ByLaw.Failure.Cause
