import Dogma.OffsetTriangleTests
set_option autoImplicit false
namespace Dogma.Offset.Triangle
open Cession



def entitlement (v : Cut.Reading) (f : File) (t : Moment) : Option Evidence := do
  let s ← acquire f.price t
  let n := proposed f t 0 f.counter.b.units
  let right := permit v f s n t
  match right with
  | .yes => return Evidence.ofOption (some (close (start f s) n.what.amount).isSome)
  | other => return other

theorem witness (v : Cut.Reading) (f : File) (t : Moment) :
    entitlement v f t=some .yes ↔ possible v f t=true := by
  unfold entitlement possible post
  cases e : acquire f.price t with
  | none => simp [bind,Option.bind,e]
  | some s =>
    cases k : permit v f s (proposed f t 0 f.counter.b.units) t <;>
      cases h : close (start f s) (proposed f t 0 f.counter.b.units).what.amount <;>
      simp [bind,Option.bind,e,k,h,Moment.through,Evidence.ofOption]

def allocation (v : Cut.Reading) (r : Liability) (f : File) (t : Moment) (xs : List Key)
    (ok : Bool) : Option Evidence := do
  let e ← entitlement v f t
  match e with
  | .yes => return Evidence.ofOption (some (risk r f true xs ok))
  | other => return other

theorem independent (v : Cut.Reading) (r : Liability) (f : File) (t : Moment)
    (xs : List Key) (ok : Bool) :
    allocation v r f t xs ok=some .yes ↔
      possible v f t=true ∧ (r=.general ∨ ¬(ok=true ∧ f.counter.b.key ∈ xs)) := by
  rw [← witness]
  have h := risk_iff r f true xs ok
  cases w : entitlement v f t with
  | none => simp [allocation,w]
  | some a =>
    cases a <;> simp [allocation,w]
    cases k : risk r f true xs ok <;> simp [k,Evidence.ofOption] at h ⊢ <;> simp_all

namespace Trials
open Forms
theorem distinct :
    entitlement {} deal (day 20)=some .no ∧ entitlement {} prepay (day 20)=some .yes ∧
    allocation {} .accepted prepay (day 20) [9] true=some .no ∧
    allocation {} .general prepay (day 20) [9] true=some .yes ∧
    allocation {} .accepted (alternative [] false) (day 20) [9] true=some .unknown ∧
    entitlement {} (alternative [] false) (day 20)=some .unknown ∧
    entitlement {} (file 9 11 0 60 10) (day 20)=some .no ∧
    entitlement {} (file 9 10 9 60 10) (day 20)=some .conflict ∧
    entitlement {} {deal with price:={deal.price with permitted:=false}} (day 20)=none ∧
    event deal (statement 0)=none := by
  repeat' first | apply And.intro | rfl
def resp (pos : Nat) :=
  let initial := {deal.price.initial with terms:={deal.price.initial.terms with due:=⟨10,pos⟩}}
  let z := {deal with price:={deal.price with initial:=initial},mail:=mail [letter 20 ⟨10,1⟩]}
  bill {} z 40

theorem twoClocks :
    bill {} deal 40=some intact ∧ bill {} prepay 40=some full ∧
    bill {} {prepay with freeBefore:=false} 40=some intact ∧
    bill {view:=.words322} deal 40=some full ∧
    bill {view:=.list321} deal 40=some full ∧
    bill {view:=.codeStrict} deal 40=some full ∧
    bill {view:=.codeInclusive} deal 40=some full ∧
    resp 0=some full ∧ resp 1=some intact ∧ resp 2=some intact := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Offset.Triangle
