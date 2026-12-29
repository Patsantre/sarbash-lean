import Dogma.RefusedPrice
set_option autoImplicit false
namespace Dogma.Deposit.Price

theorem original (r p xs t s) (h : hear r p xs t=some (.lodged s)) :
    excused r.original=true ∧
    directEnd r.original.atPlace.claim r.original.payment t r.original.accepted=false ∧
    ∃ d, seen p t=some d ∧ r.original.payment.time.earlier d.receipt.time=true ∧
      r.original.payment.uid≠d.receipt.uid ∧
      directEnd r.original.atPlace.claim d.receipt t true=false ∧
      (settled (file r d) s=0 ↔ s=.out .buyer) := by
  obtain ⟨_,d,k,diff,_,_,w⟩ := (depositedAt ..).mp h
  have why : Statutory (file r d) := by
    rcases w.1.1 with q|⟨_,_,_,p,n,_⟩
    · exact q
    · cases n
  obtain ⟨_,_,i,_,kind,g⟩ := why
  have tag : i=.delay := by simpa [file] using kind
  subst i
  change (excused r.original && r.original.payment.time.earlier d.receipt.time &&
    r.ends.all (d.receipt.time.earlier ·))=true at g
  obtain ⟨⟨a,b⟩,_⟩ := (Bool.and_eq_true ..).mp g |>.imp_left (Bool.and_eq_true ..).mp
  have no := ((shield _).mp a).2.2.2.2.2.2
  exact ⟨a,by simp [directEnd,no],d,k,b,diff,
    routes_disjoint (file r d) d t xs s true w,reversed_iff (file r d) d xs t s w⟩

def credited (b : Bond) : State → Nat
  | .paid => b.units
  | .outstanding => 0
  | .lodged p => if p.restored then 0 else b.units

def left (r : Route) (p : Option Contribution) (xs : Tape) (t : Moment) :=
  (hear r p xs t).map fun s => r.original.atPlace.claim.units-credited r.original.atPlace.claim s

theorem remnant (r p xs t s) (h : hear r p xs t=some s) :
    let b := r.original.atPlace.claim
    credited b s≤b.units ∧
    left r p xs t=some (if s=.outstanding ∨ s=.lodged (.out .buyer) then b.units else 0) := by
  intro b
  cases s with
  | paid => simp [left,h,credited]
  | outstanding => simp [left,h,credited,b]
  | lodged z =>
    cases z with
    | held => simp [left,h,credited,Phase.restored]
    | out a => cases a <;> simp [left,h,credited,Phase.restored,b]

namespace Tests
open Deposit.Trials

def direct (b : Bool) : Route := ⟨offer b,notary,none⟩
def r := direct false
def d := tender money
def one := endDay 8
def back := splitPath money .buyer
def paid := splitPath money .seller

theorem sameDebt :
    left (direct true) none [] one=some 0 ∧
    left r none [] one=some 100 ∧
    left r (some d) [] ⟨5,0⟩=some 100 ∧
    left r (some {d with accepted:=false}) [] one=some 100 ∧
    left r (some d) [] moment=some 0 ∧
    left r (some d) back ⟨8,2⟩=some 0 ∧
    left r (some d) back ⟨8,3⟩=some 100 ∧
    left r (some d) paid ⟨8,3⟩=some 0 ∧
    left r (some d) (back ++ [disburse money .seller 4]) one=none := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    left (direct true) (some d) [] one=none ∧
    left {r with ends:=some moment} (some d) [] one=none ∧
    left {r with ends:=some ⟨5,2⟩} (some d) [] one=some 0 ∧
    left r (some {d with receipt:={d.receipt with uid:=50}}) [] one=none ∧
    left r (some {d with receipt:={d.receipt with time:=⟨4,2⟩}}) [] one=none ∧
    left r (some {d with forWhom:=4}) [] one=none ∧
    left {r with office:=judicial false} (some d) [] one=none ∧
    left r (some d) [{advise money with uid:=50}] one=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Deposit.Price
