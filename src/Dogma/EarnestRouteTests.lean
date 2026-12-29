import Dogma.EarnestRoute
import Dogma.EarnestVariationTests
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Earnest.Right.Clause.Route

theorem once (x b breach t d p r k i xs z) (h : resolve x b breach t d p r k i xs=some z)
    (u v : Record) (a : u ∈ xs) (g : v ∈ xs) (cu : u.time.through t=true) (cv : v.time.through t=true)
    (m : select .deposit p u=true) (n : select .loss p v=true) : u.uid≠v.uid := by
  intro same
  have unique := (complete ..).mp h |>.2.1
  have e := Trace.unique_id unique (List.mem_filter.mpr ⟨a,cu⟩) (List.mem_filter.mpr ⟨g,cv⟩) same
  subst v
  exact separate p u ⟨m,n⟩

theorem back (x b breach t d p r k i y) (h : altered x b breach t d p r k i=some y)
    (w : Item Wire) (ok : matchesAct b y t w=true) :
    w.what.payer=x.payment.recipient ∧ w.what.receiver=x.payment.payer := by
  obtain ⟨a,g,_⟩ := parties x b breach t d p r k i y h
  obtain ⟨_,_,s,v,_⟩ := (counted ..).mp ok
  exact ⟨s.trans a,v.trans g⟩

namespace Tests
open Right.Example (buyer seller cut part)
open Clause.Example (before halfPrice smaller)
open Paper.Example (basket)
def give (u : Purpose) (i a b n : Nat) : Record := ⟨i,7,⟨8,3+i⟩,u,⟨4,a,b,n,true,true⟩⟩
def pay (i n : Nat) := give .deposit i 2 1 n
def loss (i n : Nat) := give .loss i 1 2 n
def owing : Account := ⟨1,2,⟨5,5,0⟩,5,2,1⟩
def noneLost := {buyer with damages:=0}
def run (b : Incident) (xs : Tape) (k := Base.original) (i := IntentFinding.absence) :=
  resolve basket b ⟨8,3⟩ cut cut halfPrice .author k i xs

theorem reversal :
    before noneLost halfPrice .original .absence=some {owing with extra:=0} ∧
    due {owing with extra:=0}=5 ∧
    actual noneLost {owing with extra:=0} cut [part 1 5]=5 ∧
    actual noneLost {owing with extra:=0} cut [read (give .deposit 1 1 2 5)]=0 ∧
    run noneLost [pay 1 5]=some ⟨{owing with extra:=0},5,0,0,0⟩ ∧
    run noneLost [give .deposit 1 1 2 5]=some ⟨{owing with extra:=0},0,5,0,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem cross :
    run buyer []=some ⟨owing,0,5,0,5⟩ ∧
    run buyer [pay 1 2,loss 2 5]=some ⟨owing,2,3,5,0⟩ ∧
    run buyer [pay 1 2,loss 2 5,pay 3 3]=some ⟨owing,5,0,5,0⟩ ∧
    run buyer [pay 1 5,give .deposit 2 1 2 5]=some ⟨owing,5,0,0,5⟩ ∧
    run buyer [pay 1 5,{loss 2 5 with uid:=1}]=none ∧
    run buyer [loss 2 5,pay 1 5]=none ∧
    run buyer [pay 1 6]=none ∧
    run buyer [pay 1 5,loss 2 5] .reduced=some ⟨{owing with extra:=10},5,0,5,5⟩ ∧
    run buyer [] .original .intentional=some ⟨Right.Example.kept,0,0,0,5⟩ ∧
    run buyer [] .openQuestion=none := by
  repeat' first | apply And.intro | rfl

theorem sellerPays :
    run seller [pay 1 15]=some ⟨smaller,15,0,0,5⟩ ∧
    run seller [pay 1 10,give .loss 2 2 1 5]=some ⟨smaller,10,5,5,0⟩ ∧
    run seller [pay 1 10,give .deposit 2 2 1 5]=some ⟨smaller,15,0,0,5⟩ ∧
    run seller [pay 1 15,loss 2 5]=some ⟨smaller,15,0,0,5⟩ ∧
    run seller [pay 1 15,give .loss 2 2 1 5]=some ⟨smaller,15,0,5,0⟩ := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Earnest.Right.Clause.Route
