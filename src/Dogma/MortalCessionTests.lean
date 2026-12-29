import Dogma.MortalCession
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace Dogma.Mortal.Creditor.Tests
open Mortal.Tests (assent now day loan named special right author)
def r := Cession.Trials.claim 10
def see (x : Assent) (f := right) (k := r) (t := now) (d := now) :=
  (review f k x t d true false false).map fun y =>
    (y.1.acquired.b.creditor,y.1.acquired.b.units,y.1.prior.b.units,y.2)
theorem rights :
    see (assent 3 6)=some (6,7,0,.separate) ∧
    see (assent 3 2)=some (2,7,0,.gone) ∧
    see (assent 3 6) right r (day 5) (day 5)=none ∧
    see (assent 3 6) right r (day 5) (day 6)=some (6,7,0,.separate) ∧
    see {assent 3 6 with accepted:=false}=none ∧
    see (assent 3 6) right {r with b:={loan 10 with source:=12}}=none ∧
    see (assent 3 6) right {r with char:=.bodily}=none ∧
    see (assent 3 6) {right with shape:={right.shape with creditor:=named}} {r with char:=.bodily}=none ∧
    see (assent 3 6) {right with shape:={right.shape with creditor:=special}} {r with char:=.otherInseparable}=none := by
  repeat' first | apply And.intro | rfl

theorem personal (f : Case) (a c t b) (real : Bool)
    (z : (nature f.shape f.role).personal=true ∨ (nature f.shape f.role).otherwise=true) :
    acquire f a c t real≠some b ∧ permits f.shape f.role .singular=false := by
  refine ⟨?_,(obstacle ..).mpr z⟩
  intro h
  obtain ⟨n,g,_⟩ := (entitled ..).mp h
  obtain ⟨_,_,_,_,u,w,_⟩ := (transmitted ..).mp g
  simp [u,w] at z
end Dogma.Mortal.Creditor.Tests
