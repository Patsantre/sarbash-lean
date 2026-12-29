import Dogma.GuaranteeCourse
import Dogma.GuaranteePauseFinish
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Guarantee.Course
open Guarantee.Call Guarantee.Pause Guarantee.Ledger

def cut (t : Moment) (xs : History) := Trace.snapshot xs document.id t
def lifted (stop : Option Moment) := {halt with release:=stop}
def passFile (whenFiled : Moment) : Defects := ⟨false,false,⟨10,9⟩,whenFiled⟩



def shorten (v : EndView) (w : Effect) (stop : Option Moment)
    (p : Rule) (f : Request) (t : Moment) (xs : History) : Option Result := do
  let (d,a) ← inspection f p t
  let ps := cut t xs
  if safe 8 d t ps then
    let z ← Register.discharge document p 400 f [] t ps
    payable v w (passFile d) a (lifted stop) t z.onDemand 0
  else none

theorem charged (v w stop p f t xs n) :
    shorten v w stop p f t xs=some (.pay n) ↔
    ∃ d a, inspection f p t=some (d,a) ∧ safe 8 d t (cut t xs)=true ∧
    ∃ z, Register.discharge document p 400 f [] t (cut t xs)=some z ∧
    chronology (passFile d) a (lifted stop) t=true ∧ refusal (passFile d)=[] ∧
    t.earlier (cutoff v (lifted stop))=false ∧
    (w=.submitted ∨ (passFile d).deadline.earlier t=false) ∧ 0<z.onDemand ∧ n=z.onDemand := by
  cases h : inspection f p t with
  | none => simp [shorten,h]
  | some z =>
    obtain ⟨d,a⟩ := z
    cases g : safe 8 d t (cut t xs) <;>
      simp [shorten,h,g,bind,Option.bind_eq_some,payable_iff,and_assoc]

theorem computed (v w stop p f t xs n) (h : shorten v w stop p f t xs=some (.pay n)) :
    0<n ∧ n=min (400-total (allowed document t) (cut t xs))
      (f.requested-total (applyTo document f.main.demand t) (cut t xs)) := by
  obtain ⟨_,_,_,_,_,j,_,_,_,_,k,rfl⟩ := (charged ..).mp h
  obtain ⟨_,_,_,a,b⟩ := (Register.discharge_iff ..).mp j
  exact ⟨k,by rw [b,a]⟩

theorem localOnly (v w stop p f t xs ys) (g : cut t xs=cut t ys) :
    shorten v w stop p f t xs=shorten v w stop p f t ys := by
  simp only [shorten,g]

def atTen (t : Moment) (xs : History) (v := EndView.actual) :=
  shorten v .submitted (some ⟨10,2⟩) receive (arrive 9 1) t xs
def third := money 3 10 1 8 40
def fourth := money 4 10 2 8 60

theorem partialReceipt :
    atTen ⟨10,1⟩ [third]=some .wait ∧
    atTen ⟨10,2⟩ [third]=some (.pay 60) ∧
    atTen ⟨10,2⟩ [third] .scheduled=some .wait ∧
    atTen ⟨10,2⟩ [third,fourth]=some .paid ∧
    atTen ⟨10,2⟩ [{third with what:={third.what with received:=false}}]=some (.pay 100) ∧
    atTen ⟨10,2⟩ [{third with what:={third.what with beneficiary:=9}}]=some (.pay 100) ∧
    atTen ⟨10,2⟩ [third,{third with time:=⟨11,2⟩}]=some (.pay 60) ∧
    atTen ⟨10,2⟩ [third,{third with deal:=6}]=some (.pay 60) ∧
    atTen ⟨10,2⟩ [third,third]=none ∧
    atTen ⟨10,2⟩ [{third with what:={third.what with call:=9}}]=none ∧
    atTen ⟨10,2⟩ [money 3 9 1 8 40]=none ∧
    atTen ⟨11,0⟩ [third] .scheduled=some (.pay 60) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Course
