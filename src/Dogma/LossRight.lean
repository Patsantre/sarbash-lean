import Dogma.ForfeitTotal
import Dogma.WholeTests
import Dogma.ChattelTrials
import Obligations.DamageSources


set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
namespace Dogma.Injury
open Redress

structure Impact where
  file : Fault.File
  loss : Loss
  known : Moment
  deriving Repr, DecidableEq
def recovery (i : Impact) (cut seen : Moment) :=
  if cut.through seen && i.known.through seen && i.loss.atTime.through cut &&
      i.loss.atTime.through i.known then
    Fault.award .business .text i.file seen i.loss
  else none

theorem remedy (i cut seen b) :
    recovery i cut seen=some b ↔ cut.through seen=true ∧ i.known.through seen=true ∧
      i.loss.atTime.through cut=true ∧ i.loss.atTime.through i.known=true ∧
      Fault.liable (Fault.resolve .business .text i.file seen)=.yes ∧
      Redress.Interest i.file.breach seen i.loss ∧ i.loss.id≠i.file.breach.debt.key ∧
      newDuty i.file.breach i.loss=b := by
  unfold recovery
  rw [Defects.if_result,Fault.attach]
  simp [and_assoc]

theorem direction (i cut seen b) (h : recovery i cut seen=some b) :
    b.source=i.file.breach.debt.key ∧ b.key≠i.file.breach.debt.key ∧
    b.debtor=i.file.breach.debt.debtor ∧ b.creditor=i.file.breach.debt.creditor ∧
    b.object=.money i.loss.currency := by
  obtain ⟨_,_,_,_,_,_,p,rfl⟩ := (remedy ..).mp h
  exact ⟨rfl,p,rfl,rfl,rfl⟩

inductive Reading where | explanation | quotation deriving DecidableEq, Repr
structure Other where
  used : Bool
  bansByLaw : Bool
  bansByTerms : Bool
  authorisedTerms : Bool
  overlaps : Nat
  deriving DecidableEq, Repr

def incompatible (v : Reading) (x : Other) :=
  x.used && (x.bansByLaw || (x.bansByTerms && (v==Reading.explanation || x.authorisedTerms)))

def overlap (x : Other) := if x.used then x.overlaps else 0
def more (v : Reading) (x : Other) (n : Nat) :=
  if incompatible v x then none else some (n-overlap x)

theorem unused (v) (x : Other) (n) (g : x.used=false) : more v x n=some n := by
  simp [more,overlap,incompatible,g]

theorem allowed (v x n k) : more v x n=some k ↔
    (x.used=true → x.bansByLaw=false ∧ (x.bansByTerms=true → v=.quotation ∧ x.authorisedTerms=false)) ∧
    n-overlap x=k := by
  cases v <;> cases a : x.used <;> cases b : x.bansByLaw <;> cases c : x.bansByTerms <;>
    cases u : x.authorisedTerms <;> simp [more,incompatible,a,b,c,u]
theorem differ (x) : incompatible .explanation x=true ∧ incompatible .quotation x=false ↔
    x.used=true ∧ x.bansByLaw=false ∧ x.bansByTerms=true ∧ x.authorisedTerms=false := by
  cases a : x.used <;> cases b : x.bansByLaw <;> cases c : x.bansByTerms <;>
    simp [incompatible,a,b,c]

namespace Work
open Whole.Tests
def final (d : Nat) (byWhom : String) : C :=
  let c := paid 1
  {c with performance:=c.performance ++
    [⟨"работы","середина",t 12,.external ⟨fresh,k,"секция",2,.principal⟩⟩,
     ⟨"работы","завершение",t d,.external ⟨byWhom,k,"секция",4,.principal⟩⟩]}

def wAfter := Whole.next change w
def impact (value : Nat) (caused : Bool) (who : Person) : Impact :=
  let stamp : Moment := ⟨21,0⟩
  let established : Fault.Finding := ⟨⟨23,0⟩,.yes⟩
  let cause := {Fault.Trials.file true established established 24 with
    breach:=⟨wAfter,stamp,.missing⟩,wrongful:=established}
  ⟨cause,⟨26,17,22,1,who,stamp,caused,9,value⟩,⟨23,0⟩⟩

def available (x : Impact) (cut seen : Moment) :=
  let b := Fault.liable (Fault.resolve .business .text x.file seen)
  cut.through seen && x.known.through seen && x.loss.atTime.through cut &&
    x.loss.atTime.through x.known && x.loss.id != x.file.breach.debt.key &&
    (b == Evidence.yes || b == Evidence.no)

theorem ready_iff (x : Impact) (cut seen : Moment) :
    available x cut seen = true ↔ cut.through seen = true ∧ x.known.through seen = true ∧
    x.loss.atTime.through cut = true ∧ x.loss.atTime.through x.known = true ∧
    x.loss.id ≠ x.file.breach.debt.key ∧ Fault.resolve .business .text x.file seen ≠ .pending ∧
    Fault.resolve .business .text x.file seen ≠ .inconsistent := by
  cases h : Fault.resolve .business .text x.file seen <;>
    simp [available,h,Fault.liable,and_assoc]

def run (c : C) (cut seen : Nat) (x : Impact) : Option (List Nat) := do
  let here := Obligations.Surety.Moment.mk cut 18
  let info := t seen
  let s ← (c.statement here info).toOption
  let now ← s.duties.head?
  let z ← (Obligations.Damages.workDelay c "работы" "срыв" here info (fun _ => .liable)).toOption
  if !s.decision.moves "работы" || !s.decision.moves "цена" || now.id != "работы" ||
      (z.isSome && !available x ⟨cut,18⟩ ⟨seen,12⟩) then none
  else
    let debt ← match z with
    | none => some none
    | some a =>
      if a.ref==⟨ref.contract,"работы","срыв",fresh,k,⟨21,0⟩⟩ && x.file.breach.debt==wAfter &&
        x.file.breach.event==⟨21,0⟩ && x.file.breach.kind==Breach.missing
      then some (recovery x ⟨cut,18⟩ ⟨seen,12⟩) else none
    return [now.remaining,(debt.map Bond.units).getD 0,
      (debt.any fun b => b.debtor==7 && b.creditor==1).toNat,z.isSome.toNat]

def row (d cut : Nat) := run (final d fresh) cut 30 (impact 40 true 7)

theorem invalidRecord :
    let x := impact 40 true 7
    let y := {x with known:=⟨19,1⟩}
    let z := {x with loss:={x.loss with id:=x.file.breach.debt.key}}
    run (final 22 fresh) 21 24 y = none ∧ run (final 22 fresh) 21 24 z = none ∧
    recovery y ⟨21,18⟩ ⟨24,12⟩ = none ∧
    run (final 22 fresh) 21 24 {x with known:=⟨21,0⟩}=some [4,40,1,1] := by
  repeat' first | apply And.intro | rfl

theorem late :
    row 20 22=some [0,0,0,0] ∧ row 21 20=some [4,0,0,0] ∧
    row 21 21=some [0,40,1,1] ∧ row 22 21=some [4,40,1,1] ∧
    row 22 22=some [0,40,1,1] ∧
    run (final 22 fresh) 21 22 (impact 40 true 7)=none ∧
    run (final 22 fresh) 21 23 (impact 40 true 7)=none ∧
    run (final 22 fresh) 21 24 (impact 40 true 7)=some [4,40,1,1] ∧
    run (final 22 fresh) 21 30 (impact 40 false 7)=some [4,0,0,1] ∧
    run (final 22 fresh) 21 30 (impact 40 true 6)=some [4,0,0,1] ∧
    run (final 22 fresh) 21 30 (impact 40 true 7)=some [4,40,1,1] := by
  repeat' first | apply And.intro | rfl
end Work
end Dogma.Injury
