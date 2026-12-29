import Dogma.RiskBallot


set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
namespace Dogma.Indemnify.Increase



def knownGrowth (f : File) (w : Window) (xs : List Loss) :=
  let atProof := f.testimony.finding.atTime
  total .afterReturns ((relevant w f.terms f.matter xs).filter fun x =>
    x.since.through atProof && x.known.through atProof)



def plausible (f : File) (w : Window) (xs : List Loss) (j : Decision) :=
  j.award==j.gross || (f.matter.date.through f.testimony.finding.atTime &&
    decide (f.testimony.amount≤knownGrowth f w xs))

theorem plausible_iff (f w xs j) : plausible f w xs j=true ↔
    j.award=j.gross ∨ f.matter.date.through f.testimony.finding.atTime=true ∧
      f.testimony.amount≤knownGrowth f w xs := by simp [plausible]

def recalculate (a : Agreement) (face inc : Nat) :=
  if inc≤face then measure a.rate (face-inc) else none

theorem secondFormula (a face inc n) :
    recalculate a face inc=some n ↔ inc≤face ∧ measure a.rate (face-inc)=some n := by
  by_cases h : inc≤face <;> simp [recalculate,h]

def amountAt (f : File) (w : Window) (xs : List Loss) (b : Option Ballots.Record) (j : Decision) :=
  Ballots.result {w with seen:=Redress.Fault.record f.close j.known} f.terms f.matter xs b



def faceAt (f : File) (w : Window) (xs : List Loss) (j : Decision) :=
  let cw := {w with seen:=Redress.Fault.record f.close j.known}
  total .afterReturns (documented cw (relevant cw f.terms f.matter xs))

def decided (v : Reading) (q : Order) (f : File) (w : Window) (xs : List Loss)
    (b : Option Ballots.Record) : Option (Nat × Nat) := do
  let j ← f.act
  let n ← amountAt f w xs b j
  let face := faceAt f w xs j
  let floor := lower q n face f.testimony.amount
  if j.known.through w.seen && w.cut.through j.known && occurs .both .included f.terms f.matter w.cut &&
      plausible f w xs j && accepted v f n floor j then some (n,j.award)
  else none

def Reduced (v : Reading) (q : Order) (f : File) (w : Window) (xs : List Loss)
    (b : Option Ballots.Record) (n r : Nat) :=
  ∃ j, f.act=some j ∧ amountAt f w xs b j=some n ∧ j.known.through w.seen=true ∧
    w.cut.through j.known=true ∧ occurs .both .included f.terms f.matter w.cut=true ∧
    plausible f w xs j=true ∧ f.issue=true ∧ j.deal=f.terms.contract ∧ j.event=f.matter.key ∧ j.duty=f.terms.duty ∧
    f.matter.date.through j.known=true ∧ f.close.elim true (fun t => t.through j.known)=true ∧
    j.gross=n ∧ lower q n (faceAt f w xs j) f.testimony.amount≤r ∧
    may v f j.known=.yes ∧ j.award=r

theorem decided_iff (v q f w xs b n r) (less : r<n) :
    decided v q f w xs b=some (n,r) ↔ Reduced v q f w xs b n r := by
  simp only [decided,bind,Option.bind_eq_some,Defects.if_result,Bool.and_eq_true,
    Option.some.injEq,Prod.mk.injEq,Reduced]
  constructor
  · rintro ⟨j,a,m,t,⟨⟨⟨⟨x,y⟩,z⟩,s⟩,ok⟩,rfl,rfl⟩
    obtain ⟨i,c,e,d,k,h,g,l,p⟩ := (reduces _ _ _ _ _ less).mp ok
    exact ⟨j,a,t,x,y,z,s,i,c,e,d,k,h,g,l,p,rfl⟩
  rintro ⟨j,a,t,x,y,z,s,i,c,e,d,k,h,g,l,p,rfl⟩
  exact ⟨j,a,n,t,⟨⟨⟨⟨x,y⟩,z⟩,s⟩,(reduces _ _ _ _ _ less).mpr ⟨i,c,e,d,k,h,g,l,p⟩⟩,rfl,rfl⟩

theorem validAward (v q f w xs b n r) (ok : decided v q f w xs b=some (n,r)) :
    f.terms.ownValid=true ∧ n≥r ∧
      ∃ j, f.act=some j ∧ amountAt f w xs b j=some n ∧ j.award=r := by
  simp only [decided,bind,Option.bind_eq_some,Defects.if_result,Bool.and_eq_true,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨j,a,m,t,⟨⟨⟨⟨_,_⟩,z⟩,_⟩,p⟩,rfl,rfl⟩ := ok
  exact ⟨((Indemnify.event ..).mp z).2.1, limit _ _ _ _ _ p,j,a,t,rfl⟩

theorem contributionBound (v q f w xs b n r) (h : decided v q f w xs b=some (n,r)) (d : r<n) :
    f.matter.date.through f.testimony.finding.atTime=true ∧
      0<f.testimony.amount ∧ f.testimony.amount≤knownGrowth f w xs ∧
      f.testimony.finding.fact=.yes := by
  obtain ⟨j,_,_,_,_,_,ok,_,_,_,_,_,_,g,_,y,rfl⟩ := (decided_iff _ _ _ _ _ _ _ _ d).mp h
  obtain ⟨_,_,_,x,_,_,y⟩ := (intentional ..).mp y
  obtain ⟨i,p⟩ := (plausible_iff ..).mp ok |>.resolve_left (by omega)
  exact ⟨i,x,p,y⟩

namespace Trials
open Indemnify.Trials (day court window bundle)
def onRecord (f : File) (o := Order.noFormula) (w := window) :=
  decided .claimant o f w bundle none

theorem courtFile :
    let f := file 1 1 65000
    let void_ := {f with terms:={court with ownValid:=false}}
    review .claimant void_ 80000 0 (day 30)=.confirmed 65000 ∧
    onRecord void_=none ∧ onRecord f=some (80000,65000) ∧
    onRecord f .difference=some (80000,65000) ∧ onRecord f .causal=none ∧
    onRecord (file 1 0 65000)=none ∧ onRecord (file 0 1 65000)=none ∧
    onRecord (file 1 0 80000)=some (80000,80000) ∧
    onRecord {f with act:=some {reduction 65000 with gross:=79000}}=none ∧
    onRecord {f with act:=some {reduction 65000 with event:=4}}=none ∧
    onRecord f .noFormula {window with seen:=day 19}=none ∧
    onRecord f .noFormula {window with cut:=day 21}=none ∧
    decided .claimant .noFormula f window
      [{Indemnify.Trials.legalFees with known:=day 21},Indemnify.Trials.expert] none=none := by
  dsimp only; repeat' first | apply And.intro | rfl
def stated (d close_ inc : Nat) :=
  {file 1 1 65000 with close:=some (day close_), testimony:={charge with amount:=inc, finding:=⟨day d,.yes⟩}}

theorem compareNumbers :
    onRecord (stated 1 1 20000)=none ∧ onRecord (stated 1 19 20000)=none ∧
    onRecord (stated 6 19 20000)=none ∧ onRecord (stated 8 19 20000)=none ∧
    onRecord (stated 9 19 20000)=some (80000,65000) ∧
    onRecord (stated 18 19 120001)=none ∧ onRecord (stated 18 19 110001)=none ∧
    onRecord (stated 18 19 110000)=some (80000,65000) ∧
    lower .causal 80000 110000 20000=80000 ∧
    lower .difference 80000 110000 20000=60000 ∧
    recalculate court 110000 20000=some 72000 ∧ recalculate court 110000 110001=none := by
  repeat' first | apply And.intro | rfl
def extraAt (d k : Nat) : List Loss :=
  [Indemnify.Trials.loss court 100 100000,{Indemnify.Trials.loss court 101 k with known:=day d}]

def matterAt (d k : Nat) :=
  decided .claimant .causal (stated 18 19 30000) window (extraAt d k) none

theorem lateProof :
    let f := stated 18 19 30000
    let j := reduction 65000
    amountAt f window (extraAt 21 100000) none j=some 80000 ∧
    faceAt f window (extraAt 21 100000) j=100000 ∧
    faceAt f window (extraAt 19 100000) j=200000 ∧
    faceAt f window (extraAt 20 1) j=100000 ∧
    knownGrowth f window (extraAt 19 100000)=100000 ∧
    matterAt 21 100000=none ∧
    decided .claimant .causal {f with act:=some (reduction 70000)}
      window (extraAt 20 100000) none=some (80000,70000) ∧
    decided .claimant .causal {f with act:=some (reduction 70000)}
      window (extraAt 19 100000) none=none := by
  dsimp only
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify.Increase
