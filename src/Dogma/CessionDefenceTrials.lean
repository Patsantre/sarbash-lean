import Dogma.CessionDelay
set_option autoImplicit false
namespace Dogma.Cession.Defence.Trials
open Mail Mail.Trials Cession.Trials

def early := {m with date:=⟨1,2⟩}
def b := inbox [letter early 3 2 0]
def right := {bare with terms:={bare.terms with due:=⟨0,1⟩}}
def atNew (t : Moment) (x : Box := b) := review right x t [changeOf early]
def fourth : Moment := ⟨4,1⟩
def plea (day : Nat) : Plea := ⟨7,2,3,⟨1,0⟩,⟨day,0⟩,⟨3,2⟩,true⟩
def succeeds (v : Reading) (p : Plea) (submitted := fourth) (k := 6) :=
  (atNew submitted).any fun s => raised v s b p k submitted fourth
def actual (p : Plea) :=
  (atNew fourth).any fun s => own s b p 6 fourth

theorem timing :
    succeeds .basis (plea 3) = true ∧ succeeds .held (plea 3) = false ∧
    succeeds .basis (plea 2) = true ∧ succeeds .held (plea 2) = true ∧
    succeeds .basis (plea 3) ⟨3,1⟩ = false ∧
    succeeds .basis {plea 3 with arisen:=⟨2,1⟩} = false ∧
    succeeds .basis {plea 3 with arisen:=⟨2,0⟩} = true ∧
    succeeds .basis {plea 3 with proved:=false} = false ∧
    succeeds .basis {plea 3 with key:=19} = false ∧ succeeds .basis (plea 3) fourth 5 = false ∧
    succeeds .basis {plea 3 with against:=6,arisen:=⟨3,0⟩} = false ∧
    actual {plea 3 with against:=6,arisen:=⟨3,0⟩} = true ∧
    actual {plea 3 with against:=6,arisen:=⟨1,0⟩} = false := by
  repeat' first | apply And.intro | rfl

def blocked : Delay := ⟨7,2,3,⟨0,1⟩,⟨0,1⟩,some ⟨1,2⟩,none,true,true,true,true⟩
def period : Moment := ⟨1,0⟩
def raisedBy (k : Kind) (d := blocked) :=
  (atNew fourth).any fun s => response .basis s b k d period period ⟨3,2⟩ fourth fourth

theorem lateDays :
    raisedBy .interest = true ∧ raisedBy .damagesInterest = true ∧ raisedBy .principal = false ∧
    raisedBy .interest {blocked with readyOtherwise:=false} = false ∧
    raisedBy .interest {blocked with notPossibleWithout:=false} = false ∧
    raisedBy .interest {blocked with stops:=some period} = false ∧
    debtorLate .literal blocked period = true ∧ debtorLate .harmonised blocked period = false ∧
    debtorLate .harmonised blocked ⟨1,2⟩ = true ∧
    (atNew fourth).map (fun s => s.current.b.units) = some 100 := by
  repeat' first | apply And.intro | rfl

def reached (day slot : Nat) :=
  inbox [letter m 3 10 0,letter u 6 day slot]
def momentA : Moment := ⟨8,0⟩
def momentB : Moment := ⟨8,1⟩
def dates (day slot : Nat) := arrivals (reached day slot) [m,u] ⟨12,0⟩
def fixed (mode day slot : Nat) :=
  let ds := dates day slot
  let a := byCut momentA ds
  let z := byCut momentB ds
  [if a then 1+mode else 0,if z then 1+mode else 0,(a && !z).toNat,
    ds.foldl (fun d x => min d x.day) 12]

theorem aOnly (day slot : Nat) :
    (byCut momentA (dates day slot) != byCut momentB (dates day slot))=true ↔
    (∀ t ∈ dates day slot, momentA.through t=true) ∧ ∃ t ∈ dates day slot, t.earlier momentB=true := by
  rw [consistent momentA momentB (by decide),common]

theorem single (day slot : Nat) (valid : 7 ≤ day ∧ day ≤ 11) :
    byCut momentA (dates day slot)=true ∧ byCut momentB (dates day slot)=false ↔
    day=8 ∧ slot=0 := by
  have h : dates day slot = [⟨10,0⟩,⟨day,slot⟩] := by
    have q : u.date.through ⟨day,slot⟩=true := by simp [u,Moment.through_iff];omega
    have r : (Moment.mk day slot).through ⟨12,0⟩=true := by simp [Moment.through_iff];omega
    have old : effective .writing m ⟨12,0⟩ (letter m 3 10 0)=true := by decide
    have no : effective .writing m ⟨12,0⟩ (letter u 6 day slot)=false := by rfl
    have no2 : effective .writing u ⟨12,0⟩ (letter m 3 10 0)=false := by decide
    have ok : effective .writing u ⟨12,0⟩ (letter u 6 day slot)=true := by
      rw [effective_iff]
      exact ⟨(related_iff ..).mp (by rfl),⟨day,slot⟩,rfl,q,r⟩
    simp [dates,arrivals,reached,inbox,List.bind,old,no,no2,ok]
    <;> rfl
  rw [h]
  rw [←Bool.not_eq_true (b:=byCut momentB _)]
  simp [byCut_iff,momentA,momentB,Moment.through_iff]
  omega
def intermediate : Plea := ⟨7,2,6,⟨5,3⟩,⟨5,3⟩,⟨8,2⟩,true⟩
def letters := inbox [letter m 3 5 2,letter u 6 8 1,letter m 3 9 4]
def trail := [changeOf m,changeOf u]
def afterTwo (v : Defence.Reading) (p : Plea := intermediate)
    (w := Recognition.notified) (k := 7) :=
  file w v right letters trail p k ⟨9,5⟩ ⟨10,0⟩
def since (t : Moment) := {intermediate with arisen:=t,available:=t}

theorem middle :
    afterTwo .basis=some true ∧ afterTwo .held=some true ∧
    afterTwo .basis (since ⟨5,0⟩) .became=some false ∧
    afterTwo .basis (since ⟨5,1⟩)=some false ∧
    afterTwo .basis (since ⟨5,1⟩) .became=some true ∧
    afterTwo .basis (since ⟨5,2⟩)=some true ∧
    afterTwo .basis (since ⟨8,1⟩)=some true ∧
    afterTwo .held (since ⟨8,2⟩)=some false ∧
    afterTwo .basis {intermediate with available:=⟨8,2⟩}=some true ∧
    afterTwo .held {intermediate with available:=⟨8,2⟩}=some false ∧
    afterTwo .basis {intermediate with against:=3}=some false ∧
    afterTwo .basis intermediate .notified 6=some false ∧
    file .notified .basis right letters [changeOf u] intermediate 7 ⟨9,5⟩ ⟨10,0⟩=none := by
  repeat' first | apply And.intro | rfl

def lastMove := {u with old:=7,next:=8,id:=13,date:=⟨7,0⟩}
def viaLast (p : Plea) :=
  file .notified .basis right (inbox (letter lastMove 7 7 2 :: letters.letters))
    (trail++[changeOf lastMove]) p 8 ⟨9,5⟩ ⟨10,0⟩

theorem cutoff :
    viaLast intermediate=some true ∧
    viaLast (since ⟨7,2⟩)=some true ∧ viaLast (since ⟨7,3⟩)=some false ∧
    afterTwo .basis (since ⟨7,3⟩)=some true := by
  repeat' first | apply And.intro | rfl

def oldInterest (due : Moment) :=
  (review right letters ⟨9,5⟩ trail).any fun s =>
    response .basis s letters .interest
      {blocked with due:=due,creditor:=6,missingSince:=⟨5,2⟩,stops:=some ⟨5,4⟩}
      ⟨5,3⟩ ⟨5,3⟩ ⟨8,2⟩ ⟨9,5⟩ ⟨10,0⟩

theorem onlySameDue :
    oldInterest ⟨0,0⟩=false ∧ oldInterest ⟨0,1⟩=true ∧ oldInterest ⟨0,2⟩=false ∧
    raisedBy .interest {blocked with due:=⟨0,0⟩}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Defence.Trials
