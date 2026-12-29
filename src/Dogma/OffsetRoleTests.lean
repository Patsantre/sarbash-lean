import Dogma.OffsetDatesCases
import Dogma.OffsetRoleTrace
set_option autoImplicit false
set_option maxHeartbeats 8400000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Check

set_option maxRecDepth 35000
open Dates.Examples Hearing.Examples Register.Tests
def rev (f : Hearing.File) (stat pre : Bool) :=
  let a := {f.d.passive with permittedEarly:=stat}
  let b := {f.d.active with permittedEarly:=pre}
  {f with d:=⟨b,a,⟨33,a.b.deal,atDay 1,⟨2,1,20,10,1,none⟩⟩,none⟩,canPrepay:=pre}

def registry (f h : Hearing.File) :=
  {folders f with
    acts:=fun k => if k=32 then some f else if k=33 then some h else none
    copies:=fun k =>
      if k=132 then some ⟨32,f.d.notice.what⟩ else
      if k=133 then some ⟨33,h.d.notice.what⟩ else none}

def grants (f : Hearing.File) (stat pre20 pre10 : Bool) : Grounds :=
  let x (a : Bond) (ok : Bool) : Early.Setting :=
    ⟨a,false,false,if ok then [] else [⟨a.key,.terms,false⟩],false⟩
  ⟨.both,fun k => if k=20 then some (x f.d.passive.b pre20)
    else if k=10 then some (x f.d.active.b pre10) else none,
    fun k => if k==20 && stat then some (f.d.passive.b,f.d.passive.term) else none,false⟩

def forward (d := 3) := [receipt 42 132 d 1,receipt 43 133 5 1 1]
def reverseOrder := [receipt 43 133 3 1 1,receipt 42 132 5 1]

def result (f h : Hearing.File) (g : Grounds) (xs : List Event) (old := false)
    (m := Copies.filed) (u := kind .other) (p : Policy := {}) :=
  let r := registry f h
  let out := if old then Dates.review g m r p .either u xs ⟨5,1⟩
    else Roles.review g m (index r) p .either u xs ⟨5,1⟩
  out.map fun ys => ys.map fun y => y.2.map fun z =>
    (left r z.1.ledger 10,left r z.1.ledger 20,
      z.1.lines.map Line.action,z.2.map fun k => k.2.map Detail.Report.obstacles,z.1.failure)

def test (stat pre20 pre10 : Bool) (xs : List Event) (old := false) :=
  let f := terms 2 false pre20 pre20
  result f (rev f stat pre10) (grants f stat pre20 pre10) xs old

def flipped := rev onTime false false
def right := grants onTime false true false

def changed (a : Claim) := {flipped with d:={flipped.d with active:=a}}
def broken (a : Claim) := result onTime (changed a) right (forward 3)
def evidenceAt (k : Key) := if k=132 then some (Mandate.expected onTime) else
  if k=133 then some (Mandate.expected flipped) else none
abbrev Sample := Except Fault (List (Option (Option Nat × Option Nat × List Change ×
  List (Option (List Detail.Fault)) × Option (Key × Issue))))
def first : Change := .net 32 10 20 1
def second : Change := .net 33 20 10 1
def both (x y : Change) : Sample := .ok [some (some 3,some 6,[x,y],[some [],some []],none)]
def badTitle : Sample :=
  .ok [some (some 4,some 7,[first],[some [],none],some (43,.recorded (.title 20)))]
def skipped (key : Key) (x : Change) (cause : Detail.Fault) : Sample :=
  .ok [some (some 4,some 7,[.stop key,x],[some [cause],some []],none)]

theorem separate (stat pre20 pre10 : Bool) :
    test stat pre20 pre10 (forward 3)=
      (if pre20 then both first second else skipped 32 second .passiveNotDue) ∧
    test stat pre20 pre10 reverseOrder=
      (if stat then both second first else skipped 33 first .activeNotDue) ∧
    test stat pre20 pre10 (forward 4)=both first second := by
  cases stat <;> cases pre20 <;> cases pre10 <;>
    exact ⟨rfl,rfl,rfl⟩

theorem earlierErr :
    test false true false (forward 3) true=badTitle ∧
    result onTime (rev onTime true false) right (forward 3) true=
      .error (.statements [(43,.active)]) ∧
    result onTime (rev onTime true false) right (forward 3)=
      .error (.statements [(43,.active)]) ∧
    result onTime flipped (grants onTime false false false) (forward 4)=
      .error (.statements [(42,.passive)]) ∧
    result onTime {flipped with canPrepay:=true} right (forward 3)=
      .error (.statements [(43,.mismatch)]) ∧
    result onTime flipped right (forward 3) false (.grounded evidenceAt)=both first second ∧
    result onTime flipped right (forward 3) false (.compared evidenceAt)=both first second :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stillOne :
    broken {flipped.d.active with b:={flipped.d.active.b with units:=9}}=badTitle ∧
    broken {flipped.d.active with b:={flipped.d.active.b with debtor:=0}}=badTitle ∧
    broken {flipped.d.active with b:={flipped.d.active.b with deal:=0}}=badTitle ∧
    broken {flipped.d.active with term:=.on ⟨3,1⟩}=badTitle ∧
    broken {flipped.d.active with expiry:=some ⟨3,1⟩}=badTitle ∧
    broken {flipped.d.active with fungible:=!flipped.d.active.fungible}=badTitle ∧
    broken {flipped.d.active with bars:=[.alimony]}=badTitle ∧
    result onTime {flipped with bornActive:=⟨1,2⟩} right (forward 3)=badTitle :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stillDifferent :
    result onTime flipped right (forward 3) false .filed (kind .health)=
      .ok [some (some 5,some 8,[.stop 32,.stop 33],[some [.veto],some [.veto]],none)] ∧
    result onTime flipped right (forward 3) false .filed (kind .other) {law:={checkAt:=.sent}}=
      .ok [some (some 5,some 8,[.stop 32,.stop 33],
        [some [.activeNotDue],some [.activeNotDue,.passiveNotDue]],none)] ∧
    result onTime flipped right (forward 3) false .filed (kind .other) {volume:=.entire}=
      .ok [some (some 0,some 3,[.net 32 10 20 5,.stop 33],[some [],some []],none)] :=
  ⟨rfl,rfl,rfl⟩
def asKind (o : Object) :=
  let f := swapObjects onTime o o
  let h := rev f false false
  let papers := fun k =>
    if k=132 then some (Mandate.expected f) else if k=133 then some (Mandate.expected h) else none
  result f h (grants f false true false) (forward 3) false (.grounded papers)

def notGoods : Sample :=
  .ok [some (some 5,some 8,[.stop 32,.stop 33],[some [.unalike],some [.unalike]],none)]

theorem bothRoles :
    asKind (.work 1)=notGoods ∧ asKind (.service 1)=notGoods ∧ asKind (.help 1)=notGoods ∧
    asKind (.thing 1)=both first second ∧ asKind (.money 1)=both first second :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end Dogma.Offset.Register.Audit.Dates.Roles.Check
