import Dogma.CoalitionsHistory
set_option autoImplicit false
namespace Dogma.Cession.Votes.PactQuorum.Coalitions

namespace Tests
set_option maxHeartbeats 3400000
set_option maxRecDepth 4500
open Plural.Active (Letter Wire Tape)

def atMove : Moment := ⟨5,1⟩
def later : Moment := ⟨5,2⟩
def cut : Moment := ⟨6,0⟩
def deed : Target :=
  ⟨401,⟨51,181,61,5,1,8,atMove⟩,
    ⟨⟨61,181,231,.agreement,5,1,.doAct,.money 1,90⟩,.ordinary,⟨later,none,none⟩⟩,90⟩
def vote (p : Person) : Mark := ⟨deed,.vote,p,atMove⟩
def book (s : List Mark) : Dossier :=
  {x:=deed, xs:=[1,2,3,4], marks:=⟨deed,.give,1,atMove⟩ :: ⟨deed,.take,8,atMove⟩ :: s}
def file (ps : List Person) := book (ps.map vote)
def solo : Quota := {required:=[2]}
def pair : Quota := {required:=[3,4]}
def pact : Pact := ⟨deed,atMove,true,[solo,pair]⟩
def test (ps : List Person) (a := pact) := Coalitions.evaluate (file ps) (some a) cut

def voice (s : List Mark) (p : Person) := Witness deed (book s).marks .vote p

theorem formula (s : List Mark) (t : Moment) :
    Coalitions.evaluate (book s) (some pact) t=some true ↔
      Valid (book s) (some pact) ∧ Rest (book s) t ∧
        (voice s 2 ∨ (voice s 3 ∧ voice s 4)) := by
  have h : Applies (book s).x pact := ⟨rfl,rfl,rfl⟩
  rw [passed,Admitted,anyQuota h]
  simp [pact,solo,pair,Support,zero,voice,book]

theorem repeat3670 :
    test []=some false ∧ test [2]=some true ∧ test [3]=some false ∧ test [4]=some false ∧
    test [3,4]=some true ∧ test [4,3]=some true ∧ test [2,3,4]=some true ∧
    test [2,4]=some true ∧ test [1,3,3,8]=some false ∧
    test [3,4] {pact with choices:=[pair,solo]}=some true ∧
    test [3] {pact with choices:=[solo,pair,pair]}=some false := by
  repeat' first | apply And.intro | rfl

theorem writing :
    test [2] {pact with since:=later}=some false ∧
    test [2,3,4] {pact with since:=later}=some true ∧
    test [2] {pact with effective:=false}=some false ∧
    test [2] {pact with target:={deed with amount:=91}}=some false ∧
    test [2,3,4] {pact with choices:=[]}=none ∧
    test [] {pact with choices:=[{}]}=some true ∧
    test [2] {pact with choices:=[solo,{required:=[3,9]}]}=none ∧
    test [2] {pact with choices:=[solo,{required:=[3,3]}]}=none ∧
    Coalitions.evaluate (book [vote 3,{vote 4 with time:=later}]) (some pact) cut=some false ∧
    Coalitions.evaluate (book [vote 3,{vote 4 with target:={deed with amount:=89}}])
      (some pact) cut=some false := by
  repeat' first | apply And.intro | rfl

def call (k : Person) : Letter := ⟨63,181,⟨5,3⟩,⟨61,k,5⟩⟩
def pay (k n : Nat) : Wire := ⟨64,181,⟨5,4⟩,⟨61,5,k,.money 1,n⟩⟩
def extra := {pay 2 1 with uid:=65,time:=⟨5,5⟩}
def record (n := 90) (es := ([] : List Wire)) : Tape := ⟨[call 8],pay 8 n :: es⟩
def see (ps : List Person) (p : Person) (q := record 90 []) :=
  Coalitions.view (file ps) (some pact) .fixed .all q cut p

theorem transferOnce :
    see [2] 8=some .closed ∧ see [3,4] 2=some .closed ∧
    see [2,3,4] 3=some .closed ∧ see [2,3,4] 4=some .closed ∧
    see [2,3,4] 1=none ∧ see [3] 8=none ∧
    see [3,4] 8 (record 89 [])=some (.ready 1 true (.only 8)) ∧
    see [2,3,4] 3 (record 90 [extra])=some .closed ∧
    Plural.Active.evaluate .fixed .all (afterFile (file [2,3,4])) (record 90 [extra]) cut =
      some ⟨0,[(8,90)],1⟩ := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Cession.Votes.PactQuorum.Coalitions
