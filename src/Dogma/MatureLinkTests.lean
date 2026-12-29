import Dogma.MatureLinkStudy
import Dogma.OffsetLinkedTests

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 46000

namespace Dogma.Offset.Register.Audit.Catalog.MatureLink.Tests
open Trial (debt act lot received several)
open Linked (Journal account posting obstacle record fill Settlement)

def left := debt 71 9 true 7 5
def right (d : Nat) := debt 72 6 false 7 d
def a : Name := (71,7)
def b : Name := (72,7)
def first := event 45 32 a b
def last := event 47 33 b a
def ask72 : Linked.Demand := ⟨some b,[45],[((false,false),[45])]⟩



def reversePair (u v : Claim) (law : Bool) (n := 4) : Journal :=
  let f := act u v n 32
  let g := act {v with permittedEarly := law} {u with permittedEarly := false} 6 33
  let s := several f g
  {src := {s with entries := [{lot u u.permittedEarly with setting := none},
                              {lot v law with setting := none}]}
   tape := [received f 45 0,received g 47 0 133 6]
   date := ⟨6,0⟩}

def opposite (future : Bool) := reversePair left (right (if future then 7 else 6)) future
def slot (x : Bool) : Answers := [((right 6).b,x)]

theorem oldDomain (future : Bool) :
    Linked.domain (opposite future) = .outside := by
  cases future <;> rfl

theorem oldAnswer (future : Bool) :
    (Linked.study (opposite future) last).confirmed = none := by
  cases future <;> rfl

theorem rawQuestion (future : Bool) :
    (study (opposite future) last).initial = .error (.earlyData [45]) := by
  cases future <;> rfl

theorem pairs (future : Bool) :
    versions (opposite future) = [slot false,slot true] := by
  cases future <;> rfl

theorem paired (future : Bool) :
    (study (opposite future) last).requests = [((right 6).b,[([],.ok (some ask72))])] := by
  cases future <;> rfl

theorem restored (future : Bool) :
    strict (opposite future) (event 47 33 b a) = some true := by
  cases future <;> rfl

theorem certain (future : Bool) :
    status (opposite future) last = .necessary := by
  cases future <;> rfl

theorem undecided (future : Bool) :
    status (opposite future) first = .varies := by
  cases future <;> rfl

theorem variableAmount (future : Bool) :
    strict (opposite future) (posting 47 b a) = none := by
  cases future <;> rfl

theorem leftAccount (future : Bool) :
    strict (opposite future) (account a) = some (0,6,3) := by
  cases future <;> rfl

theorem rightAccount (future : Bool) :
    strict (opposite future) (account b) = some (0,6,0) := by
  cases future <;> rfl

theorem noActiveBar (future : Bool) :
    strict (opposite future) (obstacle 47 .activeNotDue) = some false := by
  cases future <;> rfl

theorem only72 (future x : Bool) :
    let j := replay (opposite future) (slot x)
    (query j.src.entries a).bind Entry.setting = none ∧
    (query j.src.entries b).bind Entry.setting = some (Linked.clause (right 6).b x) ∧
    Linked.inChoice j (posting 47 b a) none =
      some ⟨33,if x then 2 else 6,(0,6,0),(0,6,3)⟩ ∧
    Linked.inChoice j first none = some x ∧
    Linked.inChoice j last none = some true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> cases future <;> cases x <;> rfl

theorem actualWitness (future : Bool) :
    Supported (opposite future) ∧ ∀ v, Facts (opposite future) v ∧
      ∀ w ∈ History.worlds (opposite future).src,
        Decided (opposite future) v w 47 33 b a true :=
  (everyEvent_iff (opposite future) 47 33 b a true).mp (restored future)

theorem unnecessary71 (future x y : Bool) :
    let j := replay (opposite future) (slot x)
    Linked.run j (some (left.b,y)) = Linked.run j none := by
  refine maturityAfterAnswers (opposite future) (slot x) left.b y ?_ ?_ ?_
  · rw [pairs future]
    cases x
    · exact List.mem_cons_self ..
    exact List.Mem.tail _ (List.mem_cons_self ..)
  · apply openField
    · exact (actualWitness future).1
    cases future <;> exact ⟨_,List.Mem.tail _ (List.mem_cons_self ..),rfl⟩
  cases future <;> decide



def noLaw := reversePair left (right 7) false
def unconfirmed : Journal :=
  {opposite true with src := {(opposite true).src with entries := noLaw.src.entries}}

theorem statutory :
    (query (opposite true).src.entries b).bind Entry.statute = some ((right 7).b,.on ⟨7,0⟩) ∧
    status (opposite true) last = .necessary ∧ status noLaw last = .impossible ∧
    strict noLaw (obstacle 47 .activeNotDue) = some true ∧
    status unconfirmed last = .incomplete ∧
    Linked.run (replay unconfirmed (slot true)) none =
      .error (.hearing (.statements [(47,.active)])) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rfl



def two : Journal := reversePair {left with term := .on ⟨8,0⟩,permittedEarly := true} (right 7) true
def both (x y : Bool) : Answers := [((right 7).b,x),(left.b,y)]
def signs : Linked.Probe (Bool × Bool) := fun s d z ds => do
  let x ← first s d z ds
  let y ← last s d z ds
  some (x,y)

theorem independent :
    versions two = [both false false,both false true,both true false,both true true] ∧
    strict two signs = none ∧ strict two (account b) = none ∧
    (∀ x y, possible two signs (x,y) = true) ∧
    (∀ x y, Linked.inChoice (replay two (both x y)) signs none = some (x,y)) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;> intro x y <;> cases x <;> cases y <;> rfl



def again (t : Term) (n := 4) (law : Hearing.DateRule := .arrived) : Journal :=
  let u := {right 6 with term := t}
  let f := act left u n 32
  let g := act left u 6 33
  let src := several f g
  {src := {src with entries := [lot left,{lot u with setting := none}]}
   tape := [received f 45 0,received f 46 1,received g 47 0 133 6]
   date := ⟨6,0⟩
   policy := {law := {checkAt := law}}}

def straight := event 47 33 a b
def bothActs : Linked.Probe (Bool × Bool) := fun s d z ds => do
  let x ← first s d z ds
  let y ← straight s d z ds
  some (x,y)

theorem common :
    let j := again (.on ⟨6,1⟩)
    versions j = [slot false,slot true] ∧
    possible j bothActs (true,true) = true ∧ possible j bothActs (false,false) = true ∧
    possible j bothActs (false,true) = false ∧ possible j bothActs (true,false) = false ∧
    strict j (record 46) = some ⟨46,.duplicate,none⟩ ∧
    survey j .paired = [((right 6).b,[([],.ok (some
      ⟨some b,[45,47],[((false,false),[45,47])]⟩))])] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl

theorem boundary :
    questions (again (.on ⟨5,0⟩)) = [] ∧
    questions (again .missing) = [] ∧ questions (again .demand) = [] ∧
    questions (again (.on ⟨5,1⟩)) = [(right 6).b] ∧
    status (again (.on ⟨5,0⟩)) first = .necessary ∧
    status (again (.on ⟨5,1⟩)) first = .varies ∧
    questions (again (.on ⟨5,0⟩) 4 .sent) = [(right 6).b] ∧
    strict (again (.on ⟨5,0⟩) 4 .sent) (obstacle 47 .activeNotDue) = some true ∧
    status (again (.on ⟨5,0⟩) 4 .sent) straight = .impossible := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl



def full := again (.on ⟨6,0⟩) 6
theorem earlierStillMatters :
    questions {full with date := ⟨5,0⟩} = [(right 6).b] ∧
    questions full = [(right 6).b] ∧ status full straight = .varies ∧
    strict full (account a) = some (0,6,3) ∧ strict full (account b) = some (0,6,0) ∧
    possible full bothActs (true,false) = true ∧ possible full bothActs (false,true) = true ∧
    possible full bothActs (true,true) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl



def spent := again (.on ⟨6,1⟩) 6
theorem impossibleSecond :
    status spent straight = .impossible ∧
    strict spent (record 47) = none ∧
    strict spent (obstacle 47 .passiveNotDue) = none ∧
    possible spent straight true = false ∧ possible spent straight false = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl

def evidence (u : Evidence) : Journal :=
  let f := {act left (right 5) 6 32 with availableRight := u}
  {src := Trial.source f f,tape := [received f 45 0],date := ⟨5,0⟩}
def clash : Journal :=
  let j := evidence .yes
  {j with src := {j.src with bar := {agreement := .conflict}}}
def beforeReceipt : Journal := {evidence .yes with date := ⟨4,99⟩}

theorem failedAttempts :
    status (evidence .no) first = .impossible ∧
    status (evidence .yes) first = .necessary ∧
    status (evidence .unknown) first = .incomplete ∧
    status (evidence .conflict) first = .incompatible ∧
    status beforeReceipt first = .incomplete ∧
    status clash first = .incompatible ∧
    possible (evidence .no) first true = false ∧
    possible (evidence .unknown) first true = false ∧
    possible clash first true = false ∧
    History.worlds clash.src = [] ∧
    (study clash first).initial = .error (.hearing .assumptions) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl

def pay (pos : Nat) (before : Bool) : Journal :=
  let j := evidence .yes
  let f := act left (right 5) 6 32
  let cash := Trial.sent (right 5).b 3 44 pos
  let letter := received f 45 1
  {j with tape := if before then [cash,letter] else [letter,cash],date := ⟨5,2⟩}

theorem sequence :
    strict (pay 0 true) (posting 45 a b) = some ⟨32,3,(0,3,6),(3,3,0)⟩ ∧
    (study (pay 1 true) first).initial = .error .order ∧
    (study (pay 0 false) first).initial = .error .order ∧
    status (pay 2 false) first = .incomplete ∧
    strict (pay 2 false) (account a) = none := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl


theorem old3502 :
    survey (Linked.Tests.linked 202) .paired =
      [(Linked.Tests.pass.b,[([],.ok (some Linked.Tests.one))])] ∧
    survey (Linked.Tests.linked 201) .paired =
      [(Linked.Tests.pass.b,[([],.ok (some Linked.Tests.two))])] := by
  constructor
  · rw [(sharedBridge (Linked.Tests.linked 202) first Linked.Tests.pass.b .paired rfl
      ((question_iff ..).mp (List.mem_cons_self ..))).2.1]
    rw [Linked.Tests.replay3502.2.2.2.2.2.2.2.2.2.1]
  rw [(sharedBridge (Linked.Tests.linked 201) first Linked.Tests.pass.b .paired rfl
    ((question_iff ..).mp (List.mem_cons_self ..))).2.1]
  rw [Linked.Tests.replay3502.2.2.2.2.2.2.2.2.2.2.1]

theorem prefixDifference (r : Linked.Reach) :
    survey Linked.Tests.oneSide r =
      [(Linked.Tests.pass.b,[([],Linked.ask Linked.Tests.oneSide r)])] :=
  (sharedBridge Linked.Tests.oneSide first Linked.Tests.pass.b r rfl
    ((question_iff ..).mp (List.mem_cons_self ..))).2.1

theorem missingTitle :
    versions Linked.Tests.unsupported = [] ∧ versions Linked.Tests.asserted = [] ∧
    status Linked.Tests.unsupported first = .outside := by
  exact ⟨rfl,rfl,rfl⟩



def amounts (clock : Hearing.DateRule := .arrived) : Journal :=
  let u := debt 71 43 true 7 1
  let v := debt 72 37 false 7 6
  let f := act u v 11 32
  let g := act u v 16 33
  let s := several f g
  {src := {s with entries := [lot u,{lot v with setting := none}]}
   tape := [received f 45 0,received g 47 0 133 6]
   date := ⟨6,0⟩
   policy := {law := {checkAt := clock}}}

theorem twoDates :
    status (amounts .arrived) straight = .necessary ∧
    status (amounts .sent) straight = .varies ∧
    possible (amounts .arrived) (posting 47 a b) ⟨33,16,(0,16,27),(0,16,21)⟩ = true ∧
    possible (amounts .arrived) (posting 47 a b) ⟨33,16,(0,27,16),(0,27,10)⟩ = true ∧
    possible (amounts .sent) (account a) (0,0,43) = true ∧
    possible (amounts .sent) (account b) (0,0,37) = true ∧
    possible (amounts .sent) (account a) (0,16,27) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl

theorem conditionalRequests :
    let l : List (Bond × List (Answers × Except Fault (Option Linked.Demand))) := [((right 7).b,[([(left.b,false)],Except.ok (some ask72)),
                             ([(left.b,true)],Except.ok (some ask72))])]
    let second : Linked.Demand := ⟨some a,[47],[((false,false),[47])]⟩
    survey two .paired =
      l ++ [(left.b,[(slot false,.ok (some second)),(slot true,.ok (some second))])] := by
  rfl



theorem partialWitness :
    let p := event 47 33 (203,7) (202,7)
    possible (Linked.Tests.linked 201) p true = true ∧
    possible (Linked.Tests.linked 201) p false = true ∧
    status (Linked.Tests.linked 201) p = .incomplete ∧
    possible (Linked.Tests.linked 202) p true = false ∧
    status (Linked.Tests.linked 202) p = .incomplete := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl

end Dogma.Offset.Register.Audit.Catalog.MatureLink.Tests
