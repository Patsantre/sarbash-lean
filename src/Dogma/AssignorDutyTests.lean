import Dogma.AssignorDutyDefence
import Dogma.CessionConductTests

set_option autoImplicit false
namespace Dogma.Cession.AssignorDuty.Tests
open Cession.Trials (m claim)
open Mail.Trials (inbox letter)
open Warranty.Behaviour
open Warranty.Behaviour.Tests (key signal before)

def at5 (n : Nat) : Moment := ⟨5,n⟩
def sale : Sale := ⟨claim 100,m,⟨3,6,true,true,100⟩,true⟩
def order : Order := ⟨m,splitAt sale.right m 100⟩
def declined := {sale with terms := {sale.terms with willTake := false}}
def part := {sale with terms := {sale.terms with quantity := 40}}
def portion : Order := ⟨m,splitAt sale.right m 40⟩

def plea : Defence.Plea := ⟨7,2,3,at5 2,at5 3,at5 4,true⟩
def issue : Issue := ⟨m,13,plea,some (act signal)⟩
def submission : Submission := ⟨m,13,2,6,at5 5⟩
def brief : File := ⟨[key],[signal],false,issue,inbox [],.held,some submission⟩
def empty := {brief with records := [], filing := none}
def snap (f : File) (t := 6) (v := 6) :=
  (review sale (at5 t) (at5 v) f).map fun y =>
    (y.breach,y.available,y.submitted,y.effective,y.sources.map EvidenceOfAction.id)

theorem issued :
    duty sale (at5 0) = none ∧ duty sale (at5 1) = some order ∧
    (review sale (at5 1) (at5 1) empty).map Report.order = some order ∧
    (order.bond 90).answer = ⟨6,3,.abstain,.right 7,1⟩ ∧
    forbidden sale [key] (act signal) = true ∧
    review declined (at5 6) (at5 6) empty = none ∧
    review declined (at5 6) (at5 6) brief = none ∧
    forbidden declined [key] (act signal) = false ∧
    duty {sale with permitted := false} (at5 1) = none ∧
    duty {sale with terms := {sale.terms with quantity := 0}} (at5 1) = none ∧
    duty {sale with move := {m with debtor := 9}} (at5 1) = none ∧
    duty part (at5 1) = some portion ∧
    Mail.review part.right (inbox []) (at5 1) [passEntry part] = none ∧
    Mail.review sale.right (inbox []) (at5 1) [passEntry sale] = some order.state := by
  repeat' first | apply And.intro | rfl

theorem transfer_evidence :
    shown sale none (at5 1) (at5 6) = none ∧
    shown sale (some (at5 0)) (at5 1) (at5 6) = none ∧
    shown sale (some (at5 3)) (at5 1) (at5 2) = none ∧
    shown sale (some (at5 3)) (at5 1) (at5 3) = some order ∧
    shown sale (some (at5 3)) (at5 1) (at5 6) = some order ∧
    shown sale (some m.date) (at5 0) (at5 6) = none ∧
    shown sale (some m.date) (at5 2) (at5 1) = none ∧
    (reviewShown sale (some (at5 3)) (at5 2) (at5 3) brief).map Report.order = some order := by
  repeat' first | apply And.intro | rfl

def moved (n : Nat) := {signal with time := at5 n}
def classify (x : EvidenceOfAction) :=
  let test (p) := (byPhase sale [key] (at5 2) (at5 3) [x] p).map EvidenceOfAction.id
  (test .past,test .simultaneous,test .future,forbidden sale [key] (act x))

theorem boundary :
    classify (moved 0) = ([44],[],[],false) ∧
    classify (moved 1) = ([],[44],[],false) ∧
    classify (moved 2) = ([],[],[44],true) ∧
    classify (moved 3) = ([],[],[],true) ∧
    classify {moved 1 with id := m.id} = ([],[],[],false) ∧
    classify {signal with actor := 6} = ([],[],[],false) ∧
    classify {signal with debtor := 8} = ([],[],[],false) ∧
    classify {signal with key := 9} = ([],[],[],false) ∧
    classify {signal with deal := 18} = ([],[],[],false) ∧
    classify {signal with action := 18} = ([],[],[],false) ∧
    classify {signal with established := at5 1} = ([],[],[],true) ∧
    classify {signal with established := at5 4} = ([],[],[],true) := by
  repeat' first | apply And.intro | rfl

def ids (t v : Nat) :=
  (hits sale [key] (at5 t) (at5 v) [before,signal]).map EvidenceOfAction.id

theorem same_day :
    ids 0 3 = [] ∧ ids 1 3 = [43] ∧ ids 2 2 = [43] ∧ ids 2 3 = [43,44] ∧
    ids 3 3 = [43,44] ∧ ids 3 2 = [] ∧
    hits sale [key] (at5 2) (at5 3) [before,signal] =
      possible m key [before,signal] (at5 2) (at5 3) := by
  repeat' first | apply And.intro | rfl

def testRisk : Risk := ⟨m,16,33⟩
def deed (id day : Nat) : EvidenceOfAction := ⟨id,17,7,3,2,33,⟨day,1⟩,⟨day,2⟩⟩
def observed (xs : List EvidenceOfAction) (t : Nat) :=
  hits sale [testRisk] ⟨t,3⟩ ⟨7,2⟩ xs
def liability (ids : List Key) (allowed : Bool) :=
  Warranty.defects m ((observed [deed 71 6] 6).map (finding m testRisk)) 6 7 ids allowed


theorem comparison :
    observed [deed 70 4,deed 71 6] 5 = [deed 70 4] ∧
    observed [deed 70 4,deed 71 6] 6 = [deed 70 4,deed 71 6] ∧
    observed [deed 71 6] 5 = observed [] 5 ∧ observed [deed 71 6] 6 = [deed 71 6] ∧
    observed [deed 72 5] 5 = [deed 72 5] ∧
    observed [{deed 71 6 with key := 8}] 6 = [] ∧
    observed [{deed 71 6 with actor := 6}] 6 = [] ∧
    observed [{deed 71 6 with established := ⟨7,3⟩}] 6 = [] ∧
    liability [] false = [.objection 16] ∧ liability [16] false = [.objection 16] ∧
    liability [16] true = [] ∧ liability [17] true = [.objection 16] := by
  repeat' first | apply And.intro | rfl

def verdict (xs : List EvidenceOfAction) (full := false) (t := 2) (v := 3) :=
  assess sale [key] (at5 t) (at5 v) xs full

theorem missing :
    verdict [] = .unknown ∧ verdict [] true = .no ∧
    verdict [signal] = .yes ∧ verdict [signal] true = .yes ∧
    verdict [signal] false 2 2 = .unknown ∧ verdict [signal] false 1 3 = .unknown ∧
    verdict [signal] true 1 3 = .no ∧ verdict [signal] true 3 2 = .conflict ∧
    verdict [{signal with established := at5 1}] true = .conflict ∧
    verdict [signal,moved 1] = .conflict ∧
    verdict [signal,{signal with established := at5 2}] = .yes ∧
    verdict [{signal with action := 18}] true = .no ∧
    verdict [before,{signal with action := 18}] true = .yes ∧
    verdict [before,signal] true = .yes := by
  repeat' first | apply And.intro | rfl

theorem open_pair :
    Fits m (at5 2) (at5 2) [signal] false [] ∧
    Fits m (at5 2) (at5 2) [signal] false [act signal] ∧
    ¬ Fits m (at5 2) (at5 2) [signal] true [act signal] ∧
    broken sale [key] (at5 2) [] = false ∧
    broken sale [key] (at5 2) [act signal] = true := by
  refine ⟨minimal (by rfl) false,⟨rfl,?_,?_,by simp⟩,?_,rfl,rfl⟩
  · simp [Unique]
  · change ∀ x ∈ ([] : List Act), x ∈ [act signal]
    simp
  · intro h
    have g := h.2.2.2 rfl (act signal) (by simp)
      ⟨by decide,rfl,rfl,rfl,rfl⟩ (by rfl)
    exact List.not_mem_nil _ g

theorem continuation :
    ∀ u : Moment, (at5 1).earlier u = true →
      duty sale u = some order ∧
      ∃ ws x, Fits sale.move (at5 1) (at5 1) [] true ws ∧
        Fits sale.move (at5 1) (at5 1) [] true (x :: ws) ∧
        x.time = u ∧ forbidden sale [key] x = true ∧
        broken sale [key] u ws = false ∧ broken sale [key] u (x :: ws) = true :=
  two_futures (by rfl) (by rfl) ⟨key,by simp,rfl⟩ (by rfl)

def notified := {brief with mail := inbox [letter m 3 5 2]}
def late := {brief with issue := {issue with plea := {plea with learned := at5 6}}}
def noProof := {brief with issue := {issue with plea := {plea with proved := false}}}

theorem clocks :
    snap brief 1 6 = some (.unknown,false,false,false,[]) ∧
    snap brief 2 2 = some (.unknown,false,false,false,[]) ∧
    snap brief 2 3 = some (.yes,false,false,false,[]) ∧
    snap brief 3 3 = some (.yes,true,false,false,[44]) ∧
    snap brief 4 6 = some (.yes,true,false,false,[44]) ∧
    snap brief 5 6 = some (.yes,true,true,true,[44]) ∧
    snap late = some (.yes,true,true,false,[44]) ∧
    snap {brief with filing := none} = some (.yes,true,false,false,[44]) ∧
    snap {brief with filing := some {submission with time := at5 3}} =
      some (.yes,true,true,false,[44]) ∧
    snap {brief with filing := some {submission with time := at5 4}} =
      some (.yes,true,true,true,[44]) ∧
    snap noProof = some (.yes,false,true,false,[]) ∧
    snap {noProof with filing := none} = some (.yes,false,false,false,[]) := by
  repeat' first | apply And.intro | rfl

theorem cause :
    (review sale (at5 6) (at5 6) {brief with rules := []}).map Report.facts =
      some [act signal] ∧
    snap {brief with rules := []} = some (.no,true,true,true,[]) ∧
    snap {brief with rules := [{key with move := {m with next := 8}}]} =
      some (.no,true,true,true,[]) ∧
    snap {brief with rules := [{key with objection := 77}]} = some (.yes,true,true,true,[]) ∧
    snap {brief with issue := {issue with origin := none}} = some (.yes,true,true,true,[]) ∧
    snap {brief with issue := {issue with origin := some (act before)}} =
      some (.yes,true,true,true,[]) ∧
    snap {brief with issue := {issue with plea := {plea with arisen := at5 1}}} =
      some (.yes,true,true,true,[]) ∧
    snap {brief with filing := some {submission with author := 3}} =
      some (.yes,true,false,false,[44]) ∧
    snap {brief with filing := some {submission with objection := 15}} =
      some (.yes,true,false,false,[44]) ∧
    snap notified = some (.yes,false,true,false,[]) ∧
    snap {notified with reading := .basis} = some (.yes,true,true,true,[44]) ∧
    snap {notified with mail := inbox [letter m 3 5 3]} = some (.yes,true,true,true,[44]) := by
  repeat' first | apply And.intro | rfl




theorem counterexamples :
    (¬ ∃ f : List EvidenceOfAction → Option Order, ∀ a : Sale,
      f (hits a [key] (at5 1) (at5 1) []) = duty a (at5 1)) ∧
    (¬ ∀ rs, broken sale rs (at5 2) [act signal] = true) ∧
    (Warranty.Concern.objection 13 ∈
      Warranty.defects m [finding m key signal] 5 5 [] false ∧
     hits sale [key] (at5 1) (at5 3) [signal] = []) := by
  refine ⟨?_,?_,by decide⟩
  · rintro ⟨f,h⟩
    have eq : some order = (none : Option Order) := (h sale).symm.trans (h declined)
    cases eq
  · intro h
    exact Bool.false_ne_true (h [])

theorem independent_defence :
    let other := {brief with issue := {issue with origin := none}, records := [], complete := true}
    snap other = some (.no,true,true,true,[]) ∧
    snap {other with records := [signal]} = some (.yes,true,true,true,[]) ∧
    snap {noProof with filing := none} = some (.yes,false,false,false,[]) := by
  exact ⟨rfl,rfl,rfl⟩

end Dogma.Cession.AssignorDuty.Tests
