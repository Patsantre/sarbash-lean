import Dogma.PactConcernReceipts
import Dogma.PactQuorumTests
import Dogma.PartnerPactTests

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactConcern.Tests
open PactQuorum (Target Mark Dossier)
open PactQuorum.Tests (base changedKey twin give takeUp vote signedBy team cut demand wire)
open Plural.Active (Tape Wire)




def a : Target := {base with move := {base.move with next := 6}}
def b : Target := {changedKey with move := {changedKey.move with next := 6}}

def story (x : Target) (yes no : List Mark) : Story :=
  ⟨team x (signedBy x yes),no,some x.move.date⟩

def allFor (x : Target) := story x [vote 7 x,vote 8 x] []
def approved := allFor a
def blocked := story a [vote 7 a] [vote 8 a]
def otherVeto := story a [vote 8 a] [vote 7 a]
def silent := story a [vote 7 a] []

theorem histories :
    a.right.b.key = 71 ∧ b.right.b.key = 72 ∧
    a.right.b.units = 120 ∧ b.right.b.units = 120 ∧
    assess approved cut = some true ∧ objectors approved = [] ∧
    acquire approved cut = some (splitAt a.right a.move 120) ∧
    roster approved cut = some ⟨6,[7,8]⟩ ∧
    assess blocked cut = some false ∧ objectors blocked = [8] ∧
    acquire blocked cut = none ∧ roster blocked cut = some ⟨3,[7,8]⟩ ∧
    assess otherVeto cut = some false ∧ objectors otherVeto = [7] ∧
    roster otherVeto cut = some ⟨3,[7,8]⟩ ∧
    assess silent cut = some false ∧ objectors silent = [] := by
  repeat' first | apply And.intro | rfl




def paired (x allow refuse : Target) : Story :=
  ⟨team x (signedBy a (signedBy b [vote 7 a,vote 7 b,vote 8 allow])),
    [vote 8 refuse],some a.move.date⟩

theorem crossed :
    assess (paired a a b) cut = some true ∧ objectors (paired a a b) = [] ∧
    assess (paired b a b) cut = some false ∧ objectors (paired b a b) = [8] ∧
    assess (paired a b a) cut = some false ∧ objectors (paired a b a) = [8] ∧
    assess (paired b b a) cut = some true ∧ objectors (paired b b a) = [] ∧
    roster (paired a a b) cut = some ⟨6,[7,8]⟩ ∧
    roster (paired a b a) cut = some ⟨3,[7,8]⟩ := by
  repeat' first | apply And.intro | rfl

theorem noSubstitution :
    assess (story a [vote 7 a,vote 7 a,vote 6 a,vote 9 a] [vote 8 a]) cut = some false ∧
    assess (story a [vote 7 a,vote 8 b] [vote 8 a]) cut = some false ∧
    assess (story a [vote 7 a,vote 8 {a with paper := 302}] []) cut = some false ∧
    assess (story a [vote 7 a,{vote 8 a with time := ⟨5,2⟩}] []) cut = some false ∧
    assess {approved with refusals := [vote 8 a]} cut = none ∧
    assess {approved with refusals := [{vote 8 a with time := ⟨5,2⟩}]} cut = some true ∧
    assess {approved with d := team a [vote 3 a,takeUp a,vote 7 a,vote 8 a]} cut = some false ∧
    assess {approved with d := team a [give a,takeUp b,vote 7 a,vote 8 a]} cut = some false ∧
    assess {approved with d := {approved.d with xs := [3,7,8,8]}} cut = none ∧
    assess (allFor base) cut = none := by
  repeat' first | apply And.intro | rfl

theorem separateGrounds :
    let unproved := {approved with known := none}
    let later := {approved with known := some cut}
    let part := allFor {a with amount := 119}
    assess unproved cut = some true ∧ acquire unproved cut = none ∧
    roster unproved cut = none ∧
    assess later a.move.date = some true ∧ roster later a.move.date = none ∧
    roster later cut = some ⟨6,[7,8]⟩ ∧
    assess part cut = some true ∧ acquire part cut = some (splitAt a.right a.move 119) ∧
    roster part cut = none := by
  repeat' first | apply And.intro | rfl

def essential (s : Story) := {s with d :=
  {s.d with background := ⟨{essential := true},rfl,rfl⟩}}



theorem separation :
    let eitherVote := some (PactQuorum.Clause.mk a a.move.date true (PactQuorum.either [7,8]))
    PactQuorum.evaluate blocked.d (.joint eitherVote) cut = some true ∧
    assess blocked cut = some false ∧
    assess (essential approved) cut = some false ∧
    assess (essential (story a [vote 7 a,vote 8 a,vote 2 a] [])) cut = some true ∧
    assess (essential (story a [vote 7 a,vote 2 a] [vote 8 a])) cut = some false := by
  repeat' first | apply And.intro | rfl



theorem personal :
    lost approved cut ⟨a.right,7,[3]⟩ = some true ∧
    lost blocked cut ⟨a.right,7,[3]⟩ = some false ∧
    lost approved cut ⟨a.right,8,[3,6]⟩ = some false ∧
    lost approved cut ⟨a.right,8,[3]⟩ = some true ∧
    lost approved cut ⟨b.right,7,[3]⟩ = none ∧
    lost approved cut ⟨a.right,3,[3]⟩ = none ∧
    lost approved cut ⟨a.right,9,[3]⟩ = none := by
  repeat' first | apply And.intro | rfl

def joint (x : Target) := some (Covenant.mk x.right [3,7,8])
def pay (k n : Nat) : Wire := {wire 6 n with what := {(wire 6 n).what with forKey := k}}
def laterPay (k n : Nat) : Wire := {pay k n with uid := 83, time := ⟨5,5⟩}
def readAt (s : Story) (p : Person) (ws : List Wire) (t := cut) :=
  observe s (joint s.d.x) t ⟨[],ws⟩ p



theorem pairedPayments (p k l n m : Nat) (who : p = 7 ∨ p = 8)
    (hn : 0 < n) (hm : 0 < m) (y : Plural.Active.Balance.Answer) :
    let ws := [pay k n,laterPay l m]
    (readAt (paired a a b) p ws = some y ↔
      y = answer (120 - ((if k = 71 then n else 0) + (if l = 71 then m else 0)))) ∧
    (readAt (paired a b a) p ws = some y ↔ y = answer 120) := by
  let ws := [pay k n,laterPay l m]
  have i : p ∈ ([3,7,8] : List Person) := by simp [who]
  have diff : p ≠ 3 := by omega
  have raw : Direct (paired a a b).d ws := by
    refine ⟨.cons _ _ (.cons _ _ .nil (by simp)) ?_,?_⟩
    · intro x mem
      obtain rfl : x = laterPay l m := by simpa using mem
      exact ⟨by change 82 ≠ 83; decide,(Moment.before_iff ..).mp rfl⟩
    · intro w mem
      simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨rfl,rfl,rfl,hn⟩
      · exact ⟨rfl,rfl,rfl,hm⟩
  have A := impact_iff (s := paired a a b) (t := cut) i diff raw rfl (joint a) y
  have B := impact_iff (s := paired a b a) (t := cut) (ws := ws) i diff raw rfl (joint a) y
  have yesA : Changed (paired a a b) cut := (changed_iff ..).mp rfl
  have noA : ¬ Kept (paired a a b) cut := by rw [← kept_iff]; intro h; cases h
  have noB : Kept (paired a b a) cut := (kept_iff ..).mp rfl
  have yesB : ¬ Changed (paired a b a) cut := by rw [← changed_iff]; intro h; cases h
  have linkedA : Linked (paired a a b).d (joint a) := ⟨rfl,by change 2 ∉ [3,7,8]; decide⟩
  have linkedB : Linked (paired a b a).d (joint a) := linkedA
  have timeA : Outsider.clearTape (paired a a b).d.x.move ⟨[],ws⟩ cut = true := rfl
  have timeB : Outsider.clearTape (paired a b a).d.x.move ⟨[],ws⟩ cut = true := rfl
  have amount : volume (routeToNew (paired a a b).d) cut ws =
      (if k = 71 then n else 0) + (if l = 71 then m else 0) := by
    simp [ws,volume,Bond.direct,routeToNew,paired,team,a,base,pay,laterPay,wire,hn,hm,
      cut,Moment.through,Moment.earlier]
  rw [and_iff_right linkedA,and_iff_right timeA,amount] at A
  rw [and_iff_right linkedB,and_iff_right timeB] at B
  simp only [yesA,noA,yesB,noB,true_and,false_and,or_false,false_or] at A B
  exact ⟨A,B⟩

theorem sameMoney :
    readAt approved 7 [pay 71 119] = some (.ready 1 false .choice) ∧
    readAt approved 8 [pay 71 119] = some (.ready 1 false .choice) ∧
    readAt approved 7 [pay 72 119] = some (.ready 120 false .choice) ∧
    readAt approved 8 [pay 72 119] = some (.ready 120 false .choice) ∧
    readAt (allFor b) 7 [pay 71 119] = some (.ready 120 false .choice) ∧
    readAt (allFor b) 7 [pay 72 119] = some (.ready 1 false .choice) ∧
    readAt blocked 7 [pay 71 119] = some (.ready 120 false .choice) ∧
    readAt blocked 8 [pay 71 119] = some (.ready 120 false .choice) ∧
    readAt blocked 6 [pay 71 119] = none ∧ readAt approved 3 [pay 71 119] = none := by
  repeat' first | apply And.intro | rfl

theorem twoWires :
    let both := [pay 71 119,laterPay 71 1]
    let mixed := [pay 71 119,laterPay 72 1]
    readAt approved 7 both ⟨5,4⟩ = some (.ready 1 false .choice) ∧
    readAt approved 7 both = some .closed ∧ readAt approved 8 both = some .closed ∧
    readAt approved 6 both = some .closed ∧
    readAt approved 7 mixed = some (.ready 1 false .choice) ∧
    readAt approved 8 mixed = some (.ready 1 false .choice) ∧
    readAt blocked 7 both = some (.ready 120 false .choice) ∧
    readAt blocked 8 both = some (.ready 120 false .choice) ∧
    readAt approved 8 [pay 71 120,laterPay 71 1] = some .closed ∧
    readAt approved 7 [pay 71 119,{laterPay 71 1 with uid := 82}] = none := by
  repeat' first | apply And.intro | rfl

theorem commonLedger :
    let q : Tape := ⟨[],[pay 71 119,laterPay 71 1]⟩
    Plural.Active.evaluate .fixed .all (account approved.d true) q cut =
      some ⟨0,[(6,1),(6,119)],0⟩ ∧
    Plural.Active.evaluate .fixed .all (account approved.d true)
      ⟨[],[pay 71 119,laterPay 71 2]⟩ cut = some ⟨0,[(6,1),(6,119)],1⟩ ∧
    Plural.Active.evaluate .fixed .all (account blocked.d false) q cut = none ∧
    Plural.Active.evaluate .fixed .all (account blocked.d false)
      (transfers blocked.d false q) cut = some ⟨120,[],0⟩ := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    let q : Tape := ⟨[],[pay 71 120]⟩
    observe approved none cut q 7 = none ∧
    observe approved (joint b) cut q 7 = none ∧
    observe approved (some ⟨a.right,[3,7,9]⟩) cut q 7 = none ∧
    observe {approved with known := none} (joint a) cut q 7 = none ∧
    readAt approved 7 [{pay 71 120 with deal := 172}] = some (.ready 120 false .choice) ∧
    readAt approved 7 [{pay 71 120 with time := a.move.date}] = none ∧
    readAt approved 7 [{pay 71 120 with what := {(pay 71 120).what with giver := 4}}] = none ∧
    readAt approved 7 [pay 71 0] = none ∧
    readAt blocked 7 [wire 3 120] = some .closed ∧
    readAt blocked 8 [wire 7 120] = some .closed := by
  repeat' first | apply And.intro | rfl

theorem demandAndBalance :
    let q : Tape := ⟨[demand 6],[pay 71 119,laterPay 71 1]⟩
    observe approved (joint a) ⟨5,2⟩ q 7 = some (.ready 120 false .choice) ∧
    observe approved (joint a) ⟨5,3⟩ q 7 = some (.ready 120 false (.only 6)) ∧
    observe approved (joint a) ⟨5,4⟩ q 8 = some (.ready 1 false (.only 6)) ∧
    observe approved (joint a) cut q 7 = some .closed ∧
    observe approved (joint a) cut q 8 = some .closed ∧
    observe blocked (joint a) cut q 7 = some (.ready 120 false .choice) ∧
    observe approved (joint a) cut ⟨[demand 7],[pay 71 120]⟩ 8 =
      some (.ready 120 false (.only 7)) := by
  repeat' first | apply And.intro | rfl



theorem quotas57Change :
    let inspectVote := fun x : Target =>
      PactQuorum.evaluate (team twin
        [{give twin with time := base.move.date},{takeUp twin with time := base.move.date},
          {vote 7 x with time := base.move.date}]) (.partnership .byContract) cut
    inspectVote twin = some true ∧ inspectVote base = some false := by
  exact ⟨rfl,rfl⟩

theorem votes01Change :
    let sign := PartnerPact.Tests.sign
    let ask := fun x : Move => PartnerPact.evaluate (.partnership .byContract) a.right a.move cut
      (Votes.Trials.offer 120)
      {group := .partnership [3,7,8],approvals := [sign a.move 7,sign x 8]} Votes.Trials.plain
    ask a.move = some true ∧ ask {a.move with key := 72} = some false := by
  exact ⟨rfl,rfl⟩

end Dogma.Cession.Votes.PactConcern.Tests
