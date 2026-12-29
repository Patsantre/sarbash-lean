import Dogma.SendThenReplyLegacy
import Dogma.AssumedShieldTests
import Dogma.NoticeBasisTests



set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 8000000

namespace Dogma.SendThenReply.Tests
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open Assumption.Protection.Backup.Tests
open Life.Surety

def sentAct : Rule := ⟨.dispatch,.expression⟩
def receivedAct : Rule := ⟨.receipt,.expression⟩
def sentReach : Rule := ⟨.dispatch,.communication⟩
def receivedReach : Rule := ⟨.receipt,.communication⟩

def route := deliveredAt announced ⟨5,2⟩
def dossier (rs : List Exact.Answer) : Papers := {papers rs with course := route}
def paper := dossier [msg 4 3]
def file70 : File := {third personal with record := Assumption.Defence.Tests.file .release 70}
def onDay (t : Moment) : File := {file70 with atTime := t}
def cover (r : Rule) (t : Moment) (p := paper) (d := unreported) :=
  review .fixed r .byPerson (onDay t) p d



theorem original :
    point file70 = some ⟨⟨2,0⟩,false,false,70,70⟩ ∧
    point (third personal) = some ⟨⟨2,0⟩,false,false,100,70⟩ ∧
    last .dispatch route.notice = 5 ∧ last .receipt route.notice = 7 ∧
    Exact.reply .dispatch route ⟨9,0⟩ (msg 4 3) = false ∧
    surety .fixed .dispatch .byPerson file70 paper = no ∧
    surety .fixed .dispatch .byPerson (third personal) paper = no ∧
    review .fixed sentAct .byPerson file70 paper unreported = yes ∧
    review .fixed sentAct .byPerson (third personal) paper unreported = yes ∧
    review .fixed receivedAct .byPerson file70 paper unreported = no ∧
    Daily.outcome route 7 4 6 9 = .continues ∧
    Daily.outcome route 7 5 6 9 = .continues ∧
    Daily.outcome route 7 6 6 9 = .ended ∧
    Daily.outcome route 6 4 6 9 = .ended := by
  repeat' first | apply And.intro | rfl


theorem money :
    take (papers [msg 4 3]) = yes ∧ take paper = no ∧
    take (dossier [msg 5 3]) = yes ∧
    take {(dossier []) with complete := .unknown} = none ∧
    review .fixed sentAct .byPerson (third personal) (papers [msg 4 3]) unreported = yes ∧
    review .fixed sentAct .byPerson (third personal) (dossier [msg 5 3]) unreported = yes ∧
    review .fixed sentAct .byPerson (third personal 40) paper unreported = yes 60 ∧
    cover sentAct ⟨9,0⟩ {paper with complete := .unknown} = none ∧
    cover sentAct ⟨9,0⟩ {paper with ref := {paper.ref with version := 5}} = none ∧
    cover sentAct ⟨10,1⟩ = none := by
  repeat' first | apply And.intro | rfl

theorem intermediate :
    cover sentAct ⟨1,9⟩ = none ∧
    cover sentAct ⟨2,0⟩ = waiting ∧
    cover sentAct ⟨3,0⟩ = waiting ∧
    cover sentAct ⟨4,2⟩ = waiting ∧
    cover sentAct ⟨4,3⟩ = yes ∧
    cover receivedAct ⟨4,3⟩ = waiting ∧
    cover receivedAct ⟨5,2⟩ = waiting ∧
    cover receivedAct ⟨7,99⟩ = waiting ∧
    cover receivedAct ⟨8,0⟩ = no ∧
    take paper .fixed .dispatch .byPerson (onDay ⟨4,3⟩) = waiting ∧
    take paper .fixed .dispatch .byPerson (onDay ⟨6,0⟩) = no ∧
    cover sentAct ⟨6,0⟩ = yes := by
  repeat' first | apply And.intro | rfl

theorem expiry :
    cover sentAct ⟨5,99⟩ (dossier []) = waiting ∧
    cover sentAct ⟨6,0⟩ (dossier []) = no ∧
    cover receivedAct ⟨6,0⟩ (dossier []) = waiting ∧
    cover sentAct ⟨5,98⟩ (dossier [msg 5 99]) = waiting ∧
    cover sentAct ⟨5,99⟩ (dossier [msg 5 99]) = yes ∧
    cover sentAct ⟨6,0⟩ (dossier [msg 6 0]) = no ∧
    cover receivedAct ⟨6,0⟩ (dossier [msg 6 0]) = yes ∧
    cover receivedAct ⟨7,1⟩ (dossier [msg 7 1]) = yes ∧
    cover receivedAct ⟨8,0⟩ (dossier [msg 8 0]) = no := by
  repeat' first | apply And.intro | rfl

def reach (t : Moment) (recipient := 1) : Receipts := fun _ => .reached recipient t

theorem delivery :
    cover sentReach ⟨4,3⟩ paper (reach ⟨5,3⟩) = waiting ∧
    cover sentReach ⟨5,2⟩ paper (reach ⟨5,3⟩) = waiting ∧
    cover sentReach ⟨5,3⟩ paper (reach ⟨5,3⟩) = yes ∧
    cover sentReach ⟨9,0⟩ paper (reach ⟨6,0⟩) = no ∧
    cover sentAct ⟨9,0⟩ paper (reach ⟨6,0⟩) = yes ∧
    cover sentReach ⟨9,0⟩ paper (reach ⟨5,1⟩ 7) = no ∧
    cover sentReach ⟨9,0⟩ paper (reach ⟨4,2⟩) = none ∧
    cover sentReach ⟨9,0⟩ paper (fun _ => .absent) = no ∧
    cover sentReach ⟨9,0⟩ paper unreported = none ∧
    cover sentReach ⟨4,2⟩ paper unreported = waiting ∧
    cover receivedReach ⟨9,0⟩ paper (reach ⟨5,3⟩) = no ∧
    cover receivedReach ⟨9,0⟩ (dossier [msg 5 3]) (reach ⟨7,2⟩) = yes ∧
    cover receivedReach ⟨9,0⟩ (dossier [msg 5 3]) (reach ⟨8,2⟩) = no := by
  repeat' first | apply And.intro | rfl



def sameDate : Exact.Course :=
  ⟨{route.notice with dispatch := 2, delivered := 2, interval := 0},⟨2,0⟩,2,4⟩

def within (r : Rule) (pos cut : Nat) (d := unreported) :=
  cover r ⟨2,cut⟩ {dossier [msg 2 pos] with course := sameDate} d

theorem one_date :
    within sentAct 1 9 = waiting ∧ within sentAct 2 9 = waiting ∧
    within sentAct 3 2 = waiting ∧ within sentAct 3 3 = yes ∧
    within receivedAct 3 9 = waiting ∧ within receivedAct 4 9 = waiting ∧
    within receivedAct 5 5 = yes ∧
    within sentReach 3 4 (reach ⟨2,5⟩) = waiting ∧
    within sentReach 3 5 (reach ⟨2,5⟩) = yes ∧
    within receivedReach 5 6 (reach ⟨2,6⟩) = yes ∧
    within sentReach 3 6 (reach ⟨2,2⟩) = none ∧
    cover sentAct ⟨3,0⟩ {dossier [msg 2 2] with course := sameDate} = no ∧
    within sentAct 5 5 (reach ⟨2,5⟩) = yes ∧
    within sentReach 5 5 (reach ⟨2,5⟩) = yes := by
  repeat' first | apply And.intro | rfl





theorem counterexamples :
    (Daily.outcome route 7 3 6 9 = .continues ∧
      cover sentAct ⟨9,0⟩ (dossier [msg 3 0]) = no) ∧
    (Daily.outcome route 7 4 6 4 = .continues ∧ cover sentAct ⟨4,2⟩ = waiting) ∧
    (take (dossier [msg 4 3,msg 5 3]) = yes ∧
      cover sentAct ⟨9,0⟩ (dossier [msg 4 3,msg 5 3]) = yes) ∧
    (cover sentAct ⟨9,0⟩ = yes ∧ cover receivedAct ⟨9,0⟩ = no) ∧
    (cover sentAct ⟨9,0⟩ (dossier [msg 6 0]) = no ∧
      cover receivedAct ⟨9,0⟩ (dossier [msg 6 0]) = yes) := by
  repeat' first | apply And.intro | rfl

theorem wrong_act :
    cover sentAct ⟨9,0⟩ (dossier [msg 4 3 false]) = no ∧
    cover sentAct ⟨9,0⟩ (dossier [msg 4 3 true none]) = no ∧
    cover sentAct ⟨9,0⟩ (dossier [msg 4 3 true (some [8])]) = no ∧
    cover sentAct ⟨9,0⟩ (dossier [⟨{(msg 4 3).body with person := 11},3⟩]) = no ∧
    cover sentAct ⟨9,0⟩ (dossier [⟨{(msg 4 3).body with transfer := 92},3⟩]) = no ∧
    cover sentAct ⟨9,0⟩ (dossier [⟨{(msg 4 3).body with security := 10},3⟩]) = no ∧
    cover sentAct ⟨9,0⟩ {paper with course := deliveredAt route ⟨3,0⟩} = none ∧
    cover sentAct ⟨9,0⟩ {paper with course := {route with transfer := ⟨2,1⟩}} = none := by
  repeat' first | apply And.intro | rfl


theorem independent :
    cover sentReach ⟨9,0⟩ (dossier [msg 6 0]) = no ∧
    cover sentReach ⟨9,0⟩ (dossier [msg 4 3 false]) = no ∧
    cover sentReach ⟨9,0⟩ (dossier [msg 4 3,msg 5 3])
      (fun a => if a.body.day = 5 then .reached 1 ⟨5,4⟩ else .unknown) = yes ∧
    review .moving sentReach .byPerson file70 {paper with early := [linked]} unreported = yes ∧
    review .fixed sentReach .byPerson file70 {paper with early := [linked]} unreported = none ∧
    review .fixed sentAct .byPerson (third personal 0 early) (dossier []) unreported = before ∧
    review .fixed sentAct .whole (third personal 0 early) (dossier []) unreported = no ∧
    review .fixed sentAct .whole (third personal 0 early) paper unreported = both := by
  repeat' first | apply And.intro | rfl

namespace Files
open Basis.Tests



def sample (del : Nat) (rs : List Exact.Answer) (day := 9) : Basis.File :=
  {changed with
    cut := ⟨day,9⟩, replies := rs,
    course := {news with notice := {news.notice with dispatch := 3, delivered := del, interval := 4}}}

def test (del : Nat) (rs : List Exact.Answer) (day := 9) :=
  inspect .fixed sentAct .byPerson (sample del rs day) unreported


theorem baseline :
    last .dispatch (sample 5 []).course.notice = 7 ∧
    run (sample 5 [] 7) = some [(.gone,.waiting)] ∧
    run (sample 5 [] 8) = some [(.gone,.gone)] ∧
    run (sample 5 [replyAt 7 1]) = some [(.gone,.stays)] ∧
    run (sample 5 [replyAt 8 1]) = some [(.gone,.gone)] ∧
    run (sample 5 [replyAt 7 1] 6) = some [(.gone,.waiting)] ∧
    run (sample 2 []) = none ∧ run (sample 5 [] 10) = none ∧
    run {sample 5 [replyAt 4 2] with cut := ⟨10,0⟩} = some [(.gone,.gone)] := by
  repeat' first | apply And.intro | rfl

theorem clock :
    test 5 [] 7 = some [some (.gone,.waiting)] ∧ test 5 [] 8 = some [some (.gone,.gone)] ∧
    test 5 [replyAt 7 1] = some [some (.gone,.stays)] ∧
    test 5 [replyAt 8 1] = some [some (.gone,.gone)] ∧
    test 5 [replyAt 7 1] 6 = some [some (.gone,.waiting)] ∧
    test 2 [] = none ∧ test 5 [] 10 = none := by
  repeat' first | apply And.intro | rfl

theorem witness :
    let x := (sample 5 []).course
    let t := Exact.whenGiven (replyAt 4 2)
    (Exact.sent x).earlier t = true ∧ t.earlier (Exact.served x) = true ∧
    t.day ≤ last .dispatch x.notice ∧ Exact.ok x ⟨9,9⟩ = true ∧
    Exact.reply .dispatch x ⟨9,9⟩ (replyAt 4 2) = false ∧
    eligible .dispatch x ⟨9,9⟩ (replyAt 4 2) = true := by
  decide

theorem between :
    run (sample 5 [replyAt 4 2]) = some [(.gone,.gone)] ∧
    run (sample 4 [replyAt 4 2]) = some [(.gone,.stays)] ∧
    test 5 [replyAt 4 2] = some [some (.gone,.stays)] ∧
    test 4 [replyAt 4 2] = some [some (.gone,.stays)] ∧
    inspect .fixed sentAct .byPerson
      {sample 5 [replyAt 4 2] with cut := ⟨10,0⟩} unreported = some [some (.gone,.stays)] ∧
    inspect .fixed sentReach .byPerson
      {sample 5 [replyAt 4 2] with approval := {permit with atSigning := .missing}}
      unreported = some [none,some (.gone,.stays)] := by
  repeat' first | apply And.intro | rfl

end Files
end Dogma.SendThenReply.Tests
