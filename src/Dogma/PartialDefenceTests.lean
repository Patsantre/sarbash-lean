import Dogma.PartialDefenceRecord



set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Tests
open Actor PersonalOffer

def frame (n : Nat) : Frame :=
  let r := forDebtor (.money 1) 30 5 n
  {r with principal := {r.principal with deal := 7}, proposal := {r.proposal with deal := 7}}

def task := {instruction true false with deal := 7}
def rule (n : Nat) : Instalments.Piece := ⟨.terms,7,some 5,some n⟩

def unproved : Tender :=
  {frame := frame 41, due := ⟨5,1⟩, partRules := [rule 41]}

def ordered (n : Nat) : Tender :=
  {unproved with frame := {frame n with directions := [task]}}

def order := ordered 41
def risk : Threat := ⟨30,10,7,91,91,true,true,unproved.frame.principal,unproved.frame.proposal⟩
def loss := {unproved with threats := [risk]}
def personal := {order with selectPerson := [.contract]}
def noRule := {order with partRules := []}
def wrongPlace :=
  {order with elsewhereDefective := Standard.response .alternative [⟨.term,4⟩] 9 == Evidence.no}

def reportOf (t : Tender) (a : Reason) : Notice :=
  ⟨20,t.frame.principal,t.frame.proposal,⟨5,1⟩,a⟩

def act (t : Tender) (c : Choice) : Item Response :=
  ⟨12,7,⟨5,2⟩,⟨20,30,t.frame.principal,t.frame.proposal.uid,c⟩⟩

def file (t : Tender) (c : Choice) (r := Reason.order) : File :=
  {t := t, cut := ⟨5,3⟩, answers := [act t c], news := [reportOf t r]}

def fromD (n : Nat) : Demand := ⟨20,10,.doAct,.money 1,n⟩
def askT (n : Nat) : Demand := ⟨20,30,.doAct,.money 1,n⟩
def full := some (fromD 100)
def rest := some (fromD 59)

def take := file order .accept
def refuse := file order .decline
def before : File := {take with cut := ⟨5,1⟩}



theorem ordered41 :
    review .listed before =
      some ⟨.required,[.order],[.order],[],⟨none,none,full⟩,⟨0,100,0⟩,none⟩ ∧
    review .listed refuse =
      some ⟨.required,[.order],[.order],[],⟨some .decline,some false,full⟩,⟨0,100,0⟩,none⟩ ∧
    review .listed take =
      some ⟨.required,[.order],[.order],[],⟨some .accept,some true,rest⟩,⟨41,59,0⟩,none⟩ ∧
    judge .listed order take.cut take.answers = (review .listed take).map Report.answer := by
  repeat' first | apply And.intro | rfl

theorem protected41 :
    review .listed (file loss .accept .loss) =
      some ⟨.required,[.loss],[.loss],[],⟨some .accept,some true,rest⟩,⟨41,59,0⟩,none⟩ ∧
    review .listed (file loss .decline .loss) =
      some ⟨.required,[.loss],[.loss],[],⟨some .decline,some false,full⟩,⟨0,100,0⟩,none⟩ ∧
    review .listed {take with news := []} =
      some ⟨.required,[.order],[],[],⟨some .accept,some true,rest⟩,⟨41,59,0⟩,none⟩ := by
  repeat' first | apply And.intro | rfl

def grade (f : File) (v := Reading.listed) :=
  (review v f).map fun z => (z.verdict,z.defences,z.answer)

def denial (t : Tender) := grade (file t .decline)
def allowed (why : List Objection) :=
  some (Verdict.mayRefuse,why,Result.mk (some .decline) (some true) full)

theorem threeReasons :
    denial personal = allowed [.personal .contract] ∧
    denial noRule = allowed [.part] ∧
    denial {order with partRules := [rule 40]} = allowed [.part] ∧
    denial {order with partRules := [{rule 41 with day := some 6}]} = allowed [.part] ∧
    denial {order with partRules := [{rule 41 with claim := 8}]} = allowed [.part] ∧
    denial wrongPlace = allowed [.other] ∧
    denial {wrongPlace with partRules := [], selectPerson := [.law]} =
      allowed [.personal .law,.part,.other] ∧
    denial {unproved with partRules := []} = allowed [.part] ∧
    denial {unproved with selectPerson := [.essence]} = allowed [.personal .essence] ∧
    judge .listed noRule take.cut take.answers = none ∧
    judge .listed wrongPlace take.cut take.answers = none := by
  repeat' first | apply And.intro | rfl

theorem voluntary :
    grade (file personal .accept) =
      some (.mayRefuse,[.personal .contract],⟨some .accept,some true,rest⟩) ∧
    grade (file noRule .accept) =
      some (.mayRefuse,[.part],⟨some .accept,some true,rest⟩) ∧
    grade (file wrongPlace .accept) =
      some (.mayRefuse,[.other],⟨some .accept,none,rest⟩) ∧
    grade (file {unproved with partRules := []} .accept) =
      some (.mayRefuse,[.part],⟨some .accept,none,rest⟩) ∧
    grade (file unproved .accept) =
      some (.unresolved,[],⟨some .accept,none,rest⟩) ∧
    denial unproved = some (.unresolved,[],⟨some .decline,none,full⟩) := by
  repeat' first | apply And.intro | rfl

def help := {unproved with assistance := [localHelp]}
def laterOrder := {task with time := ⟨5,2⟩}
def stranger := {unproved with threats := [{risk with holder := 31}]}
def badOffer := {unproved with threats := [{risk with offer := (frame 40).proposal}]}

theorem noShortcut :
    unproved.overdue = false ∧
    grounds .listed {unproved with due := ⟨5,0⟩} = [.overdue] ∧
    review .listed (file stranger .decline .loss) =
      some ⟨.unresolved,[],[],[],⟨some .decline,none,full⟩,⟨0,100,0⟩,none⟩ ∧
    denial badOffer = denial unproved ∧
    denial {loss with threats := [{risk with fromEnforcement := false}]} = denial unproved ∧
    denial {loss with threats := [{risk with enforcementAsset := 92}]} = denial unproved ∧
    denial {unproved with frame := {frame 41 with directions := [laterOrder]}} =
      denial unproved ∧
    grade (file help .decline .management) .listed = denial unproved ∧
    review .examples (file help .decline .management) =
      some ⟨.required,[.management],[.management],[],
        ⟨some .decline,some false,full⟩,⟨0,100,0⟩,none⟩ := by
  repeat' first | apply And.intro | rfl



theorem counterexample :
    ¬ ∀ f z, review .listed f = some z → must .listed f.t = false →
      z.answer.seen = some .decline → z.verdict = .mayRefuse := by
  intro all
  have x : review .listed (file unproved .decline) =
      some ⟨.unresolved,[],[],[],⟨some .decline,none,full⟩,⟨0,100,0⟩,none⟩ := rfl
  have e : Verdict.unresolved = .mayRefuse := all _ _ x rfl rfl
  cases e

def pact : Item Pact :=
  ⟨40,19,⟨4,1⟩,⟨30,20,.money 1,13,⟨30,20,[],40,[⟨30,40⟩,⟨20,40⟩]⟩⟩⟩
def withPact (f : File) (p := pact) := {f with contract := some p}
def claims (f : File) := (review .listed f).map Report.demands
def votes (xs : List Origin.Consent) :=
  {pact with what := {pact.what with meeting := {pact.what.meeting with votes := xs}}}

theorem otherTitle :
    claims take = some [fromD 59] ∧ claims refuse = some [fromD 100] ∧
    claims (file loss .accept .loss) = some [fromD 59] ∧
    claims (withPact take) = some [fromD 59,askT 13] ∧
    claims (withPact refuse) = some [fromD 100,askT 13] ∧
    claims (withPact (file loss .accept .loss)) = some [fromD 59,askT 13] ∧
    (review .listed (withPact take)).bind Report.direct =
      some ⟨40,19,40,.agreement,30,20,.doAct,.money 1,13⟩ ∧
    claims (withPact (file (ordered 100) .accept)) = some [askT 13] := by
  repeat' first | apply And.intro | rfl

theorem neither : ¬ Predictable .listed .order ∧ ¬ Predictable .listed .loss := by
  constructor
  · exact noPredictor ordered41.2.2.1 (List.mem_cons_self _ _) rfl pact
      ((supports_iff ..).mp rfl)
  · exact noPredictor protected41.1 (List.mem_cons_self _ _) rfl pact
      ((supports_iff ..).mp rfl)

theorem badTitle :
    claims (withPact take (votes [⟨30,40⟩])) = claims take ∧
    claims (withPact take (votes [⟨30,41⟩,⟨20,40⟩])) = claims take ∧
    claims (withPact take {pact with deal := 7}) = claims take ∧
    claims (withPact take {pact with deal := 18}) = claims take ∧
    claims (withPact take {pact with time := ⟨5,4⟩}) = claims take ∧
    claims (withPact take {pact with what := {pact.what with units := 0}}) = claims take ∧
    claims (withPact take {pact with what := {pact.what with
      client := 10, meeting := ⟨30,10,[],40,[⟨30,40⟩,⟨10,40⟩]⟩}}) = claims take := by
  repeat' first | apply And.intro | rfl

def wrong (n : Notice) := (review .listed {take with news := [n]}).map Report.known
def told := reportOf order .order
def rejected (t : Tender) := review .listed (file t .accept)

theorem identity :
    wrong {told with reader := 10} = some [] ∧
    wrong {told with debt := {told.debt with source := 18}} = some [] ∧
    wrong {told with offer := (frame 42).proposal} = some [] ∧
    wrong {told with whenKnown := ⟨5,2⟩} = some [] ∧
    wrong {told with reason := .loss} = some [] ∧
    rejected {order with frame := {order.frame with jobs := [ {staff with deal := 7} ]}} = none ∧
    rejected {order with frame := {order.frame with proposal :=
      {order.frame.proposal with what := {order.frame.proposal.what with object := .money 2}}}} = none ∧
    rejected {order with divisible := false} = none ∧
    rejected {order with allTogether := true} = none ∧
    rejected (ordered 0) = none ∧ rejected (ordered 101) = none ∧
    claims (file (ordered 100) .accept) = some [] ∧
    claims (file (ordered 99) .accept) = some [fromD 1] := by
  repeat' first | apply And.intro | rfl

def withAnswers (xs : List (Item Response)) := review .listed {take with answers := xs}
def yes := act order .accept

theorem collisions :
    withAnswers [{yes with uid := 6}] = none ∧
    withAnswers [{yes with uid := 8}] = none ∧
    withAnswers [yes,{act order .decline with uid := 13,time := ⟨5,3⟩}] = none ∧
    withAnswers [{yes with what := {yes.what with offer := 9}}] = review .listed before ∧
    withAnswers [{yes with what := {yes.what with toWhom := 10}}] = review .listed before ∧
    withAnswers [{yes with what := {yes.what with byWhom := 30}}] = review .listed before ∧
    withAnswers [{yes with time := ⟨5,1⟩}] = review .listed before ∧
    withAnswers [{yes with time := ⟨5,4⟩}] = review .listed before ∧
    review .listed {take with cut := ⟨5,0⟩} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Foreign.PartialDefence.Tests

namespace Dogma.Foreign.PartialDefence.Tests
open Revision
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

def start : Moment := ⟨1,1⟩
def payment : Life.Event := ⟨8,7,5,1,.paid 30 20 10 41⟩




def request (surety : Nat) (xs : List Life.Event) :=
  let i : Revision.Input :=
    ⟨⟨⟨⟨7,20,10,60,surety,100,true⟩,5,⟨5,7,1,1,.opened⟩::xs⟩,
      some 5, OutsideRole.rules⟩,{},{}⟩
  Integrated.Tests.recorded i

def amounts (f : File) (n : Nat) (xs : List Life.Event) :=
  let c := Cash.compare .listed f start (request n xs) Integrated.strict
  (c.1.map (fun z => z.answer.principal.book.remaining),
    c.2.map Account.openAmount)

def cover : Life.Event := ⟨15,7,2,1,.security 10 100 true⟩

theorem outsideRole :
    OutsideRole.matchesTape (request 40 [payment])
      {t := order, received := true} start 5 = true ∧
    OutsideRole.matchesTape (request 40 [payment])
      {t := loss, received := true, independentInterest := true} start 5 = true ∧
    amounts (file loss .accept .loss) 40 [payment] = amounts take 40 [payment] := by
  repeat' first | apply And.intro | rfl

theorem strict :
    amounts refuse 40 [] = (.ok 100,some 100) ∧
    amounts take 30 [cover,payment] = (.ok 59,some 59) ∧
    amounts take 30 [payment] =
      (.error (.history (.primary (.original (.money
        (.unknown 8 "для платежа П не установлены договор или лицо"))))),some 59) ∧
    amounts take 40 [payment] =
      (.error (.history (.primary (.original (.chronology
        (.atEvent 1 payment (.wrongPerson .payer 30)))))),some 59) ∧
    (amounts take 30 []).2 = none ∧
    (amounts refuse 30 [payment]).2 = none ∧
    (amounts take 30 [{payment with fact := .paid 30 20 10 40}]).2 = none ∧
    (amounts take 30 [{payment with order := 2}]).2 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Foreign.PartialDefence.Tests
