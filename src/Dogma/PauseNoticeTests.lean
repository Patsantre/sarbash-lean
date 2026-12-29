import Dogma.PauseNoticePayment
import Dogma.PauseIndexedTrials




set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 34000
namespace Dogma.Guarantee.Pause.Notice.Trial
open Indexed.Trial (two x)
open Docket.Example (see)
def start : Moment := ⟨17,1⟩
def stopAt : Moment := ⟨19,0⟩
def mark (n : Nat) := {Indexed.Trial.mark n with dated := 8}
def suspicion := see (.annex 1 Call.act)
def base (last : Nat) : Maturity.File :=
  {x with
    copy := Maturity.Trial.sent Indexed.Trial.both last, stamps := [mark 1,mark 0],
    signs := [suspicion], start := start, duration := 1}
def desk (f : Maturity.File) (t := stopAt) : Desk.Case :=
  ⟨f,t,.yes,{},.different,9,none⟩
def shift (last : Nat) := {desk (base last) with calendar := {closedDays := [16]}}
def certify (d : Desk.Case) (n : Nat) :=
  let a := {d with days := some n}
  {a with file := {a.file with copy := {a.file.copy with signed := [Issuance.sealed (Desk.paper a)]}}}
def eight (last : Nat) := certify (desk (base last)) 8

def history (d : Desk.Case) (s : Source) : Input :=
  ⟨d,s,⟨90,5,8,3,d.file.start,d.file.duration,.yes,.yes⟩,d.file.signs,.yes⟩
def rolled (last : Nat) := history (shift last) .calendar
def agreed (last : Nat) := history (eight last) (.contract 8)
def evaluate (y : Input) (e := Effect.submitted) (v := EndView.actual) := answer y v e
def observe (y : Input) (t : Moment) := {y with desk := {y.desk with cut := t}}
def old (y : Input) (e := Effect.submitted) := Indexed.answer y.desk.file .actual e y.desk.cut

theorem shifted :
    Desk.bound (shift 18) = some ⟨17,9⟩ ∧
    Docket.assess (inquiry (rolled 18)) = some (.yes,73) ∧
    Maturity.inWindow (base 18) = false ∧ old (rolled 18) = none ∧
    old (rolled 20) .extinguished = none ∧
    permission (rolled 18) = some 73 ∧ finish (rolled 18) .actual = stopAt ∧
    evaluate (observe (rolled 18) ⟨18,9⟩) .extinguished = some (73,.wait) ∧
    evaluate (rolled 18) = some (73,.pay 73) ∧
    evaluate (rolled 18) .extinguished = some (73,.ceased) ∧
    evaluate (rolled 20) = some (73,.pay 73) ∧
    evaluate (rolled 20) .extinguished = some (73,.pay 73) := by
  repeat' first | apply And.intro | rfl

theorem contract :
    Desk.bound (eight 18) = some ⟨19,9⟩ ∧
    Maturity.live (eight 20).file stopAt = false ∧ valid (eight 20) stopAt = true ∧
    old (agreed 18) = none ∧ old (agreed 20) .extinguished = none ∧
    permission (agreed 18) = some 73 ∧ finish (agreed 20) .actual = stopAt ∧
    evaluate (agreed 18) = some (73,.pay 73) ∧
    evaluate (agreed 18) .extinguished = some (73,.ceased) ∧
    evaluate (agreed 20) = some (73,.pay 73) ∧
    evaluate (agreed 20) .extinguished = some (73,.pay 73) ∧
    evaluate (history {desk (base 20) with days := some 8} (.contract 8)) = none ∧
    evaluate (history (certify (desk (base 20)) 31) (.contract 31)) = none ∧
    evaluate {agreed 20 with source := .calendar} = none := by
  repeat' first | apply And.intro | rfl



def openDay := {rolled 20 with desk := {shift 20 with calendar := {}}}
def twoClosed := {rolled 20 with desk := {shift 20 with calendar := {closedDays := [16,17]}}}
theorem changed :
    Desk.bound openDay.desk = some ⟨16,9⟩ ∧
    Desk.clean openDay.desk = true ∧ Standstill.happened (log openDay) = true ∧
    Docket.assess (inquiry openDay) = some (.yes,73) ∧
    permission openDay = none ∧ permission {openDay with source := .ordinary} = none ∧
    Desk.bound twoClosed.desk = some ⟨18,9⟩ ∧
    permission twoClosed = some 73 ∧ evaluate twoClosed .extinguished = some (73,.pay 73) ∧
    evaluate {rolled 20 with source := .contract 8} = none := by
  repeat' first | apply And.intro | rfl

def part := Ledger.money 301 19 1 8 72
def lastUnit := Ledger.money 302 19 2 8 1
def pay (y : Input) (es : Ledger.History) :=
  {y with desk := {y.desk with file := {y.desk.file with paid := es}}}
def flow (y : Input) (pos : Nat) := observe (pay y [part,lastUnit]) ⟨19,pos⟩
theorem cash :
    evaluate (flow (rolled 18) 0) = some (73,.pay 73) ∧
    evaluate (flow (rolled 18) 1) = some (1,.pay 1) ∧
    evaluate (flow (rolled 18) 2) = some (0,.paid) ∧
    evaluate (flow (rolled 18) 1) .extinguished = some (1,.ceased) ∧
    evaluate (flow (rolled 18) 2) .extinguished = some (0,.ceased) ∧
    evaluate (flow (agreed 20) 0) .extinguished = some (73,.pay 73) ∧
    evaluate (flow (agreed 20) 1) .extinguished = some (1,.pay 1) ∧
    evaluate (flow (agreed 20) 2) .extinguished = some (0,.paid) := by
  repeat' first | apply And.intro | rfl

def courier (b : Bool) := history (desk {x with
    copy := Maturity.Trial.sent {Indexed.Trial.both with lastOrdinal := some 0} 11,
    request := {two with main := {two.main with channel := .courier 4,dispatchCounts := b}}}
    ⟨14,0⟩) .ordinary


theorem channel :
    Desk.pending (courier false).desk = [.late] ∧ Desk.defects (courier false).desk = [] ∧
    old (courier false) = some (73,.pay 73) ∧ old (courier true) = some (73,.pay 73) ∧
    evaluate (courier false) = none ∧ evaluate (courier false) .extinguished = none ∧
    evaluate (courier true) = some (73,.pay 73) ∧
    evaluate (courier true) .extinguished = some (73,.ceased) := by
  repeat' first | apply And.intro | rfl



def link := {Indexed.Trial.both with supplements := .linked}
def leaf (day pos : Nat) : Call.Letter :=
  {two.main with
    annexes := [Call.act], sent := ⟨10,2⟩, delivery := .received ⟨day,pos⟩,
    accompaniesRequest := some true}
def extraSign := {see (.supplement 0 0 Call.act) with known := start}
def packet (p : Call.Letter) (rule := link) : Maturity.File :=
  {base 20 with
    copy := Maturity.Trial.sent rule 20,
    request := {two with main := {two.main with annexes := [Call.act]},additions := [p]},
    signs := [extraSign]}
def splitCase (d i : Nat) := history (desk (packet (leaf d i))) (.supplement 0)
def divided := splitCase 14 1
def atStart (a : Input) (t u : Moment) :=
  history {a.desk with file := {a.desk.file with start := t},cut := u} a.source

theorem linked :
    Desk.papers divided.desk = [Call.act,Call.act] ∧
    (Desk.rows divided.desk).map (·.slot) = [0,1] ∧
    Desk.dates divided.desk = some ⟨15,19⟩ ∧ Desk.bound divided.desk = some ⟨19,9⟩ ∧
    Docket.assess (inquiry divided) = none ∧ old divided = none ∧
    permission divided = some 73 ∧ evaluate divided = some (73,.pay 73) ∧
    evaluate (flow divided 1) = some (1,.pay 1) ∧ evaluate (flow divided 2) = some (0,.paid) ∧
    evaluate {divided with source := .supplement 1} = none ∧
    evaluate {divided with source := .contract 8} = none ∧
    evaluate (history (desk (packet {leaf 14 1 with accompaniesRequest := none})) (.supplement 0)) = none ∧
    evaluate (history (desk (packet {leaf 14 1 with accompaniesRequest := some false})) (.supplement 0)) = none ∧
    evaluate (history (desk (packet (leaf 14 1) {link with supplements := .together})) (.supplement 0)) = none := by
  repeat' first | apply And.intro | rfl

def sameDay := history (desk {packet (leaf 11 2) with
    signs := [{extraSign with known := ⟨11,3⟩}]}) .ordinary
def borderline (a : Input) (i : Nat) := atStart a ⟨19,i⟩ ⟨21,0⟩
theorem edge :
    Desk.bound sameDay.desk = some ⟨16,9⟩ ∧ permission sameDay = none ∧
    evaluate (atStart sameDay ⟨16,1⟩ ⟨18,0⟩) = some (73,.pay 73) ∧
    permission (splitCase 17 0) = some 73 ∧ permission (splitCase 17 1) = none ∧
    Desk.clean (splitCase 17 2).desk = true ∧ permission (splitCase 17 2) = none ∧
    evaluate (borderline divided 9) = some (73,.pay 73) ∧
    evaluate (borderline divided 10) = none ∧
    evaluate (borderline (agreed 20) 9) = some (73,.pay 73) ∧
    evaluate (borderline (agreed 20) 10) = none ∧
    evaluate (atStart (rolled 20) ⟨17,9⟩ stopAt) = some (73,.pay 73) ∧
    evaluate (atStart (rolled 20) ⟨17,10⟩ stopAt) = none := by
  repeat' first | apply And.intro | rfl

def credited (e : Item Ledger.Payment) := evaluate (observe (pay divided [e]) ⟨19,2⟩)
def prior (i n : Nat) := Ledger.money 311 14 i 8 n
theorem challengeMoney :
    credited {part with what := {part.what with received := false}} = some (73,.pay 73) ∧
    credited {part with what := {part.what with beneficiary := 2}} = some (73,.pay 73) ∧
    credited {part with what := {part.what with call := 9}} = none ∧
    credited {part with uid := 90} = none ∧ credited {part with uid := 8} = none ∧
    credited {part with what := {part.what with units := 74}} = none ∧
    credited (prior 1 72) = none ∧ credited (prior 2 72) = some (1,.pay 1) ∧
    permission (pay divided [prior 2 73]) = none ∧
    evaluate (observe (pay divided [lastUnit,part]) ⟨19,2⟩) = none ∧
    evaluate (observe (pay divided [part,{lastUnit with uid := 301}]) ⟨19,2⟩) = none ∧
    evaluate {divided with moneyComplete := .unknown} = none ∧
    evaluate (pay divided [part,{lastUnit with uid := 301}]) = some (73,.pay 73) := by
  repeat' first | apply And.intro | rfl

def stampCase (xs : List Review.Appearance) : Input :=
  {rolled 20 with desk := {shift 20 with file := {base 20 with stamps := xs}}}
def stray := stampCase [{mark 0 with exhibit := 88},mark 1,mark 0]
def missing := stampCase [mark 0]
def defective := stampCase [mark 0,{mark 1 with form := false}]

def earlierStray := history (desk {stray.desk.file with
    start := ⟨11,3⟩, duration := 7}) .ordinary
theorem challengeInspection :
    old earlierStray .extinguished = some (73,.pay 73) ∧
    Desk.pending earlierStray.desk = [.annex] ∧
    evaluate earlierStray .extinguished = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem inspection :
    Desk.pending stray.desk = [.annex] ∧ Desk.defects stray.desk = [] ∧
    evaluate stray = none ∧ Desk.pending missing.desk = [.annex] ∧
    Desk.defects missing.desk = [] ∧ evaluate missing = none ∧
    Desk.pending defective.desk = [] ∧ Desk.defects defective.desk = [.annex] ∧
    evaluate defective = none ∧ evaluate (stampCase [mark 0,mark 0]) = none ∧
    evaluate (stampCase [mark 0,mark 2]) = none ∧
    evaluate (stampCase [mark 0,{mark 1 with actual := some false}]) = some (73,.pay 73) := by
  repeat' first | apply And.intro | rfl

def doubtful := {suspicion with reasonable := none}
def late := {suspicion with known := ⟨17,2⟩}
def selectedCase (s : Docket.Indication) :=
  {rolled 20 with
    desk := {shift 20 with file := {base 20 with signs := [suspicion,s]}}, invoked := [s]}
def absent := {rolled 20 with act := {(rolled 20).act with actual := .unknown}}
def actWrong := {rolled 20 with act := {(rolled 20).act with began := ⟨17,2⟩}}
def long := history {shift 20 with file := {base 20 with duration := 8}} .calendar
def short := {rolled 20 with desk := {shift 20 with
    file := {base 20 with release := some ⟨18,2⟩}, cut := ⟨18,2⟩}}
theorem challengeGround :
    Docket.assess (inquiry (selectedCase doubtful)) = some (.yes,73) ∧
    Standstill.happened (log (selectedCase doubtful)) = true ∧
    permission (selectedCase doubtful) = none ∧ permission (selectedCase late) = none ∧
    permission (selectedCase (see (.annex 2 Call.act))) = none ∧
    permission {rolled 20 with invoked := [Docket.Example.event]} = none ∧
    permission absent = some 73 ∧ Standstill.happened (log absent) = false ∧
    evaluate absent = none ∧ evaluate actWrong = none ∧
    Standstill.happened (log long) = true ∧ permission long = none ∧
    evaluate short = some (73,.pay 73) ∧
    evaluate short .submitted .scheduled = some (73,.wait) := by
  repeat' first | apply And.intro | rfl


def carrier (b : Bool) := history (desk (packet
    {leaf 14 1 with channel := .courier 4,dispatchCounts := b})) (.supplement 0)
def eventCase (pos : Nat) := history (desk {packet (leaf 17 pos) with
    signs := [Docket.Example.event]}) (.supplement 0)

theorem challengePacket :
    Desk.bound (carrier false).desk = some ⟨19,9⟩ ∧
    Desk.pending (carrier false).desk = [.late] ∧ Desk.defects (carrier false).desk = [] ∧
    balance (carrier false).desk stopAt = some 73 ∧ evaluate (carrier false) = none ∧
    evaluate (carrier true) = some (73,.pay 73) ∧
    evaluate (eventCase 0) = some (73,.pay 73) ∧
    Desk.clean (eventCase 1).desk = true ∧ grounds (eventCase 1) = true ∧
    evaluate (eventCase 1) = none ∧ evaluate (eventCase 2) = none := by
  repeat' first | apply And.intro | rfl

def twenty := agreed 20
def say (p : Person) (t : Moment) : Docket.Advice.Notice :=
  ⟨5,8,start,3,p,[(suspicion.topic,false)],1,some t⟩
def mail (p : Person) (t : Moment) :=
  let a := log twenty
  Standstill.performance a ⟨[say 1 start,say 2 t],some ⟨17,2⟩,true⟩ (Standstill.order a p)



theorem letters :
    mail 1 ⟨17,3⟩ = some .prompt ∧ mail 2 ⟨17,2⟩ = some .prompt ∧
    mail 2 ⟨17,3⟩ = some .late ∧
    evaluate twenty = some (73,.pay 73) ∧
    Standstill.orders (log absent) = [] := by
  repeat' first | apply And.intro | rfl

def earlier (span : Review.Span) :=
  history (certify {desk {base 20 with start := ⟨14,1⟩} ⟨16,0⟩ with span := span} 3) (.contract 3)
def eighthClosed := {twenty with desk := {twenty.desk with calendar := {closedDays := [19]}}}

theorem readings :
    evaluate (earlier .different) = some (73,.pay 73) ∧
    evaluate (earlier .increase) = none ∧
    Desk.bound eighthClosed.desk = some ⟨20,9⟩ ∧
    evaluate (atStart eighthClosed ⟨20,9⟩ ⟨22,0⟩) = some (73,.pay 73) ∧
    evaluate (atStart eighthClosed ⟨20,10⟩ ⟨22,0⟩) = none ∧
    evaluate (atStart {eighthClosed with source := .calendar} ⟨20,9⟩ ⟨22,0⟩) = some (73,.pay 73) ∧
    evaluate (history {eight 20 with span := .increase} (.contract 8)) = some (73,.pay 73) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Pause.Notice.Trial
