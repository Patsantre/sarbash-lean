import Dogma.TenderOnDayRun
import Dogma.HelperBasisEarlierTests

set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis.TenderOnDay.Tests
open Actor PersonalOffer
open Ahead.Probe (offered terms offeredAt order undecided)
open HelperBasis.Tests (silent log attach)

def start : Span := ⟨⟨8,3⟩,none⟩
def ban : Early.Setting := {terms with rules := [⟨7,.terms,false⟩]}
def day9 : Timing.Clause := ⟨.contract,.date,some (Timing.day 9)⟩
def whole : Term := .calendar offered.frame.principal ⟨⟨7,0⟩,none⟩ day9
def entry (f : File) (t := whole) (q := ban) : Input :=
  ⟨f,t,[⟨.term,4⟩],4,some ⟨start,q⟩⟩
def quiet (x : Input) : Journal := ⟨x.time,[]⟩
def read (x : Input) (v := Reading.examples) :=
  run v x .enforced (quiet x) .both
def openCase : Report := ⟨.unaddressed,.unresolved,none,none⟩
def instructed : Report := {openCase with mode := .required}



def earlier := {HelperBasis.Tests.neighbourFile with due := (garden false false).due}
def yes := entry earlier whole terms
def no := entry earlier

theorem helper05 :
    earlier.frame.proposal.time = ⟨9,1⟩ ∧ earlier.due = ⟨9,9⟩ ∧
    earlier.frame.proposal.what.units = 100 ∧
    decision .examples earlier .enforced = .outside ∧
    Ahead.run .examples earlier .enforced offeredAt .both (some terms) =
      some (.prior .yes,silent) ∧
    Ahead.run .examples earlier .enforced offeredAt .both (some ban) =
      some (.prior .no,undecided) ∧
    read yes = some (.due,silent) ∧ read no = some (.due,silent) ∧
    read no .listed = some (.due,undecided) ∧
    read {no with term := .instant} = some (.prior .no,undecided) ∧
    read {yes with term := .instant} = some (.prior .yes,silent) ∧
    read (entry (attach earlier (.fertilizer
      {HelperBasis.Tests.goods with ownRisk := false}))) = some (.due,openCase) := by
  repeat' first | apply And.intro | rfl



def fixed := entry offered .instant
def daily := entry offered

theorem authority65 :
    daily.file = fixed.file ∧ daily.early = fixed.early ∧
    daily.file.due = ⟨9,9⟩ ∧ daily.time = ⟨9,1⟩ ∧
    start.since.day < daily.time.day ∧ start.live daily.time = true ∧
    setting daily = some ban ∧ Early.right .both .illustration ban = .no ∧
    Timing.phase day9 daily.time = .now ∧ payment daily = true ∧
    read fixed = some (.prior .no,undecided) ∧
    read daily = some (.due,silent) ∧ read daily .listed = some (.due,undecided) ∧
    reasonOnDay .examples offered .enforced = some .management ∧
    reasonOnDay .listed offered .enforced = none ∧
    read (entry {offered with personal := [.contract]}) =
      some (.due,{silent with mode := .mayDecline}) := by
  repeat' first | apply And.intro | rfl | decide



def present (t : Moment) (p := order) :=
  attach {offered with frame.proposal.time := t} (.fertilizer p)

def precise (n : Nat) := entry (present ⟨9,n⟩) .instant
def calendar (n : Nat) := entry (present ⟨9,n⟩)

theorem restriction (n : Nat) : Restriction (precise n) .both := by
  refine ⟨⟨start,ban⟩,rfl,(live_iff ..).mp rfl,rfl,rfl,?_,?_⟩
  · exact (Early.ground_iff ..).mp rfl
  · rw [← Early.ground_iff]
    decide

theorem switch (n : Nat) :
    (inTime (precise n) .both = true ↔ 9 ≤ n) ∧
    (late (precise n) = true ↔ 9 < n) ∧
    inTime (calendar n) .both = true ∧ late (calendar n) = false ∧
    arrears (calendar n) = false := by
  have a := boundary (precise n) .both rfl (restriction n) rfl
  have b := allPositions (calendar n) .both ((applicable_iff ..).mp rfl)
    ((onDate_iff ..).mp rfl)
  exact ⟨a.1,a.2,b.2⟩

theorem edge :
    present ⟨9,1⟩ = offered ∧
    read (precise 8) = some (.prior .no,undecided) ∧
    read (precise 9) = some (.due,silent) ∧
    read (precise 9) .listed = some (.due,undecided) ∧
    read (precise 10) .listed = some (.due,silent) ∧
    arrears (precise 9) = false ∧ arrears (precise 10) = true ∧
    read (calendar 8) = some (.due,silent) ∧
    read (calendar 9) = some (.due,silent) ∧
    read (calendar 10) .listed = some (.due,undecided) ∧
    (plain (calendar 10).file).overdue = true ∧ arrears (calendar 10) = false ∧
    read (calendar 0) = some (.due,openCase) := by
  repeat' first | apply And.intro | rfl



def eve (n : Nat) := entry (present ⟨8,n⟩ {order with arrival := ⟨8,1⟩})
def revision (x : Input) (rules : List Early.Rule) :=
  {x with early := some ⟨start,{terms with rules := rules}⟩}

theorem beforeDay :
    read (eve 2) = some (.missing,undecided) ∧
    read (eve 3) = some (.prior .no,undecided) ∧
    read (eve 99) = some (.prior .no,undecided) ∧
    read (entry (present ⟨9,0⟩ {order with arrival := ⟨8,1⟩})) = some (.due,silent) ∧
    read (revision (eve 3) []) = some (.prior .yes,silent) ∧
    read (revision fixed [⟨8,.terms,false⟩]) = some (.prior .yes,silent) ∧
    read (revision fixed [⟨7,.terms,true⟩,⟨7,.terms,false⟩]) =
      some (.prior .clash,undecided) ∧
    read {fixed with early := some ⟨start,{ban with claim.source := 6}⟩} =
      some (.different,undecided) ∧
    read {fixed with early := none} = some (.missing,undecided) ∧
    read {daily with early := none} = some (.due,silent) := by
  repeat' first | apply And.intro | rfl

def after := entry (present ⟨10,0⟩)
def excused := {after with file.excuseDelay := true}
def hired := {daily with file.frame.directions := [instruction true false]}
def withoutStory := {hired with file.exhibit := none}
def lateAndHired := {after with file.frame.directions := [instruction true false]}

theorem distinct :
    late after = true ∧ arrears after = true ∧ read after .listed = some (.due,silent) ∧
    read {after with file.personal := [.regulation]} .listed =
      some (.due,{silent with mode := .mayDecline}) ∧
    late excused = true ∧ arrears excused = false ∧
    read excused .listed = some (.due,undecided) ∧ read excused = some (.due,silent) ∧
    grounds .examples (tender after.file .enforced) = [.overdue,.management] ∧
    read hired .listed = some (.due,instructed) ∧
    read withoutStory .listed = some (.due,instructed) ∧
    reasonOnDay .examples hired.file .enforced = some .order ∧
    read {hired with file.personal := [.law]} =
      some (.due,{instructed with mode := .mayDecline}) ∧
    arrears lateAndHired = true ∧
    grounds .listed (tender lateAndHired.file .enforced) = [.order] ∧
    read {daily with file.frame.directions := [{instruction true false with time := ⟨9,2⟩}]} =
      some (.due,silent) ∧
    read {daily with file.frame.directions := [{instruction true false with time := ⟨9,1⟩}]} =
      none := by
  repeat' first | apply And.intro | rfl


def risk := {lease with defaultAt := ⟨9,0⟩,rightAt := ⟨9,1⟩,foreclosure := ⟨9,2⟩}
def credit (a : Lease) := entry (attach offered (.securedCredit 10 a))
def protectedRight : Report := {silent with assessment := .excludesInStrictSense .keepLease}

theorem independent :
    arrears (credit risk) = false ∧
    reasonOnDay .listed (credit risk).file .enforced = some .loss ∧
    read (credit risk) .listed = some (.due,protectedRight) ∧
    read {(credit risk) with file.personal := [.essence]} .listed =
      some (.due,{protectedRight with mode := .mayDecline}) ∧
    read (credit {risk with target := 81}) .listed = some (.due,openCase) ∧
    run .listed (credit risk) .rightArises offeredAt .both = some (.due,openCase) ∧
    read (entry HelperBasis.Tests.dangerOnly .instant) .listed = some (.due,protectedRight) ∧
    read (entry HelperBasis.Tests.resident .instant) =
      some (.due,{silent with assessment := .excludesInStrictSense .keepHome}) ∧
    read (entry (attach offered (.housing HelperBasis.Tests.home))) = some (.due,openCase) := by
  repeat' first | apply And.intro | rfl

theorem replies :
    run .examples daily .enforced (log .decline) .both =
      some (.due,{silent with reply := some .decline, received := some false}) ∧
    run .listed daily .enforced (log .accept) .both =
      some (.due,{undecided with reply := some .accept, received := some true}) ∧
    run .examples fixed .enforced (log .accept) .both =
      some (.prior .no,{undecided with reply := some .accept, received := some true}) ∧
    run .examples daily .enforced ⟨⟨9,0⟩,[]⟩ .both = none ∧
    run .examples daily .enforced ⟨⟨9,3⟩,[{HelperBasis.Tests.yes with uid := 8}]⟩ .both =
      none ∧
    run .examples daily .enforced ⟨⟨9,3⟩,[{HelperBasis.Tests.yes with what.offer := 12}]⟩ .both =
      some (.due,silent) := by
  repeat' first | apply And.intro | rfl

def validFrom (u : Moment) (v : Option Moment) :=
  {daily with term := .calendar offered.frame.principal ⟨u,v⟩ day9}

def endAt9 (x : Input) :=
  {x with early := some ⟨{start with untilTime := some ⟨9,9⟩},ban⟩}

theorem dates :
    read (validFrom ⟨9,2⟩ none) = none ∧
    read (validFrom ⟨9,1⟩ none) = some (.due,silent) ∧
    read (validFrom ⟨8,0⟩ (some ⟨9,1⟩)) = none ∧
    read (validFrom ⟨8,0⟩ (some ⟨9,2⟩)) = some (.due,silent) ∧
    read (endAt9 daily) = some (.due,silent) ∧
    read (endAt9 (precise 8)) = some (.prior .no,undecided) ∧
    setting (endAt9 (precise 9)) = none ∧
    read (endAt9 (precise 9)) = some (.due,silent) ∧
    setting (precise 9) = some ban ∧ read (precise 9) = some (.due,silent) := by
  repeat' first | apply And.intro | rfl



def edited (d : Delivery) :=
  entry (attach {offered with frame.proposal.what := d} (.fertilizer order))
def withClause (c : Timing.Clause) :=
  {daily with term := .calendar offered.frame.principal start c}

theorem rejectShortcut :
    read {daily with term := .calendar {offered.frame.principal with source := 99} start day9} = none ∧
    read (withClause {day9 with fixed := some (Timing.day 8)}) = none ∧
    read (withClause {day9 with fixed := none}) = none ∧
    read (withClause {day9 with form := .demand}) = none ∧
    read {daily with place := 5} = none ∧
    read {daily with places := []} = none ∧
    read {daily with file.otherDefect := true} = none ∧
    read (edited {offered.frame.proposal.what with units := 99}) = none ∧
    read (edited {offered.frame.proposal.what with units := 101}) = none ∧
    read (edited {offered.frame.proposal.what with giver := 10}) = none ∧
    read (edited {offered.frame.proposal.what with recipient := 21}) = none ∧
    read {daily with file.frame.jobs := [staff]} = none ∧
    read {daily with file := HelperBasis.Tests.otherOffer offered} = some (.due,openCase) ∧
    read {daily with file.exhibit := none} = some (.due,openCase) := by
  repeat' first | apply And.intro | rfl



theorem notFromFile :
    ¬∃ g : File → Option Edition → Modality, ∀ x ∈ [fixed,daily], ∀ t z,
       read x = some (t,z) → g x.file x.early = z.mode := by
  rintro ⟨g,h⟩
  have p : g offered daily.early = .unresolved :=
    h fixed (by simp) (.prior .no) undecided rfl
  have d : g offered daily.early = .required :=
    h daily (by simp) .due silent rfl
  cases p.symm.trans d

theorem exactBan (v l j s t z) (ok : run v fixed l j s = some (t,z)) :
    z.mode ≠ .required := by
  intro h
  have y := ((required_iff v fixed l j s t z ok).mp h).2.1
  cases s <;> cases y

theorem recoverHere :
    run .examples daily .enforced offeredAt .both = some (.due,silent) ∧
    run .listed daily .enforced offeredAt .both = some (.due,undecided) :=
  recover daily .enforced offeredAt .both (.prior .no) undecided
    ((applicable_iff ..).mp rfl) ((onDate_iff ..).mp rfl) ((place_iff ..).mp rfl)
    rfl rfl (by decide)

end Dogma.Foreign.HelperBasis.TenderOnDay.Tests
