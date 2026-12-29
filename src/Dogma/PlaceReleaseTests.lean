import Dogma.PlaceReleaseAgreement

set_option autoImplicit false
namespace Dogma.Redress.Release.PlaceRelease.Tests
open JointAnswer (Terms Pair)


def cut : Moment := ⟨12,2⟩
def fee : Item Accepted.Sum := ⟨82,73,⟨12,1⟩,⟨.penalty,41,1,2,5,5⟩⟩
def loss : Item Accepted.Sum := ⟨81,73,⟨12,0⟩,⟨.damages,41,1,2,30,30⟩⟩
def file (site day : Nat) (bad : Bool) (r : Evidence) : Accepted.File :=
  ⟨⟨⟨41,73,9,.agreement,1,2,.doAct,.thing 7,1⟩,⟨10,0⟩,[⟨.term,7⟩]⟩,
    ⟨⟨80,73,⟨day,0⟩,⟨41,1,2,.thing 7,1⟩⟩,site,true⟩,
    bad,⟨83,73,cut,⟨2,41,80,r⟩⟩,[loss,fee],false⟩

def base : Terms := ⟨.usual,.yes,5,30⟩
def special : Terms := {base with rule := .replace}
def misplaced := file 8 10 false .no
def taken := file 8 10 false .yes
def answer (v : Accepted.View) (s : Terms) (f : Accepted.File) := study v (some s) f cut

theorem restored :
    place misplaced = .no ∧ Accepted.conforms misplaced = false ∧
    Accepted.entered misplaced cut = true ∧ Accepted.bothBefore misplaced = true ∧
    JointAnswer.study .acceptance (some base) misplaced cut = ⟨.outside,none,none,[]⟩ ∧
    answer .acceptance base misplaced =
      ⟨.ok,some ⟨5,30,5,30⟩,some .no,[⟨⟨.remains,false,false,true,false⟩,false⟩]⟩ ∧
    answer .acceptance special misplaced =
      ⟨.ok,some ⟨5,30,5,30⟩,some .yes,[⟨⟨.remains,false,false,true,false⟩,true⟩]⟩ ∧
    (answer .acceptance special misplaced).cases.map Pair.obligation = [.ended] ∧
    (answer .acceptance special misplaced).cases.map Pair.explained = [some .compensation] ∧
    (answer .acceptance special taken).cases.map Pair.explained = [some .both] ∧
    (answer .quotation special misplaced).cases.map Pair.obligation = [.ended] ∧
    (answer .quotation special misplaced).cases.map Pair.explained = [none] := by
  repeat' first | apply And.intro | rfl

theorem preciseGap (v : Accepted.View) (s : Terms) :
    JointAnswer.study v (some s) misplaced cut = ⟨.outside,none,none,[]⟩ ∧
    ((∃ p, p ∈ (answer v s misplaced).cases) ↔
      JointAnswer.Specified s misplaced ∧ s.scope ≠ .conflict) := by
  refine ⟨rfl,?_⟩
  rw [answer,complete]
  have fr : Accepted.Frame misplaced cut := (Accepted.entered_iff ..).mp rfl
  have dev : Deviation misplaced := (grade_no_iff ..).mp rfl
  rw [Eligible,and_iff_right fr,and_iff_right (show misplaced.otherGround = false from rfl),
    and_iff_right dev,and_iff_left (show misplaced.decision.what.finalReceipt ≠ .conflict by decide)]



theorem proper :
    let f := file 7 10 false .yes
    let a := review .quotation (some special) f cut
    a.gradeAtDecision = some .yes ∧ a.delivery = .ended ∧
    a.joint = ⟨.outside,none,none,[]⟩ ∧
    (review .quotation none f cut).delivery = .ended ∧
    (review .quotation none (file 7 10 false .no) cut).delivery = .ended ∧
    (review .acceptance (some base) taken cut).prescribed = [⟨.term,7⟩] ∧
    (review .acceptance (some base) taken cut).actual = 8 ∧
    (review .acceptance (some base) taken cut).inspection = ⟨true,true,true,.no,true⟩ ∧
    (review .acceptance (some base) taken cut).gradeAtDecision = some .no ∧
    (review .acceptance (some base) taken cut).delivery = .noConclusion := by
  repeat' first | apply And.intro | rfl

def compareViews (f : Accepted.File) :=
  let acts := fun v => (answer v base f).cases.map fun p =>
    (p.act.late,p.act.qualityIssue,p.obligation)
  (place f,acts .acceptance,acts .qualitySurvives,acts .quotation)

theorem eight :
    compareViews (file 7 10 false .yes) = (.yes,[],[],[]) ∧
    compareViews taken = (.no,[(false,false,.ended)],[(false,false,.ended)],
      [(false,false,.noConclusion)]) ∧
    compareViews (file 7 11 false .yes) = (.yes,[(true,false,.ended)],[(true,false,.ended)],
      [(true,false,.noConclusion)]) ∧
    compareViews (file 7 10 true .yes) = (.yes,[(false,true,.ended)],[(false,true,.remains)],
      [(false,true,.noConclusion)]) ∧
    compareViews (file 8 11 false .yes) = (.no,[(true,false,.ended)],[(true,false,.ended)],
      [(true,false,.noConclusion)]) ∧
    compareViews (file 8 10 true .yes) = (.no,[(false,true,.ended)],[(false,true,.remains)],
      [(false,true,.noConclusion)]) ∧
    compareViews (file 7 11 true .yes) = (.yes,[(true,true,.ended)],[(true,true,.remains)],
      [(true,true,.noConclusion)]) ∧
    compareViews (file 8 11 true .yes) = (.no,[(true,true,.ended)],[(true,true,.remains)],
      [(true,true,.noConclusion)]) := by
  repeat' first | apply And.intro | rfl

def sources (rs : List Standard.Rule) (f : Accepted.File := misplaced) :=
  {f with order := {f.order with atPlace := rs}}

theorem noFalseBreach :
    let u := sources []
    let c := sources [⟨.term,7⟩,⟨.law,8⟩]
    let a := sources [⟨.term,7⟩,⟨.custom,8⟩]
    let b := sources [⟨.custom,7⟩,⟨.ordinary,8⟩]
    place u = .unknown ∧ place c = .conflict ∧
    Accepted.conforms u = false ∧ Accepted.conforms c = false ∧
    (answer .acceptance special u).status = .outside ∧
    (answer .acceptance special c).status = .outside ∧
    place a = .no ∧ (answer .acceptance special a).money = some .yes ∧
    place b = .yes ∧ (answer .acceptance special b).status = .outside ∧
    (answer .acceptance special (sources [] (file 8 11 false .no))).status = .ok ∧
    (review .acceptance (some base) (sources c.order.atPlace (file 8 10 true .no)) cut).inspection.place
      = .conflict ∧
    (answer .acceptance base (sources c.order.atPlace (file 8 10 true .no))).status = .ok := by
  repeat' first | apply And.intro | rfl

theorem disputed :
    let f := file 8 10 false .unknown
    let s := {special with scope := .unknown}
    let a := answer .acceptance s f
    a.money = some .unknown ∧
    (a.cases.map fun p => (p.act.finalReceipt,p.paymentReleases,p.obligation,p.explained)) =
      [(false,false,.remains,some .neither),(false,true,.ended,some .compensation),
       (true,false,.ended,some .acceptance),(true,true,.ended,some .both)] ∧
    answer .acceptance {s with scope := .conflict} f = ⟨.contradiction,none,none,[]⟩ ∧
    answer .acceptance s (file 8 10 false .conflict) = ⟨.contradiction,none,none,[]⟩ ∧
    (answer .qualitySurvives base taken).cases.map Pair.explained = [some .acceptance] ∧
    (answer .qualitySurvives base (file 8 10 true .yes)).cases.map Pair.explained =
      [some .neither] := by
  repeat' first | apply And.intro | rfl

def pact : Pact := ⟨.yes,73,41,[⟨true,false,false⟩],5,30⟩
def versions (c : Pact) (f : Accepted.File) :=
  (inquire .acceptance c f cut).map fun w => (w.terms,w.joint.money,w.joint.cases.map Pair.obligation)

theorem realScope :
    let lateOnly := {pact with patterns := [⟨false,true,false⟩]}
    let wrong := {special with scope := .no}
    let absent := {base with scope := .no}
    let both := file 8 11 false .no
    versions pact misplaced = [(some special,some .yes,[.ended])] ∧
    versions {pact with existsForParties := .no} misplaced = [(some absent,some .no,[.remains])] ∧
    versions lateOnly misplaced = [(some wrong,some .no,[.remains])] ∧
    versions lateOnly (file 7 11 false .no) = [(some special,some .yes,[.ended])] ∧
    versions {pact with debt := 42} misplaced = [(some wrong,some .no,[.remains])] ∧
    versions {pact with deal := 72} misplaced = [(some wrong,some .no,[.remains])] ∧
    versions pact both = [(some wrong,some .no,[.remains])] ∧
    versions {pact with patterns := [⟨true,true,false⟩]} both = [(some special,some .yes,[.ended])] ∧
    versions {pact with existsForParties := .unknown} misplaced =
      [(some absent,some .no,[.remains]),(some special,some .yes,[.ended])] ∧
    versions {pact with existsForParties := .conflict} misplaced = [] ∧
    versions lateOnly (sources [] both) =
      [(some {special with scope := .unknown},some .unknown,[.remains,.ended])] := by
  repeat' first | apply And.intro | rfl

def withPayments (es : List (Item Accepted.Sum)) := {misplaced with awards := es}
def first : Item Accepted.Sum :=
  {fee with uid := 79,time := ⟨11,1⟩,what := {fee.what with paid := 1}}
def four := {fee with what := {fee.what with paid := 4}}
def splitBill := withPayments [first,loss,four]
def partialBill := withPayments [loss,four]
def pay (f : Accepted.File) := answer .acceptance special f

theorem partialPayments :
    Accepted.bothBefore splitBill = true ∧
    pay splitBill = pay misplaced ∧
    (pay splitBill).figures = some ⟨5,30,5,30⟩ ∧
    (pay partialBill).figures = some ⟨5,30,4,30⟩ ∧
    (pay partialBill).money = some .no ∧
    (pay partialBill).cases.map Pair.obligation = [.remains] ∧
    (pay (withPayments [{loss with what := {loss.what with paid := 31}},four])).money = some .no ∧
    (pay (withPayments [{first with what := {first.what with payer := 9}},loss,four])) =
      pay partialBill ∧
    (pay (withPayments [first,loss,{four with what := {four.what with fullAmount := 4}}])).status =
      .mismatched ∧
    (pay (withPayments [first,loss,{four with uid := first.uid}])).status = .malformed ∧
    (answer .acceptance {special with scope := .unknown} partialBill).money = some .no ∧
    (answer .acceptance {special with rule := .keep} splitBill).money = some .no := by
  repeat' first | apply And.intro | rfl

theorem zeroAndCut :
    let x := withPayments [loss]
    let z := {special with penalty := 0}
    let later := withPayments [loss,{fee with time := ⟨13,0⟩}]
    Accepted.bothBefore x = false ∧ (answer .acceptance z x).money = some .yes ∧
    (pay x).money = some .no ∧ (pay x).figures = some ⟨5,30,0,30⟩ ∧
    (answer .acceptance {z with damages := 0} (withPayments [])).money = some .no ∧
    study .acceptance none x cut = ⟨.missingAssessment,none,none,[]⟩ ∧
    (study .acceptance (some special) misplaced ⟨12,1⟩).status = .premature ∧
    (pay (withPayments [loss,{fee with time := cut}])).status = .malformed ∧
    Accepted.met later ⟨14,0⟩ .penalty = true ∧
    study .acceptance (some special) later ⟨14,0⟩ = pay x ∧
    pay (withPayments [{fee with time := ⟨9,0⟩},loss]) = pay x ∧
    pay (withPayments [loss,{fee with what := {fee.what with debt := 42}}]) = pay x ∧
    pay (withPayments [loss,{fee with what := {fee.what with recipient := 4}}]) = pay x ∧
    pay (withPayments [loss,{fee with deal := 74}]) = pay x := by
  repeat' first | apply And.intro | rfl

theorem malformed :
    (pay {misplaced with otherGround := true}).status = .otherGround ∧
    (pay {misplaced with goods := {misplaced.goods with received := false}}).status = .malformed ∧
    (pay {misplaced with decision := {misplaced.decision with
      what := {misplaced.decision.what with forEvent := 81}}}).status = .malformed ∧
    (pay {misplaced with decision := {misplaced.decision with
      what := {misplaced.decision.what with byWhom := 1}}}).status = .malformed ∧
    (pay (withPayments [fee,loss])).status = .malformed := by
  repeat' first | apply And.intro | rfl



theorem counterexamples :
    (¬∀ f, Accepted.Frame f cut → Accepted.conforms f = false → Deviation f) ∧
    (¬∀ f p, p ∈ (answer .qualitySurvives base f).cases →
      f.faulty = false → p.act.finalReceipt = true → p.act.late = true) ∧
    (¬∀ f, Accepted.bothBefore f = true → (pay f).money = some .yes) := by
  refine ⟨?_,?_,?_⟩
  · intro conjecture
    have d := conjecture (sources []) ((Accepted.entered_iff ..).mp rfl) rfl
    have n : grade (sources []) ≠ .no := by decide
    exact n ((grade_no_iff ..).mpr d)
  · intro conjecture
    let p : Pair := ⟨⟨.ended,false,false,true,true⟩,false⟩
    have m : p ∈ (answer .qualitySurvives base taken).cases := List.mem_cons_self ..
    exact Bool.false_ne_true (conjecture taken p m rfl rfl)
  · intro conjecture
    let f := withPayments [{loss with what := {loss.what with fullAmount := 29}},fee]
    have bad : (pay f).money ≠ some .yes := by decide
    exact bad (conjecture f rfl)


theorem finalCases :
    (review .quotation none (file 7 10 false .yes) cut).mayEnd = true ∧
    (review .acceptance (some base) misplaced cut).mayEnd = false ∧
    (review .acceptance (some base) taken cut).mayEnd = true ∧
    (review .quotation (some base) taken cut).mayEnd = false ∧
    (review .quotation (some special) misplaced cut).mayEnd = true ∧
    (review .acceptance (some base) (file 8 10 true .yes) cut).mayEnd = true ∧
    (review .qualitySurvives (some base) (file 8 10 true .yes) cut).mayEnd = false ∧
    (answer .qualitySurvives base {file 8 10 true .yes with awards := [loss,four]}).cases.map
        Pair.obligation = [.noConclusion] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.PlaceRelease.Tests
