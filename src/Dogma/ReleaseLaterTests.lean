import Dogma.ReleaseLater
import Dogma.PlaceReleaseTests

set_option autoImplicit false

namespace Dogma.Redress.Release.Later.Tests
open PlaceRelease (Pact Pattern)
open JointAnswer (Terms Pair)
open Chattel (Election)



def cut : Moment := ⟨8,1⟩
def fee : Wire := ⟨102,21,⟨6,0⟩,⟨.penalty,64,1,2,2,2⟩⟩
def first : Wire := ⟨103,21,⟨7,0⟩,⟨.damages,64,1,2,3,1⟩⟩
def last : Wire := ⟨104,21,⟨8,0⟩,⟨.damages,64,1,2,3,2⟩⟩
def sale (r : Evidence) : Accepted.File :=
  ⟨⟨⟨64,21,17,.agreement,1,2,.doAct,.thing 37,1⟩,⟨4,0⟩,[⟨.term,7⟩]⟩,
   ⟨⟨101,21,⟨5,0⟩,⟨64,1,2,.thing 37,1⟩⟩,8,true⟩,true,
   ⟨105,21,⟨7,1⟩,⟨2,64,101,r⟩⟩,[fee,first,last],false⟩
def f := sale .no
def clause : Clause := { pact := ⟨.yes,21,64,[⟨true,true,true⟩],2,3⟩ }
def terms := clause.pact.terms f true
def normal : Policy := { rule := .usual, scope := .unknown }
def plan := standard terms
def bills := two terms

def debt (w : Report) := w.cases.map fun a =>
  (a.entitled,a.route,a.initial.debt,a.current.debt,a.current.units,a.newRelease)
def cash (w : Report) := w.cases.map fun a =>
  (a.initial.tender.act.paidBoth,a.current.tender.act.paidBoth,
   a.initial.tender.paymentReleases,a.current.tender.paymentReleases)
def see (p : Policy) (x : Accepted.File := f) (t : Moment := cut) :=
  review .acceptance bills p x t

theorem afterDecision :
    let old := (PlaceRelease.review .acceptance (some terms) f cut).joint
    let w := see plan
    let u := see {normal with scope := .no}
    old.figures = some ⟨2,3,2,1⟩ ∧ old.money = some .no ∧
    old.cases = w.cases.map (fun a => a.initial.tender) ∧
    old.cases.map Pair.obligation = [.remains] ∧
    w.status = .ok ∧ w.atDecision = ⟨7,1⟩ ∧ w.asOf = cut ∧
    w.inspection = ⟨true,true,false,.no,true⟩ ∧
    w.lines = [⟨fine terms,⟨2,0,0⟩,0,⟨2,0,0⟩⟩,⟨loss terms,⟨1,2,0⟩,2,⟨3,0,0⟩⟩] ∧
    figures terms f cut = ⟨2,3,2,3⟩ ∧
    ledger (JointAnswer.accountFile terms f) cut (wires f cut) = ⟨2,3,2,3⟩ ∧
    released .both .distinct (JointAnswer.accountFile terms f) cut (wires f cut) = .yes ∧
    cash w = [(false,true,false,true)] ∧
    debt w = [(true,.value,.remains,.ended,some 0,true)] ∧
    (inquire .acceptance clause f cut) = [(true,w)] ∧
    cash u = [(false,true,false,false)] ∧ u.lines = w.lines ∧
    debt u = [(false,.delivery,.remains,.remains,some 1,false)] := by
  repeat' first | apply And.intro | rfl

theorem timeLimit :
    let before := see plan f ⟨7,1⟩
    let exactCut := see plan f ⟨8,0⟩
    let final := see {plan with payUntil := .decision}
    (see plan f ⟨7,0⟩).status = .premature ∧
    before.lines = [⟨fine terms,⟨2,0,0⟩,0,⟨2,0,0⟩⟩,⟨loss terms,⟨1,2,0⟩,0,⟨1,2,0⟩⟩] ∧
    cash before = [(false,false,false,false)] ∧ exactCut.cases = (see plan).cases ∧
    final.lines = (see plan).lines ∧
    cash final = [(false,true,false,false)] ∧
    debt final = [(true,.value,.remains,.remains,some 1,false)] := by
  repeat' first | apply And.intro | rfl

def elect (d : Option Declaration) : Policy := {plan with mode := .election .creditor d}
def paper := declaration .creditor f .value

theorem election :
    let demand := see (elect (some paper)) f ⟨7,1⟩
    let paid := see (elect (some paper))
    let keep := see (elect (some {paper with route := .delivery}))
    let bad := fun d => debt (see (elect (some d)))
    let no := [(true,Election.delivery,Accepted.State.remains,Accepted.State.remains,some 1,false)]
    debt demand = [(true,.value,.remains,.remains,some 1,false)] ∧
    cash demand = [(false,false,false,false)] ∧
    debt paid = [(true,.value,.remains,.ended,some 0,true)] ∧
    paid.lines = keep.lines ∧ debt keep = no ∧ debt (see (elect none)) = no ∧
    bad {paper with byWhom := 1} = no ∧ bad {paper with deal := 22} = no ∧
    bad {paper with debt := 65} = no ∧ bad {paper with decision := 106} = no ∧
    bad {paper with event := 102} = no ∧ bad {paper with time := cut} = no ∧
    debt (see {(elect (some paper)) with rule := .usual}) =
      [(false,.delivery,.remains,.remains,some 1,false)] ∧
    debt (see {plan with mode := .election .debtor (some (declaration .debtor f .value))}) =
      debt paid := by
  repeat' first | apply And.intro | rfl

def titles (c : Clause) := (inquire .acceptance c f cut).map fun w => (w.1,debt w.2)
theorem agreement :
    let c := clause.pact
    let tryP := fun z => titles {clause with pact := z}
    let no := [(true,[(false,Election.delivery,Accepted.State.remains,Accepted.State.remains,
      some 1,false)])]
    let ordinary := [(false,[(false,Election.delivery,Accepted.State.remains,Accepted.State.remains,
      some 1,false)])]
    tryP {c with debt := 65} = no ∧ tryP {c with deal := 22} = no ∧
    tryP {c with patterns := [⟨false,true,true⟩]} = no ∧
    tryP {c with patterns := [⟨true,false,true⟩,⟨true,true,false⟩]} = no ∧
    tryP {c with existsForParties := .no} = ordinary ∧
    tryP {c with existsForParties := .unknown} = ordinary ++ titles clause ∧
    tryP {c with existsForParties := .conflict} = [] ∧
    titles clause = [(true,[(true,.value,.remains,.ended,some 0,true)])] := by
  repeat' first | apply And.intro | rfl

def ordinary : Policy := {normal with scope := .no}
def states (v : Accepted.View) (p : Policy) (x : Accepted.File) :=
  (review v bills p x cut).cases.map fun a =>
    (a.initial.debt,a.current.debt,a.current.tender.act.paidBoth,a.newRelease)

theorem earlyAcceptance :
    let g := sale .yes
    let dated := {ordinary with qualityAt := .decision}
    let early := {g with decision := {g.decision with time := ⟨5,1⟩}}
    states .acceptance ordinary g = [(.ended,.ended,true,false)] ∧
    states .qualitySurvives ordinary g = [(.noConclusion,.remains,true,false)] ∧
    states .qualitySurvives dated g = [(.noConclusion,.noConclusion,true,false)] ∧
    states .quotation ordinary g = [(.noConclusion,.noConclusion,true,false)] ∧
    states .acceptance plan early = [(.ended,.ended,true,false)] ∧
    (see plan early).cases.map (fun a =>
      (a.initial.tender.explained,a.current.tender.explained)) =
      [(some .acceptance,some .both)] ∧
    (see plan early).lines = [⟨fine terms,⟨0,2,0⟩,2,⟨2,0,0⟩⟩,⟨loss terms,⟨0,3,0⟩,3,⟨3,0,0⟩⟩] := by
  repeat' first | apply And.intro | rfl

def site (n : Nat) (r : Evidence) (bad : Bool := false) (whereAt : Nat := 8) : Accepted.File :=
  let z := PlaceRelease.Tests.file whereAt 10 bad r
  {z with order := {z.order with claim := {z.order.claim with units := n}}}

def base41 := PlaceRelease.Tests.base
def end41 := PlaceRelease.Tests.cut
def analysis41 (v : Accepted.View) (x : Accepted.File) :=
  review v (two base41) (standard base41) x end41
def units41 (v : Accepted.View) (x : Accepted.File) :=
  (analysis41 v x).cases.map fun a => (a.current.tender.obligation,a.current.debt,a.current.units)

theorem quantityLimit :
    let x := site 2 .no false 7
    let y := site 2 .no
    let a := analysis41 .acceptance x
    let b := analysis41 .qualitySurvives y
    Accepted.entered x end41 = false ∧ Accepted.entered y end41 = false ∧
    (PlaceRelease.review .acceptance (some base41) x end41).joint.status = .malformed ∧
    (PlaceRelease.review .acceptance (some base41) y end41).joint.status = .malformed ∧
    a.inspection = ⟨true,false,true,.yes,true⟩ ∧ b.inspection = ⟨true,false,true,.no,true⟩ ∧
    a.status = .ok ∧ b.status = .ok ∧
    a.lines = [⟨fine base41,⟨5,0,0⟩,0,⟨5,0,0⟩⟩,⟨loss base41,⟨30,0,0⟩,0,⟨30,0,0⟩⟩] ∧
    a.lines = b.lines ∧ cash a = [(true,true,false,false)] ∧ cash b = cash a ∧
    units41 .acceptance x = [(.remains,.remains,some 2)] ∧
    units41 .qualitySurvives y = [(.remains,.remains,some 2)] ∧
    units41 .acceptance y = units41 .qualitySurvives y ∧
    units41 .qualitySurvives x = units41 .acceptance x := by
  repeat' first | apply And.intro | rfl

theorem views :
    let g := site 1 .yes
    let h := site 2 .yes
    let k := site 2 .yes true
    units41 .acceptance g = [(.ended,.ended,some 0)] ∧
    units41 .qualitySurvives g = [(.ended,.ended,some 0)] ∧
    units41 .acceptance h = [(.ended,.remains,some 1)] ∧
    units41 .qualitySurvives h = [(.ended,.remains,some 1)] ∧
    units41 .acceptance (site 2 .yes false 7) = [(.ended,.remains,some 1)] ∧
    units41 .qualitySurvives (site 2 .yes false 7) = [(.ended,.remains,some 1)] ∧
    units41 .acceptance k = [(.ended,.remains,some 1)] ∧
    units41 .qualitySurvives k = [(.remains,.remains,some 2)] ∧
    units41 .acceptance (site 1 .yes true) = [(.ended,.ended,some 0)] ∧
    units41 .qualitySurvives (site 1 .yes true) = [(.remains,.remains,some 1)] ∧
    (analysis41 .acceptance (site 1 .yes false 7)).status = .outside := by
  repeat' first | apply And.intro | rfl

def placeTerm : Clause := {pact := ⟨.yes,73,41,[⟨true,false,false⟩],5,30⟩}
def byPlace (c : Clause) (x : Accepted.File) := (inquire .acceptance c x end41).map fun w =>
  w.2.cases.map fun a => (a.entitled,a.current.tender.paymentReleases,a.current.units)
theorem quantityScope :
    let x := site 2 .no
    let partialTerm := {placeTerm with shortage := placeTerm.pact.patterns}
    let all := {partialTerm with reach := .entire}
    byPlace placeTerm (site 1 .no) = [[(true,true,some 0)]] ∧
    byPlace placeTerm x = [[(false,false,some 2)]] ∧
    byPlace partialTerm x = [[(true,true,some 1)]] ∧
    byPlace all x = [[(true,true,some 0)]] ∧
    byPlace all (site 2 .no false 7) = [[(false,false,some 2)]] := by
  repeat' first | apply And.intro | rfl


def extra : Wire := ⟨106,21,cut,⟨.damages,64,1,2,4,4⟩⟩
def third : Bill := ⟨9,.damages,4⟩
def several : Sheet :=
  ⟨[fine terms,loss terms,third],fun id k => if id = 106 then 9 else bills.tag id k⟩
def multiple (xs : List Wire) (p : Policy := elect (some paper)) (s : Sheet := several) :=
  review .acceptance s p {f with awards := xs} cut

theorem sharedChoice :
    let xs := [fee,first,last,extra]
    let ok := multiple xs
    let hold := multiple xs (elect (some {paper with route := .delivery}))
    let disputed := multiple xs {(elect (some paper)) with scope := .unknown}
    let missing := multiple [fee,first,last]
    ok.lines = (see plan).lines ++ [⟨third,⟨0,4,0⟩,4,⟨4,0,0⟩⟩] ∧
    hold.lines = ok.lines ∧ disputed.lines = ok.lines ∧
    debt ok = [(true,.value,.remains,.ended,some 0,true)] ∧
    debt hold = [(true,.delivery,.remains,.remains,some 1,false)] ∧
    debt disputed = [(false,.delivery,.remains,.remains,some 1,false),
                      (true,.value,.remains,.ended,some 0,true)] ∧
    cash missing = [(false,false,false,false)] ∧
    debt missing = [(true,.value,.remains,.remains,some 1,false)] := by
  repeat' first | apply And.intro | rfl




theorem attack :
    let x := {last with what := {last.what with paid := 4}}
    let y := {extra with what := {extra.what with paid := 2}}
    let over := multiple [fee,first,x,y]
    let copied := multiple [fee,first,last,{extra with uid := last.uid}]
    let sameId := {several with bills := [fine terms,loss terms,third,third]}
    let duplicate := multiple [fee,first,last,extra] plan sameId
    let lost := multiple [fee,first,last,extra] plan bills
    let z := {several with tag := fun _ _ => 0}
    first.what.paid + x.what.paid + y.what.paid = terms.damages + third.face ∧
    over.lines = [⟨fine terms,⟨2,0,0⟩,0,⟨2,0,0⟩⟩,⟨loss terms,⟨1,2,0⟩,4,⟨3,0,2⟩⟩,
      ⟨third,⟨0,4,0⟩,2,⟨2,2,0⟩⟩] ∧ cash over = [(false,false,false,false)] ∧
    debt over = [(true,.value,.remains,.remains,some 1,false)] ∧
    copied.status = .malformed ∧ copied.cases = [] ∧
    duplicate.status = .mismatched ∧ duplicate.cases = [] ∧ lost.status = .mismatched ∧
    (multiple [fee,first,last,extra] plan z).status = .mismatched ∧
    (multiple [fee,first,extra,last]).status = .malformed := by
  repeat' first | apply And.intro | rfl

def change (w : Wire) : Accepted.File := {f with awards := [fee,first,w]}
def tailReport (w : Wire) := see plan (change w)
theorem identity :
    let small := tailReport {last with what := {last.what with paid := 1}}
    let altered := {last with what := {last.what with fullAmount := 4}}
    let absent := see plan {f with awards := [fee,first]}
    let future := {last with uid := first.uid,time := ⟨8,2⟩}
    let d := f.decision
    let invalidate := fun q => (see plan {f with decision := q}).status
    cash small = [(false,false,false,false)] ∧
    debt small = [(true,.value,.remains,.remains,some 1,false)] ∧
    tailReport {last with deal := 20} = absent ∧
    tailReport {last with what := {last.what with debt := 63}} = absent ∧
    tailReport {last with what := {last.what with payer := 3}} = absent ∧
    tailReport {last with what := {last.what with recipient := 3}} = absent ∧
    (tailReport altered).status = .mismatched ∧
    (see plan (change altered) d.time).cases = (see plan f d.time).cases ∧
    (tailReport {last with time := d.time}).status = .malformed ∧
    (tailReport {last with uid := d.uid}).status = .malformed ∧
    (tailReport {last with uid := first.uid}).status = .malformed ∧
    tailReport future = absent ∧ (see plan (change future) ⟨8,2⟩).status = .malformed ∧
    invalidate {d with what := {d.what with forEvent := first.uid}} = .malformed ∧
    invalidate {d with what := {d.what with byWhom := 1}} = .malformed ∧
    invalidate {d with time := f.goods.act.time} = .malformed ∧
    (see plan (sale .conflict)).status = .contradiction ∧
    (see {plan with scope := .conflict}).status = .contradiction ∧
    (see plan {f with otherGround := true}).status = .otherGround ∧
    (analysis41 .acceptance (site 0 .yes)).status = .malformed := by
  repeat' first | apply And.intro | rfl

theorem noNetting :
    let x := PlaceRelease.Tests.misplaced
    let d := PlaceRelease.Tests.loss
    let p := PlaceRelease.Tests.fee
    let bad := {x with awards := [{d with what := {d.what with paid := 31}},
      {p with what := {p.what with paid := 4}}]}
    let zero := {terms with penalty := 0, damages := 0}
    let only := {terms with penalty := 0}
    byPlace placeTerm bad = [[(true,false,some 1)]] ∧
    cash (review .acceptance (two only) plan {f with awards := [first,last]} cut) =
      [(false,false,false,true)] ∧
    cash (review .acceptance (two zero) plan {f with awards := []} cut) =
      [(false,false,false,false)] ∧
    (review .acceptance {bills with bills := []} plan {f with awards := []} cut).status =
      .missingAssessment := by
  repeat' first | apply And.intro | rfl

theorem branches :
    let g := sale .unknown
    let p := {plan with scope := .unknown}
    let x := see p g
    let h := {g with order := {g.order with atPlace := []}}
    let k := {g with order := {g.order with atPlace := [⟨.term,7⟩,⟨.law,8⟩]}}
    let clash := see (clause.policy k true) k
    x.lines = (see plan).lines ∧
    x.cases.map (fun a => (a.initial.tender.act.finalReceipt,a.scope,a.initial.debt,
      a.current.debt,a.newRelease)) =
      [(false,false,.remains,.remains,false),(false,true,.remains,.ended,true),
       (true,false,.ended,.ended,false),(true,true,.ended,.ended,false)] ∧
    (see (clause.policy h true) h).cases = x.cases ∧
    clash.inspection.place = .conflict ∧ clash.status = .contradiction ∧
    clash.lines = x.lines ∧ clash.cases = [] := by
  repeat' first | apply And.intro | rfl



theorem notFrozen :
    ∃ s x t, PlaceRelease.Eligible s x t ∧ SpecifiedAt s x t ∧
      ∃ a ∈ (review .acceptance (two s) (standard s) x t).cases,
        a.initial.tender ∈ (PlaceRelease.review .acceptance (some s) x t).joint.cases ∧
        a.current.tender ∉ (PlaceRelease.review .acceptance (some s) x t).joint.cases ∧
        a.initial.debt = .remains ∧ a.current.debt = .ended := by
  have ok : PlaceRelease.Eligible terms f cut := (PlaceRelease.check_iff ..).mp rfl
  have j : SpecifiedAt terms f cut := (assignedTwo ..).mp ((matched_iff ..).mp rfl)
  let a := make .acceptance bills plan f cut false true
  have m : a ∈ (see plan).cases := List.mem_cons_self ..
  refine ⟨terms,f,cut,ok,j,a,m,?_,?_,rfl,rfl⟩
  · exact (project_iff _ _ _ _ _ ok.1 j).mp ⟨a,m,rfl⟩
  · intro n
    have u := ((PlaceRelease.study_iff ..).mp n).2.2
    obtain ⟨_,_,e⟩ := u
    have no : whole .both .distinct (JointAnswer.book terms f) = false := rfl
    have yes := (JointAnswer.settled_iff ..).mpr (e.mp rfl).2.1
    rw [no] at yes
    contradiction




def half (r : Evidence) : Accepted.File :=
  let x := sale r
  {x with order := {x.order with claim := {x.order.claim with units := 2}}}

theorem partialAfter :
    let yes := half .yes
    let no := half .no
    let xs := {clause with shortage := clause.pact.patterns}
    let all := {xs with reach := .entire}
    let lock := {all with payUntil := .decision}
    let narrower := review .qualitySurvives bills ordinary yes cut
    (see ordinary yes).lines = narrower.lines ∧ narrower.lines = (see plan).lines ∧
    (see ordinary yes).inspection = ⟨true,false,false,.no,true⟩ ∧
    debt (see ordinary yes) = [(false,.delivery,.remains,.remains,some 1,false)] ∧
    narrower.cases.map (fun a => (a.initial.units,a.current.units)) = [(none,some 2)] ∧
    debt (see (clause.policy no true) no) = [(false,.delivery,.remains,.remains,some 2,false)] ∧
    debt (see (xs.policy no true) no) = [(true,.value,.remains,.remains,some 1,false)] ∧
    debt (see (all.policy no true) no) = [(true,.value,.remains,.ended,some 0,true)] ∧
    debt (see (lock.policy no true) no) = [(true,.value,.remains,.remains,some 2,false)] ∧
    cash (see (lock.policy no true) no) = [(false,true,false,false)] := by
  repeat' first | apply And.intro | rfl

theorem unpaidTitle :
    let x := {f with awards := []}
    let authorised := {clause with mode := .election .creditor none}
    let byDeclaration := {authorised with mode := .election .creditor (some paper)}
    let casesAt := fun c => (inquire .acceptance c x cut).map fun z => debt z.2
    casesAt authorised = [[(true,.delivery,.remains,.remains,some 1,false)]] ∧
    casesAt byDeclaration = [[(true,.value,.remains,.remains,some 1,false)]] ∧
    (inquire .acceptance byDeclaration x cut).map (fun z => cash z.2) =
      [[(false,false,false,false)]] ∧
    (inquire .acceptance byDeclaration f cut).map (fun z => cash z.2) =
      [[(false,true,false,true)]] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Later.Tests
