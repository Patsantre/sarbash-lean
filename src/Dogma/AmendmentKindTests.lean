import Dogma.AmendmentKindBridge


set_option autoImplicit false
namespace Dogma.Unilateral.AmendmentKind.Tests

def strict : View := ⟨.expressOnly,.duration,.quotation⟩
def broad := {strict with construction := .allowImplied}

def band := Faith.Authority.band 90 110
def terms : TermRevision.Pact :=
  ⟨variation.c,rentDebt,⟨10,some 77⟩,.agreement,⟨.band 1 2,[],false⟩,true,2,.gratis⟩
def both : Document := ⟨terms,.change band .extension,.express⟩
def fact : Fees.Terms.Condition := ⟨12,7,⟨5,0⟩,(10,77)⟩
def copies (d e : Document) : Item Pair := ⟨7,7,⟨2,1⟩,((10,d),(20,e))⟩
def submit (d : Document) (r : Request) : Case :=
  let a := d.provision.act
  let q : Question := ⟨d.pact.sides,a,[⟨7,10,a,.agreement⟩],[],d.pact.prior⟩
  let m : Item Message := ⟨9,7,⟨5,1⟩,⟨⟨10,20,a⟩,7,d,r⟩⟩
  ⟨q,copies d d,m,[m],[fact],[],⟨7,0⟩,true,[]⟩

def offer (n : Nat) := submit both (.price n)
def period (n : Nat) := submit both (.revise (.term n))
def run := execute strict
def atTime (x : Case) (t : Moment) := {x with cut := t}
def eventAt (x : Case) (t : Moment) := {x with events := [{fact with time := t}]}
def newRent (n : Nat) : Revision :=
  ⟨7,9,{both with pact := {terms with debt := {rentDebt with units := n}}}⟩
def newTerm (n : Nat) : Revision :=
  ⟨7,9,{both with pact := {terms with current := ⟨n,some 77⟩}}⟩
def success : Answer := ⟨some .agreement,true,true,true,true,some (.revised (newRent 110))⟩

theorem attainable :
    Conclusion strict (offer 110) success ∧
    (∀ a, Conclusion strict (offer 110) a → a = success) ∧
    Exercised strict (period 12) := by
  have h : evaluate strict (offer 110) = success := rfl
  exact ⟨(result_iff ..).mp h, fun a g => ((result_iff ..).mpr g).symm.trans h,
    (exercise_iff ..).mp rfl⟩

theorem edges :
    run (offer 89) = none ∧ run (offer 90) = some (.revised (newRent 90)) ∧
    run (offer 100) = none ∧ evaluate strict (offer 110) = success ∧
    evaluate strict (offer 111) = {success with mandate := false, effect := none} ∧
    exerciseAt strict (submit {both with provision := .change .open .extension} (.price 111)) = true ∧
    run (submit {both with provision := .change .none .extension} (.price 110)) = none ∧
    run (submit {both with provision := .change .open .extension} (.price 0)) = none := by
  repeat' first | apply And.intro | rfl

def noCase := {success with circumstance := false, effect := none}

theorem timing :
    evaluate strict (eventAt (offer 110) ⟨5,0⟩) = success ∧
    evaluate strict (eventAt (offer 110) ⟨5,1⟩) = noCase ∧
    evaluate strict (eventAt (offer 110) ⟨5,2⟩) = noCase ∧
    evaluate strict {offer 110 with events := []} = noCase ∧
    run (eventAt (period 12) ⟨5,1⟩) = none ∧ run (eventAt (period 12) ⟨5,2⟩) = none ∧
    run (period 12) = some (.revised (newTerm 12)) ∧
    run (eventAt (offer 110) ⟨2,1⟩) = none ∧
    run {offer 110 with events := [{fact with what := (20,77)}]} = none ∧
    run {offer 110 with events := [{fact with what := (10,88)}]} = none ∧
    run {offer 110 with events := [{fact with deal := 8}]} = none ∧
    run {offer 110 with events := [{fact with uid := 9}]} = none := by
  repeat' first | apply And.intro | rfl

def absolute : Document :=
  ⟨{terms with limits := ⟨band,[],false⟩},.change band .duration,.express⟩
def length (n : Nat) := submit absolute (.revise (.term n))

theorem sameClause :
    exerciseAt strict (submit absolute (.price 110)) = true ∧
    exerciseAt strict (length 110) = true ∧ run (length 111) = none ∧
    run (eventAt (length 110) ⟨5,2⟩) = none ∧
    run (eventAt (submit absolute (.price 110)) ⟨5,2⟩) = none ∧
    run (submit absolute .withdraw) = none ∧
    run (submit absolute (.warning false 0)) = none := by
  repeat' first | apply And.intro | rfl

def replaceMail (x : Case) (m : Item Message) := {x with selected := m, mailbox := [m]}
def reroute (x : Case) (w : Notice) :=
  replaceMail x {x.selected with what := {x.selected.what with routing := w}}
def immediate (b : Bool) :=
  atTime (submit {both with pact := {terms with lag := 0,prior := b}} (.price 110)) ⟨5,1⟩

theorem notification :
    evaluate strict (atTime (offer 110) ⟨6,9⟩) = {success with notice := false,effect := none} ∧
    evaluate strict (atTime (offer 110) ⟨7,0⟩) = success ∧
    run {offer 110 with mailbox := []} = none ∧ run {offer 110 with reasonable := false} = none ∧
    run (reroute (offer 110) ⟨10,20,.leave⟩) = none ∧
    run (reroute (offer 110) ⟨10,99,.alter⟩) = none ∧
    run (reroute (offer 110) ⟨20,10,.alter⟩) = none ∧
    exerciseAt strict (immediate false) = true ∧ run (immediate true) = none ∧
    exerciseAt strict (atTime (immediate true) ⟨5,2⟩) = true := by
  repeat' first | apply And.intro | rfl

def warning := {both with provision := .warning (.band 0 3) true}
def shorten := submit warning (.warning false 0)

theorem oldNoticeStillRequired :
    run (submit both (.warning false 0)) = none ∧
    run (atTime shorten ⟨5,1⟩) = none ∧ run (atTime shorten ⟨6,9⟩) = none ∧
    run shorten = some (.revised ⟨7,9,{warning with pact := {terms with lag := 0,prior := false}}⟩) ∧
    run (submit warning (.warning true 4)) = none ∧
    run (submit warning (.price 110)) = none := by
  repeat' first | apply And.intro | rfl

theorem edition :
    confirms strict (offer 110) (newRent 110) = true ∧
    confirms strict (offer 110) (newRent 111) = false ∧
    confirms strict (offer 110) {newRent 110 with notice := 8} = false ∧
    confirms strict (offer 110) {newRent 110 with previous := 8} = false ∧
    confirms strict (offer 110) (newTerm 12) = false ∧
    confirms strict (eventAt (offer 110) ⟨5,2⟩) (newRent 110) = false ∧
    confirms strict (period 12) (newTerm 12) = true ∧
    confirms strict (period 12) ⟨7,9,{both with pact := {terms with current := ⟨12,none⟩}}⟩ = false := by
  repeat' first | apply And.intro | rfl

theorem extension :
    (TermRevision.evaluate .shift .quotation (period 8).file).revised = some ⟨8,some 77⟩ ∧
    run (period 8) = none ∧ run (period 10) = none ∧
    run (period 11) = some (.revised (newTerm 11)) ∧
    run (period 12) = some (.revised (newTerm 12)) ∧ run (period 13) = none ∧
    run (submit {both with provision := .change band .extension} (.revise (.condition none))) =
      none := by
  repeat' first | apply And.intro | rfl

def quit := submit {both with provision := .withdrawal} .withdraw

theorem refusal :
    Authorized strict (atTime quit ⟨6,9⟩) ∧
    exit (atTime quit ⟨6,9⟩) = false ∧ run (atTime quit ⟨6,9⟩) = none ∧
    exit quit = true ∧ run quit = some (.refused 7 9) ∧
    run (atTime quit ⟨7,1⟩) = some (.refused 7 9) ∧
    run (eventAt quit ⟨5,2⟩) = none ∧
    run (reroute quit ⟨10,20,.alter⟩) = none ∧ confirms strict quit (newRent 110) = false := by
  refine ⟨(authorized_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl

def rules (x : Case) (rs : List Rule) :=
  {x with q := {x.q with lawsAndTerms := rs}}
def fromLaw : Rule := ⟨7,10,.alter,.statute⟩
def byLaw := rules (submit {both with pact := {terms with source := .statute}} (.price 110))
  [fromLaw]
def weaker := submit {both with pact := {terms with sides := ordinary true false}} (.price 110)
def exception := {weaker with q := {weaker.q with special := [fromLaw]}}
def laterSign :=
  {offer 110 with signed := {(offer 110).signed with time := ⟨8,0⟩}}

theorem source :
    (evaluate strict byLaw).source = some .statute ∧ exerciseAt strict byLaw = true ∧
    power strict (rules (offer 110) [fromLaw]) = false ∧
    power strict (rules (offer 110) []) = false ∧
    power strict (rules byLaw [{fromLaw with side := 20}]) = false ∧
    power strict (rules byLaw [{fromLaw with kind := .leave}]) = false ∧
    power strict (rules byLaw [{fromLaw with deal := 8}]) = false ∧
    power strict weaker = false ∧ exerciseAt strict exception = true ∧
    power strict laterSign = false ∧ run laterSign = none := by
  repeat' first | apply And.intro | rfl

def differentCopy := {offer 110 with
  signed := copies both {both with provision := .change (.band 90 105) .extension}}
def oldDebt (b : Bond) :=
  let x := offer 110
  replaceMail x {x.selected with what := {x.selected.what with
    previous := {both with pact := {terms with debt := b}}}}

theorem substitution :
    TermRevision.endorsed differentCopy.file = true ∧ signed differentCopy = false ∧
    run differentCopy = none ∧
    run (oldDebt {rentDebt with key := 5}) = none ∧
    run (oldDebt {rentDebt with object := .money 2}) = none ∧
    run (oldDebt {rentDebt with units := 101}) = none ∧
    run (submit {both with pact := {terms with debt := {rentDebt with object := .work 1}}}
      (.price 110)) = none ∧
    run (replaceMail (offer 110) {(offer 110).selected with
      what := {(offer 110).selected.what with edition := 8}}) = none := by
  repeat' first | apply And.intro | rfl

def implied := submit {both with form := .implicitGrant} (.price 110)
def unclear (lim : Faith.Authority) :=
  submit ⟨{terms with limits := ⟨lim,[],false⟩},.change band .unspecified,.express⟩
    (.revise (.term 12))
def relative := {strict with unspecified := .shift}

theorem alternatives :
    (evaluate strict implied).source = none ∧ run implied = none ∧
    (evaluate broad implied).source = some .agreement ∧
    execute broad implied = some (.revised
      ⟨7,9,{(newRent 110).text with form := .implicitGrant}⟩) ∧
    exerciseAt strict (unclear (.band 1 2)) = false ∧
    exerciseAt relative (unclear (.band 1 2)) = true ∧
    exerciseAt strict (unclear (.band 11 13)) = true ∧
    exerciseAt relative (unclear (.band 11 13)) = false ∧
    exerciseAt relative (period 8) = false := by
  repeat' first | apply And.intro | rfl

theorem noSplicing :
    (strict, evaluate broad implied) ∉ readings strict broad implied ∧
    (broad, evaluate strict implied) ∉ readings strict broad implied := by
  constructor
  · rw [readings_iff]
    exact fun h => Bool.false_ne_true (congrArg Answer.mandate ((result_iff ..).mpr h.2))
  · rw [readings_iff]
    exact fun h => Bool.false_ne_true (congrArg Answer.mandate ((result_iff ..).mpr h.2).symm)

def second : Item Message := {(offer 110).selected with uid := 91, time := ⟨5,3⟩}
def two := {eventAt (offer 110) ⟨5,2⟩ with mailbox := [(offer 110).selected,second]}

theorem competing :
    run two = none ∧ run {two with selected := second} =
      some (.revised {newRent 110 with notice := 91}) ∧
    run {two with mailbox := [second,(offer 110).selected]} = none ∧
    run {offer 110 with mailbox := [(offer 110).selected,(offer 111).selected]} = none := by
  repeat' first | apply And.intro | rfl

def advance := {amend with id := 6, when := Timing.advance}
def feeCase (x : Document) (n : Nat) :=
  let d := {x with pact := {x.pact with charge := .due advance}}
  let payment := {item n with what := {(item n).what with forKey := 6}}
  {submit d (.price 110) with paid := [payment]}

theorem charges :
    (evaluate strict (feeCase both 10)).mandate = true ∧
    (evaluate strict (feeCase both 10)).payment = false ∧ run (feeCase both 10) = none ∧
    exerciseAt strict (feeCase both 30) = true ∧
    run {feeCase both 30 with prohibitions := [fromLaw]} = none ∧
    run (eventAt (feeCase both 30) ⟨5,2⟩) = none := by
  repeat' first | apply And.intro | rfl

def oldPrice (x : Case) := propose .notAll x.q x.doc.pact.debt (rent x band) 110 .unknown
def oldNotice (x : Case) := exercise .notAll x.q x.file.log.notice x.doc.pact.lag
  x.reasonable x.cut
def late := eventAt (offer 110) ⟨5,2⟩
def anotherText := {offer 110 with mailbox := (offer 111).mailbox}
def anotherKind := {period 12 with mailbox := (offer 110).mailbox}




theorem contrast :
    oldPrice (offer 110) = some ({rentDebt with units := 110},.unknown) ∧
    oldPrice late = oldPrice (offer 110) ∧ oldNotice (offer 110) = true ∧
    oldNotice late = true ∧ run late = none ∧
    oldPrice anotherText = oldPrice (offer 110) ∧ oldNotice anotherText = true ∧
    anotherText.file = (offer 110).file ∧ run anotherText = none ∧
    anotherKind.file = (period 12).file ∧
    (TermRevision.evaluate .shift .quotation anotherKind.file).revised = some ⟨12,some 77⟩ ∧
    run anotherKind = none ∧ run (period 12) = some (.revised (newTerm 12)) := by
  repeat' first | apply And.intro | rfl



theorem notRecoverable :
    ¬ ∃ f : TermRevision.File → Document → Item Message → Bool,
      ∀ x : Case, f x.file x.doc x.selected = exerciseAt strict x := by
  rintro ⟨f,h⟩
  have a := h anotherText
  have b := h (offer 110)
  exact Bool.false_ne_true (a.symm.trans b)

open Origin.Specific in
theorem legacy :
    single strict late permissions ⟨10,none,.create otherBond⟩ none false =
      some (.established otherBond) ∧
    single strict late permissions ⟨10,some Origin.b,.release⟩ none false = some .ended ∧
    single strict late [] ⟨10,some Origin.b,.release⟩ none false = none ∧
    single strict late [⟨.contract,⟨10,some Origin.b,.offset 2⟩⟩]
      ⟨10,some Origin.b,.offset 2⟩ (some {rentDebt with key := 5}) true =
        some (.altered {Origin.b with units := 2}) ∧
    single strict late (permits .notAll late.q (rent late band) 110)
      (target late.q rentDebt 110) none false = none ∧
    single strict (offer 110) [] (target variation rentDebt 110) none false =
      some (.altered {rentDebt with units := 110}) := by
  repeat' first | apply And.intro | rfl

def confirmation : Receipt := ⟨95,7,⟨7,0⟩,20,newRent 110⟩

theorem attestation :
    acknowledges strict (offer 110) confirmation (newRent 110) = true ∧
    acknowledges strict late confirmation (newRent 110) = false ∧
    acknowledges strict (offer 110) {confirmation with time := ⟨6,9⟩} (newRent 110) = false ∧
    acknowledges strict (offer 110) {confirmation with time := ⟨7,1⟩} (newRent 110) = false ∧
    acknowledges strict (offer 110) {confirmation with uid := 12} (newRent 110) = false ∧
    acknowledges strict (offer 110) {confirmation with what := (10,newRent 110)} (newRent 110) =
      false ∧
    acknowledges strict (offer 110) {confirmation with what := (20,newRent 111)} (newRent 110) =
      false ∧
    acknowledges strict (offer 110) {confirmation with what := (20,newRent 111)} (newRent 111) =
      false := by
  repeat' first | apply And.intro | rfl

theorem stages :
    power strict (offer 111) = true ∧ authorized strict (offer 111) = false ∧
    authorized strict late = true ∧ inCase strict late = false ∧
    inCase strict (atTime (offer 110) ⟨6,9⟩) = true ∧ run (atTime (offer 110) ⟨6,9⟩) = none ∧
    inCase strict (offer 110) = true ∧ exerciseAt strict (offer 110) = true := by
  repeat' first | apply And.intro | rfl

def patch (together : Bool) (edit : TermRevision.Edit) :=
  submit {both with pact := {terms with limits := ⟨.band 1 2,[some 88],together⟩}} (.revise edit)
def swap := patch false (.condition (some 88))

theorem originalCondition :
    exerciseAt strict swap = true ∧ run {swap with events := [{fact with what := (10,88)}]} = none ∧
    run (patch false (.both 12 (some 88))) = none ∧
    exerciseAt strict (patch true (.both 12 (some 88))) = true ∧
    run (patch true (.both 8 (some 88))) = none ∧
    exerciseAt strict (submit {both with pact := {terms with charge := .silent}} (.price 110)) = true ∧
    exerciseAt strict {submit {both with pact := {terms with current := ⟨10,none⟩}} (.price 110)
      with events := []} = true := by
  repeat' first | apply And.intro | rfl

end Dogma.Unilateral.AmendmentKind.Tests
