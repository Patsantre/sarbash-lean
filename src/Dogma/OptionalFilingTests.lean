import Dogma.OptionalFilingResult
import Dogma.OptionalDemandTests
import Dogma.ReplacementCopy

set_option autoImplicit false
namespace Dogma.Optional.Filing.Tests
open Alternative Time



def portions : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,17,some 8,some 20⟩],.paragraph,.ordinary⟩
def file (h : History) (t : Moment := ⟨8,3⟩) : File :=
  ⟨⟨Demand.Tests.x,Demand.Tests.z,t,h⟩,portions,none⟩
def main := {start 6 1 work with uid := 7}
def pick (p : Person) : Step := {start 8 3 Demand.Tests.fee with what :=
  ⟨17,p,20,Demand.Tests.fee,none⟩}
def left := file {blank with primary := some main}
def other := swap left
def plus := file {blank with reserve := some main, primary := some (pick 10)}
def stated := {other with statement := some {start 7 2 Demand.Tests.fee with uid := 19}}
def third := {pick 10 with uid := 11}
def duplicate := file {blank with primary := some main,reserve := some main}

theorem both_slots (r : Rule) :
    Valid left ∧ Valid other ∧ Valid plus ∧
    Demand.mayPropose r left.i (pick 10) = some .yes ∧
    Demand.mayPropose r other.i (pick 10) = none ∧
    mayPropose r left (pick 10) = some .yes ∧
    mayPropose r other (pick 10) = some .yes ∧
    examine r left (pick 10) = examine r other (pick 10) ∧
    mayPropose r plus (pick 10) = some .yes ∧
    (evaluate r plus).map (·.whole.canOffer) = some .yes := by
  refine ⟨(status_iff ..).mp rfl,(status_iff ..).mp rfl,(status_iff ..).mp rfl,
    ?_,?_,?_,?_,(swap_result r left _ rfl).symm,?_,?_⟩ <;> cases r <;> rfl

theorem only_debtor (r : Rule) (p : Person) :
    mayPropose r other (pick p) = some .yes ↔ p = 10 := by
  constructor
  · intro h
    exact ((mayPropose_iff ..).mp h).2.2.1.2.2.1
  · rintro rfl
    cases r <;> rfl

theorem separate_events (r : Rule) :
    holder other 10 = some true ∧ holder other 20 = some false ∧
    voice other = .absent ∧ voice stated = .backup ∧
    voice {stated with statement := some {main with uid := 19}} = .main ∧
    voice {stated with statement := some {third with deal := 18}} = .unrelated ∧
    voice {stated with statement := some (pick 20)} = .wrongSide ∧
    status {stated with statement := some main} = .conflict ∧
    (examine r stated (pick 10)).permission = some .yes ∧
    (examine r stated (pick 10)).facts.map (fun y =>
      (y.expression,y.whole.canOffer,y.mustAccept,y.linked,y.received,y.replaced)) =
      some (.backup,.no,.no,false,false,.no) ∧
    (evaluate r plus).map (fun y => (y.expression,y.whole.canOffer,y.mustAccept)) =
      some (.absent,.yes,.no) := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem capacity (r : Rule) :
    slot other (pick 10) = .vacant ∧ slot plus (pick 10) = .recorded ∧
    slot plus third = .full ∧ status plus = .ready ∧ mayPropose r plus third = none ∧
    holder plus 10 = some true ∧
    slot other {pick 10 with uid := 7} = .collision ∧
    slot stated {pick 10 with uid := 19} = .collision ∧
    status duplicate = .conflict ∧ evaluate r duplicate = none ∧
    (examine r other (pick 20)).parties = false ∧
    mayPropose r other (pick 20) = some .no ∧ mayPropose r other (pick 30) = some .no ∧
    mayPropose r other {pick 10 with what := {(pick 10).what with to := 30}} = some .no ∧
    mayPropose r other {pick 10 with deal := 18} = some .no ∧
    mayPropose r other {pick 10 with time := ⟨8,4⟩} = some .no := by
  cases r <;> repeat' first | apply And.intro | rfl

def replyTo (u : Key) : Step := {Demand.Tests.replyStep with
  time := ⟨8,3⟩,
  what := {Demand.Tests.replyStep.what with responseTo := some u}}
def give (n : Nat) : Tender :=
  let b := Demand.units Demand.Tests.base n
  {b with
    start := start 8 1 Demand.Tests.fee,
    offer := {b.offer with time := ⟨8,2⟩}, acceptance := some (replyTo 3)}
def pending (n : Nat) := {give n with acceptance := none}
def offered (b : Tender) (t : Moment := ⟨8,3⟩) := file {blank with tender := some b} t
def half := offered (pending 20)
def chosen := {pending 20 with start := pick 10, offer := {(pending 20).offer with time := ⟨8,3⟩}}
def joint := file {blank with primary := some main, tender := some chosen}

theorem connected (r : Rule) :
    attach left chosen = some joint ∧ attach other chosen = some joint ∧
    attach plus chosen = some joint ∧ attach (swap plus) chosen = some joint ∧
    attach plus {chosen with start := third} = none ∧ attach joint chosen = none ∧
    slot joint third = .fixed ∧ mayPropose r joint third = none ∧
    (evaluate r joint).map (fun y => (y.mustAccept,y.whole.mustAccept,y.received)) =
      some (.yes,.no,false) ∧
    (attach other {chosen with offer := {chosen.offer with uid := 7}}).map status =
      some .conflict := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem loss (r : Rule) :
    Valid half ∧ Instalments.Due portions (debt half) (pending 20).offer ∧
    Demand.evaluate r half.i = some (Demand.report r half.i) ∧
    (Demand.evaluate r half.i).map Demand.Report.mustAccept = some .no ∧
    (evaluate r half).map (·.mustAccept) = some .yes ∧
    (evaluate r half).map (·.portion) = some (some .mustAccept) ∧
    (evaluate r (offered (pending 40))).map (·.mustAccept) = some .yes := by
  refine ⟨(status_iff ..).mp rfl,(Instalments.must_iff ..).mp rfl,?_⟩
  cases r <;> repeat' first | apply And.intro | rfl

theorem only_twenty_or_forty (r : Rule) (n : Nat) :
    (∃ y, evaluate r (offered (pending n)) = some y ∧ y.mustAccept = .yes) ↔
      n = 20 ∨ n = 40 := by
  constructor
  · intro h
    obtain ⟨b,k,_,_,m⟩ := (public_duty ..).mp h
    change some (pending n) = some b at k
    cases Option.some.inj k
    rcases m with ⟨_,e⟩ | ⟨_,⟨p,a,_,w⟩|s⟩
    · exact .inr e
    · simp [offered,file,portions] at a
      subst p
      rcases w.2.2 with e | e
      · cases e
      · exact .inl (Option.some.inj e).symm
    · cases s.1
  · rintro (rfl|rfl) <;> refine ⟨report r _,rfl,?_⟩ <;> cases r <;> rfl


def take := offered (give 20)
def noTerm := {take with parts := {portions with provisions := []}}
def foreign := {give 20 with acceptance := some (replyTo 99)}
def showAt (r : Rule) (f : File) :=
  (evaluate r f).map fun y =>
    (y.mustAccept,y.linked,y.received,y.applied,y.replaced,y.balance.openAmount,y.principal)

theorem stages (r : Rule) :
    showAt r (offered (give 20) ⟨8,1⟩) = some (.no,false,false,.no,.no,40,some .noTitleHere) ∧
    showAt r (offered (give 20) ⟨8,2⟩) = some (.yes,false,false,.no,.no,40,some .noTitleHere) ∧
    showAt r half = some (.yes,false,false,.no,.no,40,some .noTitleHere) ∧
    showAt r (offered foreign) = some (.yes,false,false,.no,.no,40,some .noTitleHere) ∧
    showAt r take = some (.yes,true,true,.yes,.no,20,none) ∧
    showAt r noTerm = some (.no,true,true,.yes,.no,20,none) ∧
    showAt r (offered (give 40)) = some (.yes,true,true,.yes,.yes,0,some .replacementDone) ∧
    showAt r (offered {give 20 with sound := false}) =
      some (.no,true,false,.no,.no,40,some .noTitleHere) := by
  cases r <;> repeat' first | apply And.intro | rfl

def reason (p : Instalments.Policy) :=
  (evaluate .deadline {half with parts := p}).map fun y => (y.portion,y.mustAccept)
def one (base : Instalments.Basis) (key day amount : Nat) :=
  {portions with provisions := [⟨base,key,some day,some amount⟩]}

theorem conditions :
    reason portions = some (some .mustAccept,.yes) ∧
    reason (one .terms 18 8 20) = some (some .mayRefuse,.no) ∧
    reason (one .terms 17 9 20) = some (some .mayRefuse,.no) ∧
    reason (one .terms 17 8 21) = some (some .mayRefuse,.no) ∧
    reason (one .act 17 8 20) = some (some .mayRefuse,.no) ∧
    reason {one .act 17 8 20 with sources := .citation} = some (some .mustAccept,.yes) ∧
    reason {portions with separable := false} = some (some .losesFunction,.no) ∧
    reason {portions with together := true} = some (some .clash,.no) ∧
    reason {noTerm.parts with together := true} = some (some .mustBeWhole,.no) ∧
    reason noTerm.parts = some (some .mayRefuse,.no) ∧
    reason {noTerm.parts with threshold := .strengthen} = some (some .mustAccept,.yes) ∧
    reason {noTerm.parts with threshold := .strengthen,inconvenience := true} =
      some (some .mayRefuse,.no) := by
  repeat' first | apply And.intro | rfl

def changed (x : Delivery) :=
  {give 20 with offer := {(give 20).offer with what := x}}
def data := (give 20).offer.what
def verdict (b : Tender) :=
  (evaluate .deadline (offered b)).map fun y => (y.whole.canOffer,y.mustAccept,y.linked,y.received)

theorem bad_data :
    verdict (give 0) = some (.yes,.no,true,false) ∧
    verdict (give 41) = some (.yes,.no,true,false) ∧
    verdict (give 39) = some (.yes,.no,true,true) ∧
    verdict (changed {data with giver := 20}) = some (.yes,.no,true,false) ∧
    verdict (changed {data with recipient := 10}) = some (.yes,.no,true,false) ∧
    verdict (changed {data with forKey := 18}) = some (.yes,.no,true,false) ∧
    verdict (changed {data with object := .money 2}) = some (.yes,.no,true,false) ∧
    verdict {give 20 with offer := {(give 20).offer with deal := 99}} =
      some (.yes,.no,true,false) ∧
    verdict {give 20 with offer := {(give 20).offer with time := ⟨8,0⟩}} =
      some (.yes,.no,true,false) ∧
    verdict {give 20 with start := {pick 20 with time := ⟨8,1⟩}} = some (.no,.no,true,false) ∧
    verdict {give 20 with acceptance := some {replyTo 3 with time := ⟨8,1⟩}} =
      some (.yes,.yes,false,false) ∧
    verdict {give 20 with acceptance := some {replyTo 3 with uid := 1}} = none ∧
    verdict {give 20 with acceptance := some {replyTo 3 with what :=
      {(replyTo 3).what with actor := 30}}} = some (.yes,.yes,false,false) := by
  repeat' first | apply And.intro | rfl

def suspended (d l : Option Step) : File :=
  let i := Demand.Tests.events d l
  ⟨{i with h := {i.h with tender := some (Demand.units (Demand.Tests.beginAt 5) 20)}},
    one .terms 17 12 20,none⟩
def question (p : Nat) := some (Demand.Tests.notice p)
def suitAt (p : Nat) := some (Demand.Tests.lawsuit p)
def chooseAt (r : Rule) (f : File) :=
  (evaluate r f).map fun y => (y.whole.canOffer,y.mustAccept,y.received,y.applied,y.replaced)

theorem delay :
    chooseAt .deadline (suspended none none) = some (.no,.no,true,.no,.no) ∧
    chooseAt .firstDemand (suspended none none) = some (.yes,.yes,true,.yes,.no) ∧
    chooseAt .firstDemand (suspended (question 4) none) = some (.no,.no,true,.no,.no) ∧
    chooseAt .firstDemand (suspended (question 5) none) =
      some (.priority,.priority,true,.priority,.no) ∧
    chooseAt .firstDemand (suspended (question 6) none) = some (.yes,.yes,true,.yes,.no) ∧
    chooseAt .litigation (suspended (question 4) none) = some (.yes,.yes,true,.yes,.no) ∧
    chooseAt .litigation (suspended none (suitAt 5)) =
      some (.priority,.priority,true,.priority,.no) ∧
    chooseAt .firstDemand (suspended (question 5) (suitAt 4)) = some (.no,.no,true,.no,.no) ∧
    chooseAt .litigation (suspended none (suitAt 4)) = some (.no,.no,true,.no,.no) := by
  repeat' first | apply And.intro | rfl

def earlyOther := {start 8 1 Demand.Tests.fee with uid := 61}
def mixed : File :=
  let f := suspended none none
  {f with i := {f.i with h := {f.i.h with primary := some earlyOther}}}
def invalidCopy := {mixed with i := {mixed.i with h := {mixed.i.h with reserve := some earlyOther}}}
def original (t : Moment) : File := ⟨Demand.Tests.job t,portions,none⟩

theorem regression :
    chooseAt .firstDemand (original ⟨12,2⟩) = some (.yes,.yes,false,.no,.no) ∧
    chooseAt .firstDemand (original ⟨12,3⟩) = some (.yes,.yes,true,.yes,.yes) ∧
    chooseAt .deadline (original ⟨12,2⟩) = some (.no,.no,false,.no,.no) ∧
    chooseAt .deadline (original ⟨12,3⟩) = some (.no,.no,true,.no,.no) ∧
    status invalidCopy = .conflict ∧ slot mixed earlyOther = .fixed ∧
    mayPropose .deadline mixed earlyOther = none ∧
    chooseAt .deadline mixed = some (.no,.no,true,.no,.no) ∧
    status {half with i := {half.i with t := ⟨0,1⟩}} = .before ∧
    status {half with i := {half.i with z := asMain half.i.z}} = .outside .otherClause ∧
    status {half with i := {half.i with x := Examples.silence,z := Examples.negative}} =
      .outside .abstention := by
  repeat' first | apply And.intro | rfl

def copyAt (p q : Option Step) :=
  file {blank with primary := p, reserve := q, tender := some (give 20)}



theorem forms (r : Rule) :
    let b := give 20
    let once := copyAt none (some b.start)
    status (copyAt (some b.start) none) = .conflict ∧
    status (copyAt none (some {b.start with deal := 18})) = .conflict ∧
    status once = .ready ∧ evaluate r once = evaluate r take ∧
    (evaluate r once).map (·.whole.principal) =
      Copy.check r once.i.x once.i.z once.i.t b none none (.confirmation b.start) ∧
    (evaluate r once).map (·.mustAccept) = some .yes ∧
    (evaluate r once).map (·.replaced) = some .no := by
  intro b once
  cases r <;> repeat' first | apply And.intro | rfl




theorem same_object :
    let i := Demand.Tests.Money.transaction Demand.Tests.fee 3
    let f := fun b => File.mk {i with h := {blank with tender := some b}} portions none
    (evaluate .deadline (f (pending 20))).map (·.mustAccept) = some .yes ∧
    status (f (give 20)) = .conflict ∧
    status (f (give 40)) = .ready ∧
    (evaluate .deadline (f (give 40))).map (·.replaced) = some .yes := by
  intro i f
  repeat' first | apply And.intro | rfl


theorem refute :
    (¬ ∀ f y, evaluate .deadline f = some y → y.expression = .backup → y.mustAccept = .yes) ∧
    (¬ ∀ f y, evaluate .deadline f = some y → y.linked = true → y.received = true) ∧
    (¬ ∀ f y, evaluate .deadline f = some y → y.received = true → y.mustAccept = .yes) ∧
    (¬ ∀ f y, evaluate .deadline f = some y → y.mustAccept = .yes → y.received = true) ∧
    (¬ ∀ f y, evaluate .deadline f = some y → y.applied = .yes → y.replaced = .yes) ∧
    (¬ ∀ f y, evaluate .deadline f = some y →
      commenced .deadline f.i.a f.i.z f.i.t f.i.h = true →
      y.portion = some .mustAccept → y.mustAccept = .yes) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · cases h stated (report _ _) rfl rfl
  · cases h (offered (give 41)) (report _ _) rfl rfl
  · cases h noTerm (report _ _) rfl rfl
  · cases h half (report _ _) rfl rfl
  · cases h take (report _ _) rfl rfl
  · cases h mixed (report _ _) rfl rfl rfl

end Dogma.Optional.Filing.Tests
