import Dogma.IndemnityPassAmount

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
namespace Dogma.Indemnify.Title.Pass.Tests
open Indemnify.Trials (day)



def agreement : Agreement :=
  ⟨⟨⟨2,false,true,false⟩,⟨1,false,true,false⟩,.ordinary,.clause⟩,
   31,4,7,1,day 2,true,.damage 8,1,.own 10,.fixed 70⟩
def event : Incident := ⟨12,31,1,.damage 8,day 3,true,false,false⟩
def injury : Cession.Right :=
  ⟨⟨45,52,12,.injury,3,1,.doAct,.money 1,70⟩,.ordinary,⟨day 6,some 11,some 12⟩⟩
def loss : Loss := ⟨15,27,12,31,1,.damage 8,day 3,1,.own 10,1,day 3,day 3,day 4,
  true,true,70,0,link agreement⟩
def base : File := ⟨agreement,event,loss,injury,12,27,true,true,true,none⟩
def deed : Act := ⟨event,3,1,45,15,.yes⟩
def w : Window := ⟨day 5,day 5,.incurred,.direct⟩
def cash (n : Nat) : Item Delivery := ⟨51,31,day 5,⟨7,2,1,.money 1,n⟩⟩
def site : Site.Contract :=
  ⟨⟨20,30,9,.agreement,2,5,.doAct,.work 90,1⟩,⟨4,31,20,.agreement,1,2,.doAct,.work 90,1⟩,
   90,8,90,1,day 3,3,⟨3,1⟩,injury,deed⟩
def register : Site.Book.Record := ⟨site.main,site.sub,.yes⟩
def plus := rated base (.fixed 71)

def corporate (person : Bool) : File :=
  let g : Parties := ⟨⟨2,false,false,true⟩,⟨1,person,false,true⟩,.corporate,.clause⟩
  let i := {event with target := 3, risk := .vote 3 1}
  {base with
    terms := {agreement with group := g,target := 3,risk := i.risk},
    cause := i, damage := {loss with target := 3,risk := i.risk},
    ballot := some ⟨i,⟨3,2,0⟩,day 4⟩}
def record := {deed with cause := (corporate false).cause}
def reading (v : Indemnify.Syntax) (f : File) : Case := ⟨v,.included,f,w⟩
def voted (person : Bool) (es : Payments) (v : Indemnify.Syntax) :=
  Ballots.Vote.issue (dossier (reading v (corporate person)) es) v .included

def demand (s : Option Cession.Share) :=
  s.map fun z => (z.acquired.b.answer,z.prior.b.units,z.atDate,z.acquired.terms.due)
def granted := some (Demand.mk 2 3 .doAct (.money 1) 70,0,day 5,day 6)

theorem sameReading (p : Extent) :
    voted false [] .saleOnly = .owed 70 0 70 0 ∧
    voted false [cash 70] .saleOnly = .owed 70 70 0 0 ∧
    voted false [cash 70] .both = .outside ∧
    sameCase (corporate false) = true ∧ refers (corporate false) record = true ∧
    evidence (corporate false) w [cash 70] = true ∧ gross (corporate false) w = none ∧
    Title.transfer (corporate false) record p w [] (cash 70) = none ∧
    Partial.last (corporate false) record p w [] (cash 70) = none ∧
    voted true [cash 70] .saleOnly = .owed 70 70 0 0 ∧
    demand (Title.transfer (corporate true) record p w [] (cash 70)) = granted := by
  cases p <;> repeat' first | apply And.intro | rfl

theorem fullPlus (p : Extent) :
    gross plus w = some 71 ∧ sameCase plus = true ∧ refers plus deed = true ∧
    evidence plus w [cash 71] = true ∧ (obligation plus.terms 71).direct (cash 71) = true ∧
    volume (obligation plus.terms 71) w.cut [cash 71] = 71 ∧
    Site.valid plus site w [cash 71] = true ∧
    Title.transfer plus deed p w [] (cash 71) = none ∧
    Partial.run plus deed p w [cash 71] = none ∧
    Partial.last plus deed p w [] (cash 71) = none ∧
    Site.Book.transfer register plus site p w [] (cash 71) = none ∧
    demand (Title.transfer base deed p w [] (cash 71)) = granted := by
  cases p <;> repeat' first | apply And.intro | rfl

def corp (v : Indemnify.Syntax) (person := false) := reading v (corporate person)
def ballotDoc : Document := ⟨record,site.born⟩
def damageDoc : Document := ⟨deed,site.born⟩
def job := reading .both plus


def showRight (z : Cession.Share) :=
  (z.acquired.b.key,z.acquired.b.answer,z.prior.b.units,z.source,z.atDate,z.acquired.terms.due)

def right (units rest : Nat) :=
  (45,Demand.mk 2 3 .doAct (.money 1) units,rest,51,day 5,day 6)

def view (c d p es e) :=
  (run c d p es e).map fun r => (r.1,r.2.map showRight)

def paid70 : Books := ⟨70,70,⟨70,0,0⟩,⟨70,0,0⟩⟩
def paid45 : Books := ⟨70,45,⟨45,25,0⟩,⟨45,25,0⟩⟩

theorem sameCaseNow (p : Extent) :
    duty (corp .saleOnly) = some 70 ∧
    books (corp .saleOnly) [] = some ⟨70,0,⟨0,70,0⟩,⟨0,70,0⟩⟩ ∧
    view (corp .saleOnly) ballotDoc p [] (cash 70) = some (paid70,some (right 70 0)) ∧
    duty (corp .both) = none ∧ books (corp .both) [cash 70] = none ∧
    view (corp .both) ballotDoc p [] (cash 70) = none ∧
    view (corp .both true) ballotDoc p [] (cash 70) = some (paid70,some (right 70 0)) ∧
    view (corp .saleOnly true) ballotDoc p [] (cash 70) = some (paid70,some (right 70 0)) := by
  cases p <;> repeat' first | apply And.intro | rfl



def foreignDoc := {ballotDoc with act := {record with claim := 46}}
theorem wrongClaim (p : Extent) :
    view (corp .saleOnly) foreignDoc p [] (cash 70) = some (paid70,none) ∧
    view (corp .both) foreignDoc p [] (cash 70) = none ∧
    view (corp .both true) foreignDoc p [] (cash 70) = some (paid70,none) ∧
    view (corp .saleOnly true) foreignDoc p [] (cash 70) = some (paid70,none) := by
  cases p <;> repeat' first | apply And.intro | rfl

def nominal (f : File) (u : Nat) :=
  {f with original := {f.original with b := {f.original.b with units := u}}}

theorem fortyFive (v : Indemnify.Syntax) :
    view (corp v true) ballotDoc .proportional [] (cash 45) = some (paid45,some (right 45 25)) ∧
    view (corp v true) ballotDoc .afterFull [] (cash 45) = some (paid45,none) ∧
    view (corp v true) ballotDoc .whole [] (cash 45) = some (paid45,some (right 70 0)) ∧
    view (reading v (nominal (corporate true) 45)) ballotDoc .proportional [] (cash 70) =
      some (paid70,some (right 45 0)) ∧
    view (reading v (nominal (corporate true) 45)) foreignDoc .proportional [] (cash 70) =
      some (paid70,none) := by
  cases v <;> repeat' first | apply And.intro | rfl

def agreed71 (k : Nat) := view job damageDoc .proportional [] (cash k)
def ledger69 : Books := ⟨71,69,⟨69,2,0⟩,⟨69,1,0⟩⟩
def ledger70 : Books := ⟨71,70,⟨70,1,0⟩,⟨70,0,0⟩⟩
def ledger71 : Books := ⟨71,71,⟨71,0,0⟩,⟨70,0,1⟩⟩



theorem boundaries :
    duty job = some 71 ∧
    agreed71 69 = some (ledger69,some (right 69 1)) ∧
    agreed71 70 = some (ledger70,some (right 70 0)) ∧
    agreed71 71 = some (ledger71,some (right 70 0)) ∧
    agreed71 72 = some (⟨71,72,⟨71,0,1⟩,⟨70,0,2⟩⟩,some (right 70 0)) ∧
    view (reading .both base) damageDoc .proportional [] (cash 71) =
      some (⟨70,71,⟨70,0,1⟩,⟨70,0,1⟩⟩,some (right 70 0)) ∧
    view (reading .both (nominal plus 90)) damageDoc .proportional [] (cash 71) =
      some (ledger71,some (right 70 20)) ∧
    view (reading .both (nominal plus 45)) damageDoc .proportional [] (cash 71) =
      some (ledger71,some (right 45 0)) := by
  repeat' first | apply And.intro | rfl

theorem methods :
    view job damageDoc .afterFull [] (cash 69) = some (ledger69,none) ∧
    view job damageDoc .lastProvider [] (cash 69) = some (ledger69,none) ∧
    view job damageDoc .whole [] (cash 69) = some (ledger69,some (right 70 0)) ∧
    view job damageDoc .afterFull [] (cash 70) = some (ledger70,some (right 70 0)) ∧
    view job damageDoc .afterFull [] (cash 71) = some (ledger71,some (right 70 0)) ∧
    Partial.last plus deed .proportional w [] (cash 69) = none ∧
    Partial.last plus deed .proportional w [] (cash 70) = none ∧
    (Partial.last base deed .proportional w [] (cash 69)).map showRight =
      some (right 69 1) ∧
    Partial.last base deed .afterFull w [] (cash 69) = none := by
  repeat' first | apply And.intro | rfl

def earlier (k : Nat) := {cash k with uid := 50,time := ⟨4,1⟩}
def fromActor : Item Delivery := ⟨50,52,day 4,⟨45,3,1,.money 1,60⟩⟩
def capped := reading .both (rated base (.fraction 10000 (some 45)))



theorem instalments :
    view job damageDoc .proportional [earlier 69] (cash 2) =
      some (ledger71,some (right 1 0)) ∧
    view job damageDoc .afterFull [earlier 69] (cash 2) =
      some (ledger71,some (right 70 0)) ∧
    view job damageDoc .proportional [earlier 70] (cash 1) = some (ledger71,none) ∧
    view job damageDoc .proportional [fromActor] (cash 71) =
      some (ledger71,some (right 10 0)) ∧
    view capped damageDoc .proportional [earlier 40] (cash 10) =
      some (⟨45,50,⟨45,0,5⟩,⟨45,0,5⟩⟩,some (right 5 25)) ∧
    (Partial.last capped.file deed .proportional w [earlier 40] (cash 10)).map showRight =
      some (right 5 25) ∧
    view capped damageDoc .afterFull [earlier 40] (cash 10) =
      some (⟨45,50,⟨45,0,5⟩,⟨45,0,5⟩⟩,some (right 70 0)) := by
  repeat' first | apply And.intro | rfl

def wrongSlip : Ballots.Record := ⟨event,⟨3,2,0⟩,day 4⟩
def swapSlip (f : File) := {f with ballot := some wrongSlip}

theorem documents (v : Indemnify.Syntax) :
    view (reading v (swapSlip plus)) damageDoc .proportional [] (cash 71) =
      some (ledger71,some (right 70 0)) ∧
    view (reading v (swapSlip (corporate true))) ballotDoc .proportional [] (cash 70) = none ∧
    view (reading v {corporate true with ballot := none}) ballotDoc .proportional [] (cash 70) = none ∧
    view (reading v {corporate true with
        ballot := some ⟨record.cause,⟨3,2,1⟩,day 4⟩}) ballotDoc .proportional [] (cash 70) = none ∧
    view (corp v true) {ballotDoc with act := {record with unlawful := .unknown}}
      .proportional [] (cash 70) = some (paid70,none) ∧
    view (reading v {corporate true with existsClaim := false}) ballotDoc
      .proportional [] (cash 70) = some (paid70,none) := by
  cases v <;> repeat' first | apply And.intro | rfl

theorem siteCheck (p : Extent) :
    demand (onSite job register site p [] (cash 71)) = granted ∧
    onSite job {register with verified := .unknown} site p [] (cash 71) = none ∧
    onSite job register {site with areaAtLoss := 91} p [] (cash 71) = none ∧
    onSite job register site p [] {cash 71 with time := day 3} = none ∧
    (onSite job register site p [] {cash 71 with time := ⟨3,1⟩}).map (·.atDate) = some ⟨3,1⟩ := by
  cases p <;> repeat' first | apply And.intro | rfl



theorem attack :
    view job damageDoc .proportional [] (cash 0) = some (post 70 71 0,none) ∧
    view job damageDoc .proportional [] {cash 71 with what := {(cash 71).what with giver := 4}} =
      some (post 70 71 0,none) ∧
    view job damageDoc .proportional [] {cash 71 with what := {(cash 71).what with recipient := 4}} =
      some (post 70 71 0,none) ∧
    view job damageDoc .proportional [] {cash 71 with what := {(cash 71).what with object := .money 2}} =
      some (post 70 71 0,none) ∧
    view job damageDoc .proportional [] {cash 71 with time := day 6} = some (post 70 71 0,none) ∧
    view job damageDoc .proportional [] {cash 71 with time := day 2} = none ∧
    view job damageDoc .proportional [cash 71] (cash 71) = none ∧
    view job damageDoc .proportional [earlier 69] {cash 2 with uid := 50} = none ∧
    view job {damageDoc with born := day 6} .proportional [] (cash 71) = some (ledger71,none) ∧
    view {job with file := {plus with wrongful := false}} damageDoc .proportional [] (cash 71) =
      some (ledger71,none) ∧
    view {job with file := {plus with sameLoss := false}} damageDoc .proportional [] (cash 71) =
      some (ledger71,none) := by
  repeat' first | apply And.intro | rfl



theorem combined :
    view (reading .saleOnly (rated (corporate false) (.fixed 71))) ballotDoc
      .proportional [] (cash 71) = some (ledger71,some (right 70 0)) ∧
    view (reading .both (rated (corporate false) (.fixed 71))) ballotDoc
      .proportional [] (cash 71) = none ∧
    view (reading .saleOnly (nominal (corporate false) 45)) ballotDoc
      .proportional [] (cash 70) = some (paid70,some (right 45 0)) ∧
    view (reading .both (nominal (corporate false) 45)) ballotDoc
      .proportional [] (cash 70) = none ∧
    view (corp .saleOnly) ballotDoc .proportional [] (cash 45) =
      some (paid45,some (right 45 25)) ∧
    view (corp .both) ballotDoc .proportional [] (cash 45) = none := by
  repeat' first | apply And.intro | rfl



theorem wrongVoter :
    let f := {corporate false with original := {injury with b := {injury.b with debtor := 4}}}
    let a := {record with actor := 4}
    sameCase f = true ∧ refers f a = true ∧
    view (reading .saleOnly f) ⟨a,site.born⟩ .proportional [] (cash 70) = some (paid70,none) := by
  dsimp only
  repeat' first | apply And.intro | rfl

end Dogma.Indemnify.Title.Pass.Tests
