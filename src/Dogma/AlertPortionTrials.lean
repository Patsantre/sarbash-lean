import Dogma.AlertPortionStability
import Dogma.NoticeSurplusTrials



set_option autoImplicit false
namespace Dogma.Personal.Alert.Portion.Trials
open Arrangement Arrangement.Source
open Surplus.Trials (history limited underLimit separate paid sameTime)
open Against (lack called book)
open Source.Tests (later priorDay sent)
open Transfer.SuretyOutcome

def c := limited 40
def heard := underLimit 40
def quiet := {heard with letters := []}
def payment := gross history 41
def allIssues := View.byDefect .all
def x : Filing :=
  ⟨⟨22,11,⟨1,1⟩,⟨1,2,100,7,.money 1,100⟩⟩,
    some ⟨23,11,⟨1,2⟩,⟨1,2,100,7,.money 1,100⟩⟩⟩
def r : Item Bond := ⟨52,11,⟨3,0⟩,called⟩

def figures (a : Joint) :=
  (OriginalReceipt.read c a .quotation Papers.Listing.Tests.all []).map (fun y =>
    (y.payment.delivery.what.units,y.payment.attributed,y.title.successor,y.title.held,y.excess))

def listsAt (f : File) (v := separate) (w := Basis.claim) (a := payment) :=
  (review c a f w v).map (fun y =>
    (y.title.successor.units,y.title.held,y.kept.map Defect.id,y.lost.map Defect.id))

def test (f : File) (d := lack) (w := Basis.claim) (v := separate)
    (q := r) (docs := x) (a := payment) :=
  contest c a f docs w v q d

def audit (a : Joint) (docs := x) :=
  (assess c a quiet docs .claim separate).map fun (y,p,n) =>
    (y.initial.inclusive,p,y.title.successor,y.title.held,n,y.kept.map Defect.id)

theorem twoExcesses :
    audit history = some (⟨99,40,60⟩,⟨100,history.actual,40⟩,called,59,0,[1,9]) ∧
    audit payment = some (⟨99,40,60⟩,⟨100,payment.actual,40⟩,called,59,1,[1,9]) ∧
    audit payment {x with suit := none} = none ∧
    audit {payment with payable := .unknown} = none := by
  repeat' first | apply And.intro | rfl

theorem repeat3483 :
    history.actual.what.units = 40 ∧ payment.actual.what.units = 41 ∧
    figures history = some (40,40,called,59,0) ∧ figures payment = some (41,40,called,59,1) ∧
    reconsider c history quiet .claim separate called = none ∧
    Surplus.canRaise c history quiet .claim separate called lack = some true ∧
    Surplus.canRaise c payment quiet .claim separate called lack = none ∧
    Surplus.canRaise c payment quiet .claim separate called later = none ∧
    listsAt quiet separate .claim history = some (40,59,[1,9],[]) ∧
    listsAt quiet = some (40,59,[1,9],[]) ∧
    test quiet = some true ∧ test quiet later = some true ∧
    test heard = some false ∧ test heard later = some false := by
  repeat' first | apply And.intro | rfl


theorem witness :
    OriginalReceipt.Fits c history ∧ ¬ OriginalReceipt.Fits c payment ∧
    Omission.Absent quiet ∧
    ∀ n, 40 ≤ n → ∀ w v,
      (review c (gross history n) quiet w v).map Surplus.Review.title =
        some ⟨59,called,c.terms,⟨2,1⟩⟩ ∧
      contest c (gross history n) quiet x w v r lack = some true ∧
      contest c (gross history n) quiet x w v r later = some true := by
  have no : Omission.Absent quiet := by
    simp [Omission.Absent,quiet,heard,underLimit,Surplus.Trials.heard,
      Source.Tests.announcedAll,Source.Tests.heard,Source.Tests.quiet,book,atPayment]
  have link : Linked c history quiet ⟨59,called,c.terms,⟨2,1⟩⟩ :=
    (title_iff _ _ _ .claim separate _).mp rfl
  have s (d : Defect) (m : Surplus.Available quiet d) : Scope c history quiet called d := by
    obtain ⟨y,h,e⟩ := Option.map_eq_some'.mp ((title_iff _ _ _ .claim separate _).mpr link)
    exact (scope_iff _ _ _ .claim separate _ _).mp ⟨y,h,by rw [e],m⟩
  refine ⟨show 40 ≤ 40 from Nat.le_refl _,(rejected_iff ..).mpr ⟨40,rfl,by decide,by decide⟩,no,?_⟩
  intro n hn w v
  have amount := (sameAmount_iff c history n).mpr (Or.inr
    (show min 99 40 ≤ min n 40 from by omega))
  obtain ⟨rev,_,ans⟩ := stable c history n quiet w v amount
  rw [rev,ans,ans]
  have allowed (d : Defect) (m : Surplus.Available quiet d) :
      contest c history quiet x w v r d = some true := by
    have keep := (preservation_iff c history quiet w v called d no).mpr (s d m)
    exact (contest_iff ..).mpr ⟨(filing_iff ..).mp rfl,by decide,(canRaise_iff ..).mp keep⟩
  exact ⟨(title_iff ..).mpr link,allowed _ ⟨by decide,rfl⟩,allowed _ ⟨by decide,rfl⟩⟩

def beforePayment (f : File) (t : Moment) (w := Basis.claim) (docs := x)
    (ps := [priorDay]) (ok := Evidence.yes) :=
  (inquire c ⟨0,0⟩ ps ok {f with stop := t} docs w separate).map fun y =>
    (y.notified,y.instruction.mustTell.map Defect.id,y.instruction.notTold.map Defect.id)

def atPrice (n : Nat) (e := priorDay) :=
  let f := Surplus.resize heard n
  (inquire c ⟨0,0⟩ [e] .yes {f with stop := ⟨1,4⟩} (filing c f) .claim separate).map fun y =>
    (y.prior,y.inclusive,y.instruction.mustTell.map Defect.id)

def one := {heard with told := [sent 1 ⟨1,4⟩]}
def both := {one with told := one.told ++ [sent 9 ⟨2,0⟩]}
def servedSuit := {quiet with letters := (Against.paper 23).letters}
def joined := {quiet with joined := book.joined}
def noSuit := {heard with p := {heard.p with suit := none}}

theorem withoutSuit :
    beforePayment noSuit ⟨1,4⟩ .claim {x with suit := none} = some (true,[1],[1]) ∧
    beforePayment noSuit ⟨1,4⟩ .lawsuit {x with suit := none} = some (false,[],[]) ∧
    test noSuit lack .claim separate r {x with suit := none} = some false ∧
    test noSuit lack .lawsuit separate r {x with suit := none} = some true ∧
    test {noSuit with letters := [], joined := book.joined}
      lack .claim separate r {x with suit := none} = some true := by
  repeat' first | apply And.intro | rfl

theorem early :
    inquiry c ⟨0,0⟩ [priorDay] .yes {heard with stop := ⟨1,4⟩} .claim separate = none ∧
    beforePayment heard ⟨1,1⟩ = none ∧
    beforePayment heard ⟨1,3⟩ = some (false,[],[]) ∧
    beforePayment heard ⟨1,4⟩ = some (true,[1],[1]) ∧
    beforePayment heard ⟨1,4⟩ .lawsuit = some (false,[],[]) ∧
    beforePayment servedSuit ⟨1,4⟩ .lawsuit = some (true,[1],[1]) ∧
    beforePayment joined ⟨1,4⟩ .lawsuit = some (true,[1],[1]) ∧
    beforePayment one ⟨1,4⟩ = some (true,[1],[1]) ∧
    beforePayment one ⟨2,0⟩ = some (true,[1],[]) ∧
    beforePayment one ⟨2,1⟩ = some (true,[1,9],[9]) ∧
    beforePayment heard ⟨2,1⟩ = some (true,[1,9],[1,9]) ∧
    beforePayment both ⟨2,1⟩ = some (true,[1,9],[]) ∧
    beforePayment quiet ⟨2,1⟩ = some (false,[],[]) ∧
    beforePayment heard ⟨1,4⟩ .claim x [priorDay] .unknown = none := by
  repeat' first | apply And.intro | rfl

theorem overclaim :
    atPrice 0 = none ∧
    atPrice 39 = some (⟨99,39,0⟩,⟨99,39,0⟩,[1]) ∧
    atPrice 40 = some (⟨99,40,0⟩,⟨99,40,0⟩,[1]) ∧
    atPrice 100 = some (⟨99,40,60⟩,⟨99,40,60⟩,[1]) ∧
    atPrice 101 = some (⟨99,40,61⟩,⟨99,40,61⟩,[1]) ∧
    atPrice 100 (sameTime 21) = some (⟨100,40,60⟩,⟨99,40,60⟩,[1]) ∧
    atPrice 100 (sameTime 24) = atPrice 100 (sameTime 21) ∧
    atPrice 100 (sameTime 22) = none ∧
    listsAt (Surplus.resize quiet 39) = none ∧
    listsAt (Surplus.resize quiet 40) = some (40,59,[1,9],[]) ∧
    listsAt (Surplus.resize quiet 101) = some (40,59,[1,9],[]) := by
  repeat' first | apply And.intro | rfl

theorem sanctions :
    test heard lack .lawsuit = some true ∧ test servedSuit lack .lawsuit = some false ∧
    test joined lack .lawsuit = some false ∧
    listsAt one = some (40,59,[1],[9]) ∧ listsAt one allIssues = some (40,59,[],[1,9]) ∧
    listsAt one .byRequest = some (40,59,[],[1,9]) ∧
    test one = some true ∧ test one later = some false ∧
    test one lack .claim allIssues = some false ∧
    test one lack .lawsuit allIssues = some true ∧
    test both lack .claim allIssues = some true ∧
    test {one with told := [sent 1 ⟨2,1⟩]} = some false ∧
    test {one with told := [sent 1 ⟨1,2⟩]} = some true ∧
    test {one with told := [⟨0,2,23,1,⟨1,2⟩⟩]} = some false ∧
    test {one with told := [⟨0,2,23,1,⟨1,4⟩⟩]} = some true ∧
    test {one with told := [⟨0,1,22,1,⟨1,4⟩⟩]} = some false ∧
    test {one with told := [⟨1,2,22,1,⟨1,4⟩⟩]} = some false := by
  repeat' first | apply And.intro | rfl

def defence := {both with proof := [⟨81,9,⟨2,0⟩,true,false⟩]}
def exhibit := {both with proof := [⟨81,22,⟨1,4⟩,false,true⟩]}

theorem evidence :
    listsAt defence = some (40,59,[1],[9]) ∧
    listsAt defence allIssues = some (40,59,[],[1,9]) ∧
    listsAt defence .byRequest = some (40,59,[1,9],[]) ∧
    listsAt exhibit allIssues = some (40,59,[1,9],[]) ∧
    listsAt exhibit .byRequest = some (40,59,[],[1,9]) ∧
    test {exhibit with sent := [sent 81 ⟨2,0⟩]} lack .claim .byRequest = some true ∧
    test {exhibit with sent := [sent 81 ⟨2,1⟩]} lack .claim .byRequest = some false := by
  repeat' first | apply And.intro | rfl

def sentBy (p d k : Key) (t : Moment) (deal := 11) :=
  {quiet with letters := [⟨32,deal,t,⟨p,d,k⟩⟩]}

theorem wrongNotice :
    test (sentBy 2 0 22 ⟨2,0⟩) = some false ∧
    test (sentBy 2 0 22 ⟨2,1⟩) = some true ∧
    test (sentBy 2 0 22 ⟨1,1⟩) = some true ∧
    test (sentBy 2 0 23 ⟨1,2⟩) = some true ∧
    test (sentBy 2 0 23 ⟨1,3⟩) = some false ∧
    test (sentBy 1 0 22 ⟨2,0⟩) = some true ∧
    test (sentBy 2 1 22 ⟨2,0⟩) = some true ∧
    test (sentBy 2 0 24 ⟨2,0⟩) = some true ∧
    test (sentBy 2 0 22 ⟨2,0⟩ 12) = some true ∧
    test {quiet with joined := heard.letters} = some true ∧
    test {quiet with letters := [⟨5,11,⟨2,1⟩,⟨2,0,22⟩⟩]} = none := by
  repeat' first | apply And.intro | rfl

def checkCall (e : Item Promise.Suit) :=
  beforePayment heard ⟨1,4⟩ .claim {x with call := e}

theorem wrongCall :
    checkCall x.call = some (true,[1],[1]) ∧
    checkCall {x.call with what := {x.call.what with k := 3}} = none ∧
    checkCall {x.call with what := {x.call.what with p := 0}} = none ∧
    checkCall {x.call with what := {x.call.what with instrument := 101}} = none ∧
    checkCall {x.call with what := {x.call.what with principal := 8}} = none ∧
    checkCall {x.call with what := {x.call.what with qty := 40}} = none ∧
    checkCall {x.call with what := {x.call.what with asset := .money 2}} = none ∧
    checkCall {x.call with uid := 26} = none ∧
    checkCall {x.call with time := ⟨1,0⟩} = none ∧
    checkCall {x.call with deal := 12} = none ∧
    test quiet lack .claim separate r {x with suit := none} = none ∧
    test quiet lack .claim separate r {x with suit := some {x.call with uid := 23}} = none ∧
    test (Surplus.Trials.change quiet {c.original with source := 8}) = none := by
  repeat' first | apply And.intro | rfl

def askFor (b : Bond) := test quiet lack .claim separate {r with what := b}
def dated (e : Item Bond) := test quiet lack .claim separate e


theorem attack :
    askFor called = some true ∧
    askFor {called with units := 41} = none ∧ askFor {called with units := 1} = none ∧
    askFor {called with units := 39} = none ∧ askFor {called with source := 8} = none ∧
    askFor {called with creditor := 1} = none ∧ askFor {called with debtor := 1} = none ∧
    askFor {called with basis := .recourse} = none ∧ askFor {called with object := .money 2} = none ∧
    dated {r with time := ⟨2,1⟩} = none ∧ dated {r with time := ⟨2,2⟩} = some true ∧
    dated {r with time := ⟨5,1⟩} = some true ∧ dated {r with time := ⟨5,2⟩} = none ∧
    dated {r with deal := 12} = none ∧ dated {r with uid := 5} = none ∧
    dated {r with uid := 22} = none ∧ dated {r with uid := 50} = none ∧
    test quiet ⟨1,⟨1,1⟩⟩ = none ∧ test quiet ⟨7,⟨1,0⟩⟩ = none ∧
    test {quiet with issues := [⟨9,⟨2,1⟩⟩]} ⟨9,⟨2,1⟩⟩ = none ∧
    test {quiet with issues := [lack,lack]} = none ∧
    test {quiet with issues := []} = none ∧ listsAt {quiet with issues := []} = some (40,59,[],[]) := by
  repeat' first | apply And.intro | rfl

def withPrior (n : Nat) := {payment with previous := [paid n]}
def paidBy (e : Item Delivery) := test quiet lack .claim separate r x {payment with actual := e}

theorem limits :
    figures (gross history 39) = some (39,39,{called with units := 39},60,0) ∧
    figures (gross history 0) = none ∧
    figures (withPrior 60) = some (41,40,called,0,1) ∧
    figures (withPrior 61) = some (41,39,{called with units := 39},0,2) ∧
    figures (withPrior 100) = none ∧
    Surplus.canRaise c (withPrior 60) quiet .claim separate called lack = some true ∧
    Surplus.canRaise c (withPrior 61) quiet .claim separate {called with units := 39} lack = some true ∧
    canRaise c (withPrior 61) quiet .claim separate called lack = none ∧
    canRaise c (withPrior 61) quiet .claim separate {called with units := 39} lack = some true ∧
    canRaise c (withPrior 100) quiet .claim separate called lack = none ∧
    atPrice 100 (paid 100) = some (⟨0,0,100⟩,⟨0,0,100⟩,[1]) := by
  repeat' first | apply And.intro | rfl

theorem refusal :
    paidBy {payment.actual with what := {payment.actual.what with recipient := 0}} = none ∧
    paidBy {payment.actual with what := {payment.actual.what with giver := 0}} = none ∧
    paidBy {payment.actual with what := {payment.actual.what with forKey := 100}} = none ∧
    paidBy {payment.actual with deal := 12} = none ∧ paidBy {payment.actual with uid := 50} = none ∧
    paidBy {payment.actual with time := ⟨2,2⟩} = none ∧
    listsAt quiet separate .claim {payment with payable := .unknown} = none ∧
    listsAt quiet separate .claim {payment with complete := .unknown} = none ∧
    listsAt quiet separate .claim {payment with cut := ⟨2,0⟩} = none ∧
    test {quiet with agreement := true} = none ∧
    beforePayment {heard with agreement := true} ⟨1,4⟩ = none ∧
    canRaise {c with rules := [Exceptions.pd .title]} payment quiet .claim separate called lack = none ∧
    canRaise {c with rules := [Exceptions.pd .documents]} payment quiet .claim separate called lack =
      some true := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.Portion.Trials
