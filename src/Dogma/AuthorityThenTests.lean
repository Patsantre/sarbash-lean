import Dogma.AuthorityThenWarranty
import Dogma.CessionAuthorityTests
import Dogma.CessionTwoWillsTests

set_option autoImplicit false
namespace Dogma.Cession.AuthorityThen.Tests
open Holder.Document Warranty Warranty.Classification
open Cession.Trials (m claim)

def d0 : Moment := ⟨5,0⟩
def d1 : Moment := ⟨5,1⟩
def d2 : Moment := ⟨5,2⟩
def d6 : Moment := ⟨6,0⟩
def seen : Moment := ⟨8,1⟩
def debt := claim 100
def ledger (d := d1) : Book := ⟨d,d,[debt.b]⟩
def term (s := d0) (e : Option Moment := none) (v : Option Moment := none) : Window :=
  ⟨s,e,v⟩
def record (w : Window) : Roll := ⟨debt,3,[w],d2,d6,true⟩
def draft (u : Move) : Draft :=
  ⟨u,17,debt,
   ⟨⟨10,22+u.id,22,.agreement,3,u.next,.doAct,.right 7,100⟩,
    ⟨11,22+u.id,22,.agreement,u.next,3,.doAct,.money 1,80⟩⟩⟩
def sign (x : Draft) (a : Actor) (whenMade := d0) : Proof :=
  ⟨x,a,agent x.m a,addressee x.m a,true,whenMade,d6,.yes⟩
def sale (u : Move) (r : Roll) : Sale :=
  let x := draft u
  ⟨x,[sign x .assignor,sign x .assignee],r,{}⟩
def target := sale m (record (term d0))
def other : Move := {m with next:=7,id:=12,date:=d0}
def earlier := sale other target.roll
def alone (u : Sale) : Inquiry := ⟨ledger d1,u,none⟩
def pair (a c : Sale) : Inquiry := ⟨ledger a.doc.m.date,c,some a⟩
def causes (q : Inquiry) (why : Concern) (k := seen) (cut := d1) (view := seen) :=
  (ask q k cut view {} why).map Request.cause

def empty := {target with roll:={target.roll with windows:=[]}}

def withTerm (w : Window) := {target with roll:=record w}
def paidOut := [replace debt.b .creditor 6]
def saleAt (a : Sale) (b := ledger d1) (k := seen) := (post b a k).map Prod.snd
def result (a : Sale) :=
  (saleAt a, causes (alone a) .authority)
def yesResult : Option (List Bond) × List Concern := (some paidOut,[])
def denied : Option (List Bond) × List Concern := (none,[.authority])
def unsure : Option (List Bond) × List Concern := (none,[])


theorem begins :
    result (withTerm (term d0)) = yesResult ∧
    result (withTerm (term d1)) = yesResult ∧
    result (withTerm (term d2)) = denied ∧
    result (withTerm (term d6)) = denied := by
  repeat' first | apply And.intro | rfl

theorem expires :
    result (withTerm (term d0 (some d0))) = denied ∧
    result (withTerm (term d0 (some d1))) = yesResult ∧
    result (withTerm (term d0 (some d2))) = yesResult := by
  repeat' first | apply And.intro | rfl

def removal (d : Moment) := withTerm (term d0 none (some d))

theorem withdrawn :
    result (removal d0) = denied ∧ result (removal d1) = denied ∧
    result (removal d2) = yesResult ∧ result (removal d6) = yesResult ∧
    result (withTerm (term d0 (some d1) (some d1))) = denied ∧
    result (withTerm (term d0 (some d0) (some d2))) = denied ∧
    result {target with roll:={target.roll with windows:=[term d0 none (some d1),term d1]}}
      = yesResult := by
  repeat' first | apply And.intro | rfl

def against (r : Roll) := result {target with roll:=r}
def different : Right := {debt with b:={debt.b with source:=22}}

theorem coverage :
    result empty = denied ∧ against {empty.roll with complete:=false} = unsure ∧
    against {target.roll with complete:=false} = unsure ∧
    against {target.roll with who:=2} = unsure ∧
    against {empty.roll with who:=2} = unsure ∧
    against {target.roll with right:=different} = unsure ∧
    against {target.roll with right:={debt with b:={debt.b with key:=77}}} = unsure ∧
    against {target.roll with right:={debt with b:={debt.b with deal:=18}}} = unsure ∧
    against {target.roll with right:={debt with b:={debt.b with debtor:=8}}} = unsure ∧
    against {target.roll with closed:=d0} = unsure ∧
    against {target.roll with closed:=d1} = yesResult ∧
    against {target.roll with known:=d1} = unsure ∧
    result (withTerm (term d2 (some d1))) = unsure ∧
    result (withTerm (term d2 none (some d1))) = unsure := by
  repeat' first | apply And.intro | rfl

def g := sign target.doc .assignor
def h := sign target.doc .assignee
def bySeller (p : Proof) := {target with proofs:=[p,h]}

theorem signature :
    result (bySeller g) = yesResult ∧
    result (bySeller {g with made:=d1}) = yesResult ∧
    result (bySeller {g with made:=d2}) = unsure ∧
    result (bySeller {g with person:=2}) = unsure ∧
    result (bySeller {g with toParty:=7}) = unsure ∧
    result (bySeller {g with empowered:=false}) = unsure ∧
    result (bySeller {g with stance:=.no}) = unsure ∧
    result (bySeller {g with about:={target.doc with rev:=18}}) = unsure ∧
    result (bySeller {g with about:={target.doc with right:=different}}) = unsure ∧
    result (bySeller {g with about:={target.doc with m:={m with id:=12}}}) = unsure ∧
    result {target with proofs:=[g]} = unsure ∧
    result {target with proofs:=[g,h,{g with stance:=.no}]} = unsure ∧
    result {empty with proofs:=[h]} = unsure := by
  repeat' first | apply And.intro | rfl

theorem separate :
    power target.doc target.roll seen = some true ∧
    power empty.doc empty.roll seen = some false ∧
    (original (ledger d1) empty seen).isSome = true ∧
    post (ledger d1) empty seen = none ∧
    saleAt target (ledger d1) = some paidOut ∧
    saleAt target (ledger d0) = none ∧ saleAt target (ledger d2) = none ∧
    saleAt target {ledger d1 with bonds:=[different.b]} = none ∧
    saleAt target {ledger d1 with bonds:=[{debt.b with creditor:=4}]} = none ∧
    saleAt target {ledger d1 with bonds:=[debt.b,debt.b]} = none ∧
    saleAt target {ledger d1 with bonds:=[]} = none ∧
    saleAt target {ledger d1 with known:=d0} = none ∧
    saleAt {target with votes:={ban:=true}} = none := by
  repeat' first | apply And.intro | rfl

theorem known :
    saleAt target (ledger d1) d2 = none ∧ saleAt target (ledger d1) d6 = some paidOut ∧
    causes (alone empty) .authority d6 d0 seen = [] ∧
    causes (alone empty) .authority d6 d1 seen = [.authority] ∧
    causes (alone empty) .authority d6 d2 seen = [.authority] ∧
    causes (alone empty) .authority d6 d1 d2 = [] ∧
    causes (alone empty) .authority d6 d1 d6 = [.authority] ∧
    causes (alone empty) .authority d2 d1 seen = [] ∧
    causes (alone empty) .authority d6 seen d6 = [] ∧
    causes (alone {empty with roll:={empty.roll with known:=⟨6,1⟩}}) .authority d6 d1 seen = [] := by
  repeat' first | apply And.intro | rfl



def fact (day pos : Nat) : Stamp :=
  ⟨Warranty.Trials.finding .authority day 8, target.doc,pos,1⟩
def old (e : Stamp) :=
  (legacy (alone empty) seen seen {} [e]).map fun x => (x.applicant,x.target,x.cause)
def now (e : Stamp) (a := empty) :=
  (checked (alone a) seen seen {} [e]).map fun x => (x.applicant,x.target,x.cause)
def accepted : List (Person × Person × Concern) := [(6,3,.authority)]

theorem daySix :
    old (fact 5 1) = accepted ∧ old (fact 6 1) = accepted ∧
    now (fact 5 1) = accepted ∧ now (fact 6 1) = [] ∧
    old (fact 5 0) = old (fact 5 2) ∧
    now (fact 5 0) = [] ∧ now (fact 5 2) = [] ∧
    now (fact 5 1) target = [] ∧ now (fact 5 1) (removal d1) = accepted ∧
    now (fact 5 1) (removal d2) = [] ∧ now (fact 5 1) (removal d6) = [] ∧
    now (fact 5 1) (withTerm (term d6)) = accepted := by
  repeat' first | apply And.intro | rfl

theorem keepLimits :
    let e := fact 5 1
    now {e with row:={e.row with actor:=2}} = [] ∧
    now {e with row:={e.row with established:=false}} = [] ∧
    now {e with row:={e.row with attributable:=false}} = [] ∧
    now {e with row:={e.row with assignment:={m with next:=7}}} = [] ∧
    now {e with about:={e.about with right:=different}} = [] ∧
    now {e with learned:=2} = [] ∧
    (checked (alone empty) seen seen {agreed:=[13]} [fact 6 1,e]).map Request.cause =
      [.authority] := by
  intro e
  repeat' first | apply And.intro | rfl

def claimed (q : Inquiry) (p : Policy := {}) :=
  (assess q seen d1 seen p).map Request.cause
def checkEarlier (u : Move) := claimed (pair (sale u target.roll) target)
def firstIn (d : Moment) := checkEarlier {other with date:=d}



theorem boundaries :
    firstIn d0 = [.prior other] ∧ firstIn d1 = [] ∧ firstIn d2 = [] ∧
    checkEarlier {other with next:=6} = [] ∧
    checkEarlier {other with old:=8} = [] ∧ checkEarlier {other with id:=11} = [] ∧
    checkEarlier {other with deal:=18} = [] ∧ checkEarlier {other with key:=77} = [] ∧
    checkEarlier {other with debtor:=8} = [] ∧
    causes (pair earlier target) (.prior {other with date:=d1}) = [] ∧
    claimed (pair earlier target) {agreed:=[13]} = [.prior other] := by
  repeat' first | apply And.intro | rfl

def otherDoc := {earlier.doc with right:=different}
def otherSale : Sale :=
  ⟨otherDoc,[sign otherDoc .assignor,sign otherDoc .assignee],{target.roll with right:=different},{}⟩
def otherBook := {ledger d0 with bonds:=[different.b]}

theorem sameNumber :
    matched m (.prior otherSale.doc.m) = true ∧
    (post otherBook otherSale seen).isSome = true ∧
    prior otherBook otherSale target d1 seen = false ∧
    prior {otherBook with bonds:=[debt.b,different.b]} otherSale target d1 seen = false ∧
    claimed (pair otherSale target) = [] := by
  repeat' first | apply And.intro | rfl

def second := bySeller {g with made:=d1}
def onceTransferred := [replace debt.b .creditor 7]
def lateStart := record (term d1)
def noFirst := {earlier with roll:=lateStart}
def laterOnly := {second with roll:=lateStart}

theorem signedTwice :
    both earlier.doc seen earlier.proofs = .yes ∧ both second.doc seen second.proofs = .yes ∧
    saleAt earlier (ledger d0) = some onceTransferred ∧
    saleAt second (ledger d1) = some paidOut ∧
    saleAt second (nextBook second seen onceTransferred) = none ∧
    claimed (pair earlier second) = [.prior other] ∧
    both noFirst.doc seen noFirst.proofs = .yes ∧
    both laterOnly.doc seen laterOnly.proofs = .yes ∧
    matched m (.prior noFirst.doc.m) = true ∧
    saleAt noFirst (ledger d0) = none ∧ saleAt laterOnly (ledger d1) = some paidOut ∧
    claimed (pair noFirst laterOnly) = [] ∧
    claimed (pair {earlier with proofs:=[]} second) = [] ∧
    claimed (pair earlier {second with proofs:=[h]}) = [] := by
  repeat' first | apply And.intro | rfl

def together (w : Window) :=
  let r := record w
  claimed (pair {earlier with roll:=r} {second with roll:=r})



theorem incompatible :
    power earlier.doc earlier.roll seen = some true ∧
    power earlier.doc empty.roll seen = some false ∧
    power empty.doc empty.roll seen = some false ∧
    causes (pair earlier empty) .authority = [] ∧
    claimed (pair earlier empty) = [] ∧
    claimed (pair earlier {empty with roll:={empty.roll with complete:=false}}) = [.prior other] ∧
    together (term d0 none (some d0)) = [] ∧
    together (term d0 none (some d1)) = [.prior other,.authority] ∧
    together (term d0 none (some d2)) = [.prior other] ∧
    together (term d0 (some d0)) = [.prior other,.authority] ∧
    together (term d0 (some d1)) = [.prior other] := by
  repeat' first | apply And.intro | rfl



def onRelease (rule : Bargains.Rule) (law : Option Bargains.Rule := none) :
    Option (List Concern) := do
  let d ← legalTime ⟨some 2,some 2⟩ rule law 1
  let r : Roll := ⟨debt,3,[term ⟨2,0⟩],⟨7,2⟩,seen,true⟩
  let a := sale {other with date:=d} r
  let x := a.doc
  let a := {a with proofs:=[sign x .assignor ⟨2,1⟩,sign x .assignee ⟨2,1⟩]}
  return claimed (pair a {second with roll:=r})

theorem order :
    onRelease (.atPrice (some 4)) = some [.prior {other with date:=⟨4,1⟩}] ∧
    onRelease (.atPrice (some 5)) = some [] ∧
    onRelease (.atPrice (some 7)) = some [] ∧
    onRelease (.atPrice none) = none ∧
    onRelease (.byAct ⟨some 4,none⟩) = none ∧
    onRelease (.byAct ⟨some 4,some 4⟩) = some [.prior {other with date:=⟨4,1⟩}] ∧
    onRelease (.atPrice (some 4)) (some (.delayed 7)) = some [] := by
  repeat' first | apply And.intro | rfl



section
open Holder.Document.Trial (x)
def originalBook : Book := ⟨x.m.date,Trial.seen,Holder.Test.xs⟩
def fromTrial : Sale :=
  ⟨x,[Trial.g,Trial.h],⟨x.right,x.m.old,[term x.m.date],x.m.date,Trial.seen,true⟩,{}⟩

theorem originalTrial :
    post originalBook fromTrial Trial.seen = original originalBook fromTrial Trial.seen ∧
    saleAt fromTrial originalBook Trial.seen = some Holder.Test.second ∧
    saleAt (replaceWindow fromTrial (term x.m.date none (some x.m.date)))
      originalBook Trial.seen = none ∧
    saleAt {fromTrial with proofs:=[{Trial.g with empowered:=false},Trial.h]}
      originalBook Trial.seen = none := by
  repeat' first | apply And.intro | rfl
end



section
open Priority.Power.Tests (x y get paid)
def pairReasons (w : Window) :=
  let r := record w
  (assess (pair (sale x.m r) (sale y.m r)) seen d2 seen {scope:=.broad}).map Request.cause

theorem oldPair :
    get x y (paid y 37) = some (6,7,3,[.prior x.m,.authority],.due 37 0) ∧
    pairReasons (term d0 none (some d2)) =
      (Priority.Power.claims x y seen).map Request.cause ∧
    pairReasons (term d0) = [.prior x.m] ∧
    pairReasons (term d0 none (some d1)) = [] := by
  repeat' first | apply And.intro | rfl
end

def outside (why : Concern) : Stamp :=
  ⟨Warranty.Trials.finding why 3 7, target.doc,0,0⟩
def mixed (ks : List Key) :=
  (overlay (alone empty) seen seen {agreed:=ks}
    [outside (.objection 13),fact 6 1,fact 5 1,outside (.furtherLaw 7),fact 5 1]).map Request.cause

theorem otherGrounds :
    mixed [] = [.objection 13,.authority,.furtherLaw 7,.authority] ∧
    mixed [13] = [.authority,.furtherLaw 7,.authority] ∧
    (overlay (pair earlier second) seen seen {}
      [candidate (pair earlier second) seen (.prior other),fact 5 1]).map Request.cause =
      [.prior other] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.AuthorityThen.Tests
