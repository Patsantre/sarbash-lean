import Dogma.IncomeCapChange
import Dogma.PromiseAgreedTests


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
namespace Dogma.IncomeCap.Tests
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)
open Backing.Schedule.Tests (price payment)
open Personal.Promise.Triangle.Tests (q pact)

def first : Moment := ⟨5,1⟩
def lastDue : Moment := ⟨10,1⟩
def nowAt : Moment := ⟨12,0⟩
def next : Moment := ⟨12,1⟩
def chosen : Target := .only first 40

def one (n : Nat) : Posting := ⟨payment n first 2,first⟩
def two (n : Nat) : Posting := ⟨payment n lastDue 3,lastDue⟩
def later (n : Nat) : Posting := ⟨payment n next 4,first⟩
def book : Journal := [one 40,two 10]

def sale (s : Nat) (xs : Journal) (v := 1) : Plan :=
  let p := price 10
  let terms := {p.contract with price := s}
  let pg := {p.sellerCopy.contents with version := v, terms := terms}
  {p with
    contract := terms, price := Sale.fee terms, paid := xs.map Posting.receipt,
    signatures := {p.signatures with draft := v,votes := [⟨1,v⟩,⟨0,v⟩]},
    sellerCopy := ⟨1,pg⟩,buyerCopy := ⟨0,pg⟩}

def docs (s : Nat) (target : Target) (lim := some 40) (rev := 1) (saleRev := 1)
    (signedAt := Moment.mk 1 2) : Papers :=
  let o := pact lim
  let b := {o.beneficiary.terms with principal := {o.beneficiary.terms.principal with units := s}}
  let a : Sheet := ⟨rev,saleRev,target⟩
  ⟨⟨{o.beneficiary with terms := b},a⟩,
    ⟨{o.giver with terms := b,date := signedAt},a⟩,.riskyPeriod,none⟩

def onlyFirst := docs 100 chosen
def ceiling := docs 100 .price
def showClaim (o : Option Report) :=
  o.map fun a => (a.account.openAmount,a.exposed,a.request)

def checkAt (w : Papers) (p : Plan) (xs : Journal) (t := nowAt) :=
  showClaim (asOf w p t xs)

theorem fortyTen :
    checkAt (docs 50 chosen) (sale 50 [one 40]) [one 40] = some (10,0,none) ∧
    checkAt (docs 50 .price) (sale 50 [one 40]) [one 40] = some (10,10,some (q 10)) ∧
    checkAt onlyFirst (price 10) book = some (50,0,none) ∧
    checkAt ceiling (price 10) book = some (50,50,some (q 40)) ∧
    checkAt (docs 100 .price none) (price 10) book = some (50,50,some (q 50)) ∧
    checkAt (docs 100 chosen none) (price 10) book = some (50,0,none) ∧
    checkAt onlyFirst (price 50) [one 40,two 50] = some (10,0,none) ∧
    checkAt ceiling (price 50) [one 40,two 50] = some (10,10,some (q 10)) := by
  repeat' first | apply And.intro | rfl

def splitPay : Journal := [one 15,two 10]
def second : Target := .only lastDue 60

theorem partialPayments :
    checkAt onlyFirst (sale 100 splitPay) splitPay = some (75,25,some (q 25)) ∧
    checkAt (docs 100 chosen (some 12)) (sale 100 splitPay) splitPay =
      some (75,25,some (q 12)) ∧
    checkAt onlyFirst (sale 100 [one 15,two 55]) [one 15,two 55] =
      some (30,25,some (q 25)) ∧
    checkAt (docs 100 second none) (sale 100 splitPay) splitPay = some (75,50,some (q 50)) ∧
    checkAt (docs 100 second none) (price 10) book = some (50,50,some (q 50)) ∧
    checkAt (docs 100 second) (price 60) [one 40,two 60] = some (0,0,none) ∧
    checkAt ceiling (price 60) [] = some (0,0,none) ∧
    checkAt onlyFirst (sale 100 [one 39]) [one 39] = some (61,1,some (q 1)) ∧
    checkAt onlyFirst (sale 100 []) [] = some (100,40,some (q 40)) ∧
    checkAt ceiling (sale 100 []) [] = some (100,100,some (q 40)) := by
  repeat' first | apply And.intro | rfl



def otherBook : Journal := [⟨(one 40).receipt,lastDue⟩,two 10]

theorem attribution :
    otherBook.map Posting.receipt = book.map Posting.receipt ∧
    checkAt onlyFirst (price 10) book = some (50,0,none) ∧
    checkAt onlyFirst (price 10) otherBook = some (50,40,some (q 40)) ∧
    checkAt ceiling (price 10) otherBook = checkAt ceiling (price 10) book ∧
    checkAt (docs 80 chosen) (sale 80 [one 40]) [one 40] = some (40,0,none) ∧
    checkAt (docs 80 (.only lastDue 40)) (sale 80 [one 40]) [one 40] =
      some (40,40,some (q 40)) := by
  repeat' first | apply And.intro | rfl

theorem noFunctionOfTotal :
    ¬ ∃ f : Nat → Option Suit, ∀ xs a, hear onlyFirst (price 10) nowAt xs = some a →
        a.request = f a.account.openAmount := by
  rintro ⟨f,h⟩
  let a : Report := ⟨onlyFirst.creditor.sheet,⟨1,2⟩,some 40,⟨50,50,0⟩,0,none⟩
  let b := {a with exposed := 40,request := some (q 40)}
  have n : none = f 50 := h book a rfl
  have y : some (q 40) = f 50 := h otherBook b rfl
  rw [← n] at y
  contradiction

def repeated : Journal := [one 15,⟨payment 5 lastDue 2,first⟩]
def wrong : Journal := [one 40,⟨payment 10 lastDue 3,⟨10,0⟩⟩]
def forged : Journal := [one 40,⟨{payment 10 lastDue 3 with deal := 16},lastDue⟩]

theorem replay :
    checkAt onlyFirst (sale 100 repeated) repeated = none ∧
    checkAt ceiling (sale 100 repeated) [] = none ∧
    checkAt onlyFirst (price 10) (one 40 :: book) = none ∧
    checkAt onlyFirst (price 10) [] = none ∧
    checkAt onlyFirst (price 10) [one 40] = none ∧
    checkAt onlyFirst (price 10) [one 40,two 11] = none ∧
    checkAt onlyFirst (price 10) wrong = none ∧
    checkAt onlyFirst (sale 100 forged) forged = none ∧
    checkAt onlyFirst (sale 100 [one 41]) [one 41] = none ∧
    checkAt onlyFirst (sale 100 [two 61]) [two 61] = none ∧
    checkAt onlyFirst (sale 100 [one 15,later 10]) [one 15,later 10] next =
      some (75,15,some (q 15)) := by
  repeat' first | apply And.intro | rfl

def reseal (w v : Papers) : Papers := {w with surety := v.surety}
def undated := docs 100 (.only ⟨5,0⟩ 40)
def newSale := sale 100 book 2
def newTerms := docs 100 chosen (some 40) 2 2
def badParty := {onlyFirst with
  surety := {onlyFirst.surety with signed := {onlyFirst.surety.signed with who := 0}}}
def badK := {onlyFirst with
  creditor := {onlyFirst.creditor with signed := {onlyFirst.creditor.signed with who := 2}}}

theorem signatures :
    onlyFirst.deed = ceiling.deed ∧
    checkAt (reseal onlyFirst ceiling) (price 10) book = none ∧
    checkAt (reseal ceiling onlyFirst) (price 10) book = none ∧
    checkAt (reseal onlyFirst (docs 100 chosen (some 40) 2)) (price 10) book = none ∧
    checkAt (reseal onlyFirst (docs 100 chosen (some 39))) (price 10) book = none ∧
    checkAt (docs 100 chosen (some 0)) (price 10) book = none ∧
    checkAt badParty (price 10) book = none ∧ checkAt badK (price 10) book = none ∧
    checkAt undated (price 10) book = none ∧
    checkAt (docs 100 (.only first 39)) (price 10) book = none ∧
    checkAt onlyFirst newSale book = none ∧
    checkAt newTerms {newSale with buyerCopy := (price 10).buyerCopy} book = none ∧
    checkAt newTerms newSale book = some (50,0,none) ∧
    checkAt {onlyFirst with reason := .otherSecurity} (price 10) book =
      checkAt onlyFirst (price 10) book ∧
    checkAt {ceiling with reason := .riskyPart,side := some ⟨1,0,5,some 2⟩} (price 10) book =
      checkAt ceiling (price 10) book := by
  repeat' first | apply And.intro | rfl

def appended := splitPay ++ [later 25]
def amendment (s : Target) :=
  let v := docs 100 s (some 40) 2 1 next
  {v with creditor := {v.creditor with signed := {v.creditor.signed with date := ⟨11,1⟩}}}

def amended := amendment .price

theorem clocks :
    checkAt onlyFirst (price 10) book lastDue = none ∧
    checkAt onlyFirst (price 10) book ⟨10,2⟩ = some (50,0,none) ∧
    hear onlyFirst (sale 100 appended) nowAt appended = none ∧
    checkAt onlyFirst (sale 100 appended) appended nowAt = some (75,25,some (q 25)) ∧
    checkAt onlyFirst (sale 100 appended) appended next = some (50,0,none) ∧
    checkAt onlyFirst (sale 100 appended) appended ⟨12,2⟩ = some (50,0,none) ∧
    checkAt amended (price 10) book nowAt = none ∧
    checkAt amended (price 10) book next = some (50,50,some (q 40)) ∧
    (asOf amended (price 10) next book).map Report.effective = some next ∧
    (asOf onlyFirst (price 10) next book).map Report.effective = some ⟨1,2⟩ := by
  repeat' first | apply And.intro | rfl

theorem editions :
    showClaim (change onlyFirst amended (price 10) nowAt book) = some (50,0,none) ∧
    showClaim (change onlyFirst amended (price 10) next book) = some (50,50,some (q 40)) ∧
    showClaim (change ceiling (amendment chosen) (price 10) nowAt book) =
      some (50,50,some (q 40)) ∧
    showClaim (change ceiling (amendment chosen) (price 10) next book) = some (50,0,none) ∧
    change onlyFirst (reseal onlyFirst amended) (price 10) next book = none ∧
    change onlyFirst (docs 100 .price (some 40) 1 1 next) (price 10) next book = none ∧
    change onlyFirst (docs 100 .price (some 40) 2 1 ⟨1,2⟩) (price 10) next book = none ∧
    change onlyFirst (docs 100 .price (some 40) 2 2 next) (price 10) next book = none ∧
    change onlyFirst amended newSale next book = none := by
  repeat' first | apply And.intro | rfl

theorem prior :
    (hear (whole Agreed.Tests.late (price 26) 9) (price 26) nowAt []).map view =
      (Agreed.examine Agreed.Tests.late (price 26) nowAt).map Prod.snd ∧
    checkAt (whole Agreed.Tests.late (price 26) 9) (price 26) [] =
      some (34,34,some (q 19)) ∧
    Agreed.Tests.read onlyFirst.deed (price 10) = some (50,some (q 40)) ∧
    checkAt onlyFirst (price 10) book = some (50,0,none) := by
  exact ⟨legacy ..,rfl,rfl,rfl⟩

end Dogma.IncomeCap.Tests
