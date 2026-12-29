import Dogma.SecondDispositionProtection

set_option autoImplicit false

namespace Dogma.Cession.SecondDisposition.Tests
open AuthorityThen Holder.Document




def t3 : Moment := ⟨3,1⟩
def t5 : Moment := ⟨5,1⟩
def later : Moment := ⟨5,2⟩
def debt : Right :=
  ⟨⟨8,18,28,.agreement,14,11,.doAct,.money 1,100⟩,.ordinary,⟨⟨22,1⟩,none,none⟩⟩

def sheet (ws : List Window) : Roll := ⟨debt,11,ws,t5,t5,true⟩
def missing := {sheet [] with complete := false}
def full := sheet [⟨t3,none,none⟩]
def revoked := sheet [⟨t3,none,some t5⟩]
def recovered := sheet [⟨t5,none,none⟩]

def signature (d : Draft) (a : Actor) (stance := Evidence.yes) : Proof :=
  ⟨d,a,agent d.m a,addressee d.m a,true,d.m.date,d.m.date,stance⟩

def offer (id buyer : Nat) (agreed moment : Moment) (r : Roll) (stance := Evidence.yes) : Offer :=
  let price := Exchange.Intention.sale 1 79 ⟨7,1⟩
  let m : Move := ⟨id,18,8,14,11,buyer,moment⟩
  let d : Draft := ⟨m,2,debt,
    ⟨⟨100+id,300+id,id,.agreement,11,buyer,.doAct,.right 8,100⟩,
     ⟨200+id,300+id,id,.agreement,buyer,11,.doAct,.money 1,79⟩⟩⟩
  ⟨⟨debt,{m with date:=agreed},300+id,200+id,⟨11,buyer,true,true,100⟩,price,some price⟩,
   ⟨d,[signature d .assignor stance,signature d .assignee],r,{}⟩⟩

def a := offer 51 12 ⟨2,1⟩ t3 missing
def c := offer 52 13 ⟨5,0⟩ t5 (sheet [])
def book : Book := ⟨t3,t3,[debt.b]⟩
def pair (r : Roll) (s := missing) : Case :=
  ⟨book,{a with sale:={a.sale with roll:=s}},{c with sale:={c.sale with roll:=r}},⟨t5,t5⟩,[]⟩
def deniedBoth := pair (sheet [])
def old (q : Case) := Pool.evaluate q.inquiry q.view.known q.view.cut q.view.known {} q.extra
def paid (id buyer n : Nat) : Item Delivery :=
  ⟨1000+id,300+id,t5,⟨200+id,buyer,11,.money 1,n⟩⟩
def cash : Records :=
  {firstPrice := some [paid 51 12 79],secondPrice := some [paid 52 13 61]}

theorem bothDenied :
    old deniedBoth = [] ∧
    Pool.evaluate ⟨nextBook c.sale t5 book.bonds,c.sale,none⟩ t5 t5 t5 {} = [direct c] ∧
    (evaluate deniedBoth cash).earlier =
      ⟨some a.doc.exchange.title,.yes,.no,none,none,some a.doc.exchange.title,[direct a],some 79⟩ ∧
    (evaluate deniedBoth cash).later =
      ⟨some c.doc.exchange.title,.yes,.no,none,none,some c.doc.exchange.title,[direct c],some 61⟩ := by
  repeat' first | apply And.intro | rfl

def late := pair {sheet [] with known:=later}
def asOf (q : Case) (t k : Moment) := {q with view:=⟨t,k⟩}

theorem boundary :
    (evaluate late).earlier.reportedPower = .unknown ∧
    (evaluate late).later.reportedPower = .unknown ∧
    (evaluate late).later.unperformed = none ∧
    (evaluate late).later.claims = [] ∧
    (evaluate (asOf late t5 later)).later.claims = [direct c] ∧
    (evaluate (asOf deniedBoth t3 t3)).earlier.claims = [] ∧
    (evaluate (asOf deniedBoth t3 t5)).earlier.claims = [direct a] ∧
    (evaluate (asOf deniedBoth t3 t5)).later.claims = [] ∧
    (evaluate (asOf deniedBoth t5 t3)).earlier.claims = [] := by
  repeat' first | apply And.intro | rfl



def clash := pair (sheet []) revoked
def postponed := pair {sheet [] with known:=later} revoked

theorem lateConflict :
    old postponed = [previous postponed,direct c] ∧
    (evaluate postponed).later.claims = [previous postponed,direct c] ∧
    old clash = [] ∧
    (evaluate clash).earlier.reportedPower = .conflict ∧
    (evaluate clash).earlier.transfer = none ∧
    (evaluate clash).earlier.unperformed = none ∧
    (evaluate clash).earlier.claims = [] ∧
    (evaluate clash).later.reportedPower = .no ∧
    (evaluate clash).later.claims = [direct c] ∧
    (evaluate (asOf postponed t5 later)).later.claims = [direct c] ∧
    (evaluate (pair revoked (sheet []))).later.claims = [direct c] := by
  repeat' first | apply And.intro | rfl

def owner (y : Row) := y.transfer.map fun p =>
  (p.1.acquired.b.creditor,p.1.acquired.b.units,p.1.prior.b.units,p.2)
def title (p : Person) := some (p,100,0,[{debt.b with creditor:=p}])

theorem restored :
    (evaluate (pair recovered)).earlier.claims = [direct a] ∧
    owner (evaluate (pair recovered)).later = title 13 ∧
    (evaluate (pair recovered)).later.claims = [] ∧
    (evaluate (pair recovered)).later.unperformed = none ∧
    owner (evaluate (pair full)).earlier = title 12 ∧
    (evaluate (pair full)).later.reportedPower = .yes ∧
    (evaluate (pair full)).later.transfer = none ∧
    (evaluate (pair full)).later.claims = [previous (pair full)] ∧
    (evaluate (pair full)).later.unperformed = some c.doc.exchange.title ∧
    (evaluate (pair recovered full)).earlier.reportedPower = .conflict ∧
    (evaluate (pair recovered full)).later.reportedPower = .yes ∧
    (evaluate (pair recovered full)).later.transfer = none := by
  repeat' first | apply And.intro | rfl

theorem oneReturn :
    (evaluate (pair revoked) cash).later.claims = [previous (pair revoked),direct c] ∧
    (evaluate (pair revoked) cash).later.priceBack = some 61 ∧
    (evaluate (pair revoked) {cash with mode:=.together}).later.priceBack = none ∧
    (evaluate (pair revoked) {cash with secondPrice:=some []}).later.priceBack = some 0 ∧
    (evaluate (pair revoked) {cash with secondPrice:=some [paid 52 12 61]}).later.priceBack = none ∧
    (evaluate (pair revoked) {cash with secondPrice:=some [paid 52 13 80]}).later.priceBack = none ∧
    (evaluate (pair revoked) {cash with secondPrice:=none}).later.claims = [previous (pair revoked),direct c] := by
  repeat' first | apply And.intro | rfl

def proposed (x : Offer) := {x with file:={x.file with assent:=none}}
def twoOffers := {deniedBoth with a:=proposed a,c:=proposed c}
def noAct (e : Evidence) := {deniedBoth with c:=offer 52 13 ⟨5,0⟩ t5 (sheet []) e}

theorem agreementAndAct :
    (evaluate twoOffers).later.signatures = .yes ∧
    (evaluate twoOffers).earlier.promise = none ∧
    (evaluate twoOffers).later.promise = none ∧
    (evaluate twoOffers).later.unperformed = none ∧
    (evaluate twoOffers).later.claims = [] ∧
    (evaluate {deniedBoth with a:=proposed a}).later.claims = [direct c] ∧
    (evaluate (asOf deniedBoth ⟨5,0⟩ t5)).later.promise = some c.doc.exchange.title ∧
    (evaluate (asOf deniedBoth ⟨5,0⟩ t5)).later.unperformed = none ∧
    (evaluate (noAct .no)).later.unperformed = some c.doc.exchange.title ∧
    (evaluate (noAct .no)).later.claims = [] ∧
    (evaluate (noAct .unknown)).later.unperformed = none ∧
    (evaluate (noAct .conflict)).later.unperformed = none ∧
    (evaluate (noAct .unknown)).later.claims = [] := by
  repeat' first | apply And.intro | rfl

def changedSource := {debt with b:={debt.b with source:=29}}
def emptyTitle := {deniedBoth with initial:={book with bonds:=[]}}
def other := offer 51 13 ⟨2,1⟩ t3 missing
def tie : Case := {pair full with a:=offer 51 12 ⟨2,1⟩ t5 missing,initial:=⟨t5,t5,[debt.b]⟩}
def wrongRight : Case :=
  let d := {a.doc with right:=changedSource}
  let s := {a.sale with
    doc:=d,proofs:=[signature d .assignor,signature d .assignee],
    roll:={full with right:=changedSource}}
  {pair full with
    a:=⟨{a.file with right:=changedSource},s⟩,
    initial:={book with bonds:=[changedSource.b]}}



theorem identity :
    (evaluate (pair {sheet [] with right:=changedSource})).later.claims = [] ∧
    (evaluate (pair {sheet [] with who:=14})).later.claims = [] ∧
    (evaluate (pair {sheet [] with closed:=t3})).earlier.claims = [direct a] ∧
    (evaluate (pair {sheet [] with closed:=t3})).later.claims = [] ∧
    (evaluate (pair {sheet [] with closed:=t3})).later.transfer = none ∧
    (evaluate (pair missing)).later.claims = [] ∧
    (evaluate {pair full with a:=other}).later.claims = [] ∧
    linked tie = false ∧ first tie = none ∧ second tie = none ∧
    (evaluate tie).later.claims = [] ∧
    Warranty.matched c.doc.m (.prior wrongRight.a.doc.m) = true ∧
    (first wrongRight).isSome = true ∧ (evaluate wrongRight).later.claims = [] ∧
    original emptyTitle.initial c.sale t5 = none ∧
    (evaluate emptyTitle).later.claims = [direct c] ∧
    (evaluate {pair full with initial:=emptyTitle.initial}).later.claims = [] := by
  repeat' first | apply And.intro | rfl

def endDay : Moment := ⟨22,2⟩
def live := asOf (pair recovered) endDay endDay
def unpaid : Records := {cash with payments:=some [],inventory:=.yes}
def confirmation (m : Move) : Mail.Paper := ⟨m,14,11,.confirmation,true,endDay⟩
def proved (m : Move) : Records :=
  {unpaid with mail:=⟨.writing,[],[confirmation m]⟩}
def paidDebt : Records :=
  {unpaid with payments:=some [⟨907,18,⟨22,1⟩,⟨8,14,13,.money 1,100⟩⟩]}

theorem independent :
    owner (evaluate live unpaid).later = title 13 ∧
    (evaluate live unpaid).earlier.collection = none ∧
    (evaluate live unpaid).later.collection = some ⟨⟨0,100,0⟩,true,.decided true none⟩ ∧
    (evaluate live (proved a.doc.m)).later.collection = (evaluate live unpaid).later.collection ∧
    (evaluate live (proved c.doc.m)).later.collection = some ⟨⟨0,100,0⟩,true,.decided false none⟩ ∧
    (evaluate live {unpaid with inventory:=.unknown}).later.collection =
      some ⟨⟨0,100,0⟩,true,.incomplete⟩ ∧
    (evaluate live paidDebt).later.collection = some ⟨⟨100,0,0⟩,true,.settled⟩ ∧
    (evaluate live unpaid).later.unperformed = none ∧
    (evaluate live unpaid).later.claims = [] ∧
    (evaluate live unpaid).later.priceBack = none ∧
    (evaluate live (proved c.doc.m)).later.claims = [] ∧
    (evaluate live paidDebt).later.claims = [] := by
  repeat' first | apply And.intro | rfl



def early := {full with closed:=t3, known:=t3}
def challenge := pair (sheet []) early

theorem reconsider :
    owner (evaluate (asOf challenge t3 t3)).earlier = title 12 ∧
    owner (evaluate (asOf challenge t3 ⟨5,0⟩)).earlier = title 12 ∧
    (evaluate (asOf challenge t3 t5)).earlier.reportedPower = .conflict ∧
    (evaluate (asOf challenge t3 t5)).earlier.transfer = none ∧
    (evaluate (asOf challenge t3 t5)).later.claims = [] ∧
    old challenge = [] ∧
    (evaluate challenge).earlier.claims = [] ∧
    (evaluate challenge).later.claims = [direct c] ∧
    (evaluate challenge).later.transfer = none ∧
    (evaluate challenge).later.unperformed = some c.doc.exchange.title ∧
    (evaluate (pair {sheet [] with known:=later} early)).later.claims =
      [previous challenge] := by
  repeat' first | apply And.intro | rfl


theorem witnesses :
    (direct deniedBoth.c ∈ requests deniedBoth ↔ second deniedBoth = none) ∧
    (direct (pair recovered).c ∈ requests (pair recovered) ↔ second (pair recovered) = none) ∧
    (previous (pair revoked) ∈ requests (pair revoked) ↔
      ForPower (pair revoked).a.doc t5 (pair revoked).rolls ∧
      ¬ AgainstPower (pair revoked).a.doc t5 (pair revoked).rolls) := by
  refine ⟨(remedyAfterFailure deniedBoth ?_ ?_ ?_ ?_ ?_ (.inl rfl)).2.2,
    (remedyAfterFailure (pair recovered) ?_ ?_ ?_ ?_ ?_ (.inr rfl)).2.2,
    formerFromFacts (pair revoked) ?_ ?_ ?_ ?_ ?_⟩
  all_goals first
    | exact (linked_iff ..).mp rfl
    | exact (current_iff ..).mp rfl
    | exact (denied_iff ..).mp rfl
    | exact (attempted_iff ..).mp rfl
    | exact ⟨rfl,rfl⟩




def archived (x : Offer) (r : Roll) : Offer :=
  {x with sale:={x.sale with
    roll:=r
    proofs:=x.sale.proofs.map fun p => {p with made:=x.file.m.date,seen:=⟨8,1⟩}}}

def replay (ws : List Window) : Case :=
  let r := {sheet ws with closed:=⟨7,1⟩,known:=⟨8,1⟩}
  ⟨book,archived a r,archived c r,⟨t5,⟨9,2⟩⟩,[]⟩

theorem fromPool18 :
    power a.doc (replay []).a.sale.roll ⟨9,2⟩ = some false ∧
    power c.doc (replay []).c.sale.roll ⟨9,2⟩ = some false ∧
    post book (replay []).a.sale ⟨9,2⟩ = none ∧ old (replay []) = [] ∧
    Pool.evaluate ⟨⟨t5,t5,book.bonds⟩,(replay []).c.sale,none⟩ ⟨9,2⟩ t5 ⟨9,2⟩ {} =
      [direct c] ∧
    Pool.evaluate ⟨⟨t5,t5,book.bonds⟩,{(replay []).c.sale with
      roll:={(replay []).c.sale.roll with complete:=false}},none⟩ ⟨9,2⟩ t5 ⟨9,2⟩ {} = [] ∧
    (evaluate (replay [])).later.claims = [direct c] ∧
    (evaluate (replay [⟨later,none,none⟩])).later.claims = [direct c] ∧
    (evaluate (replay [⟨t5,none,none⟩])).later.claims = [] ∧
    owner (evaluate (replay [⟨t5,none,none⟩])).later = title 13 := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.SecondDisposition.Tests
