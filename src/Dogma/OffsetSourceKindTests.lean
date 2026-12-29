import Dogma.OffsetSourceKindLoss
import Dogma.LossRationalTests

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000
namespace Dogma.Plural.Against.SourceKind.Tests
open Passive Timeline ShareBack
open Fraction.Insolvent
open Rational.Tests (submission)
open Timeline.Tests (closure contributionBy)

def stamp : Moment := ⟨3,3⟩
def now : Moment := ⟨3,8⟩
def plain : Inside := ⟨.yes,.yes,.ordinary,[]⟩
def joint : Paper (File × Principal × Offset.Term) :=
  ⟨((submission 7).a.loan.file,.loan,(submission 7).a.term),
   ⟨20,10,[11,12],1,[⟨20,1⟩,⟨10,1⟩,⟨11,1⟩,⟨12,1⟩]⟩,⟨1,0⟩,.yes,.yes⟩
def two : Paper (Bond × Bond × Offset.Term) :=
  let q := submission 7
  ⟨(q.work.job,q.a.price.b,q.a.price.term),⟨10,20,[],87,[⟨10,87⟩,⟨20,87⟩]⟩,⟨1,1⟩,.yes,.yes⟩

def original (n : Nat) (es : List Step := []) (who := Speaker.borrower) : Input :=
  let q := submission n es who
  ⟨q,{joint with text:=(q.a.loan.file,.loan,q.a.term)},.loan,
    ⟨61,17,⟨1,3⟩,⟨1,20,10,.money 1,n⟩⟩,.yes,
    {two with text:=(q.work.job,q.a.price.b,q.a.price.term)},.work,.yes⟩


def other (n : Nat := 7) (es : List Step := []) (who := Speaker.borrower) : Input :=
  let x := original n es who
  let b := x.q.a.loan
  let f := {b.file with group:={b.file.group with formation:=.another}}
  {x with
    q:={x.q with a:={x.q.a with loan:={b with file:=f}}}
    mainPaper:={joint with text:=(f,.price .goods 57,x.q.a.term)}
    cause:=.price .goods 57
    given:={x.given with what:=⟨1,20,10,.thing 57,1⟩}}

def provided (x : Input) (u : Kind) :=
  let w := x.q.work
  let o := u.subject w.result
  let y := {x with kind:=u,q:={x.q with work:={w with job:={w.job with object:=o}, delivered:={w.delivered with what:={w.delivered.what with object:=o}}}}}
  {y with
    otherPaper:={two with text:=(y.q.work.job,fee y,y.q.a.price.term)}
    q:={y.q with a:={y.q.a with price:={y.q.a.price with b:=fee y}}}}

def base := other 7
def service := provided base .service
def goods := provided base .goods
def obs (x : Input) :=
  (assess x).map fun z => (z.debt.due,z.works.openAmount,z.extinguished,z.paidOnLoan,z.paidOnWork)
def first (x : Input) (i := plain) := shares x i
def risk (x : Input) (p := 11) (i := plain) (d := closure) :=
  (afterLoss x i d now p).map fun z => (z.2.gone,z.2.whole,Rational.remains z.2)
def withPrice (x : Input) (v : Offset.Claim) :=
  {x with q:={x.q with a:={x.q.a with price:=v}}}
def notice (x : Input) (n : Nat) (t : Option Moment) :=
  let a := x.q.a
  {x with q:={x.q with a:=Against.Trials.change a {a.said.what with amount:=n,received:=t}}}

def before := ledger .receipt base.q.a stamp []
def real (x : Input) : Fraction.Entry :=
  ⟨x.q.a.loan,10,stamp,⟨93,17,stamp,⟨7,.paid 10 20 (.money 1) 7⟩⟩ :: x.q.es,.yes,.ordinary⟩

theorem gap :
    (before.map fun z => (z.used,z.book.due,z.cash,z.counter))=some (7,0,0,0) ∧
    (before.bind fun z => outcome base.q.a.loan 10 z.book stamp .ordinary)=none ∧
    Timeline.initialShares base.q .yes .yes .ordinary []=none ∧
    Later.after base.q .yes closure now 11=none ∧
    first base=some ⟨⟨7,3⟩,[11,12],⟨7,3⟩,⟨14,3⟩⟩ ∧
    obs base=some (0,0,7,0,0) ∧ risk base=some (⟨7,3⟩,⟨7,2⟩,⟨7,2⟩) ∧
    risk base 10=none ∧ risk base 12=none ∧ risk base 20=none := by
  repeat' first | apply And.intro | rfl

theorem kinds :
    obs service=obs base ∧ obs goods=obs base ∧
    first service=first base ∧ first goods=first base ∧
    risk service=risk base ∧ risk goods=risk base ∧
    first (other 7 [] .lender)=first base ∧ risk (other 7 [] .lender)=risk base ∧
    first (original 7)=first base ∧
    first (original 1200)=some ⟨⟨1200,3⟩,[11,12],⟨1200,3⟩,⟨2400,3⟩⟩ ∧
    risk (original 1200)=some (⟨1200,3⟩,⟨1200,2⟩,⟨1200,2⟩) := by
  repeat' first | apply And.intro | rfl

def returns := [contributionBy 5 12 1,contributionBy 7 11 2]
def repaid := other 7 returns
def actualMoney (x : Input) := Rational.check (Later.matter (real x) closure) now now 11

theorem comparison :
    base.q.es=[] ∧ (real base).steps.map Item.uid=[93] ∧
    (substitute base plain).map (fun f => f.steps.map Item.uid)=some [4] ∧
    first base=Fraction.Cash.inspect (real base) .yes [] ∧
    before.map Accounts.book=report (real base).b stamp (real base).steps ∧
    (afterLoss base plain closure now 11).map Prod.snd=actualMoney base ∧
    (afterLoss repaid plain closure now 11).map Prod.snd=actualMoney repaid ∧
    risk repaid=some (⟨4,3⟩,⟨6,2⟩,⟨2,2⟩) ∧
    risk (other 7 returns .lender)=risk repaid ∧
    first repaid=first base ∧ repaid.q.es=returns ∧ obs repaid=obs base ∧
    (afterLoss (original 7 returns) plain closure now 11).map Prod.snd=
      Later.after (original 7 returns).q .yes closure now 11 := by
  repeat' first | apply And.intro | rfl

def limited := notice base 6 (some stamp)
def paidLater := notice (other 7 [Timeline.Tests.loan 4 1]) 6 (some stamp)
def beforeBy (p : Person) := other 7 [Timeline.Tests.loan 2 1 p]
def feePart := other 7 [Against.Trials.priorFee 2]

theorem amountAndTime :
    obs limited=some (1,1,6,0,0) ∧ demand limited.q.a.loan (applied limited.q).book.due [12] 1=true ∧
    first limited=none ∧ risk limited=none ∧
    obs paidLater=some (0,1,6,1,0) ∧ first paidLater=none ∧ risk paidLater=none ∧
    obs (beforeBy 10)=obs paidLater ∧ first (beforeBy 10)=first base ∧
    obs (beforeBy 11)=obs paidLater ∧ first (beforeBy 11)=none ∧ risk (beforeBy 11)=none ∧
    obs feePart=some (2,0,5,0,2) ∧ first feePart=none ∧
    obs (other 7 [Against.Trials.priorFee 7])=some (7,0,0,0,7) ∧
    obs (other 7 [Timeline.Tests.loan 3 1])=none ∧
    first (other 7 [contributionBy 2 11 1])=none := by
  repeat' first | apply And.intro | rfl

def waiting := notice base 7 none
def priceTerm (t : Offset.Term) :=
  {withPrice base {base.q.a.price with term:=t} with
    otherPaper:={two with text:=(base.q.work.job,base.q.a.price.b,t)}}
def laterPrice := priceTerm (.on ⟨3,4⟩)
def laterMain :=
  {base with
    mainPaper:={base.mainPaper with text:=(base.q.a.loan.file,base.cause,.on ⟨3,4⟩)}
    q:={base.q with a:={base.q.a with term:=.on ⟨3,4⟩}}}
def currency :=
  let x := {base with q:={base.q with work:={base.q.work with currency:=2}}}
  {withPrice x {x.q.a.price with b:=fee x} with
    otherPaper:={two with text:=(x.q.work.job,fee x,x.q.a.price.term)}}

theorem possibilities :
    prospect waiting stamp=some (stamp,7) ∧ occurred waiting=none ∧
    first waiting=none ∧ risk waiting=none ∧ obs waiting=some (7,7,0,0,0) ∧
    occurred {base with q:={base.q with t:=⟨3,2⟩}}=none ∧
    occurred {base with q:={base.q with t:=stamp}}=some (stamp,7) ∧
    obs (notice base 7 (some ⟨3,0⟩))=none ∧
    obs laterPrice=obs waiting ∧ first laterPrice=none ∧
    prospect laterPrice ⟨3,4⟩=some (⟨3,4⟩,7) ∧
    first (priceTerm (.on stamp))=first base ∧
    first (priceTerm .missing)=first base ∧
    first (priceTerm .demand)=first base ∧
    first (withPrice laterPrice {laterPrice.q.a.price with permittedEarly:=true})=first base ∧
    first {laterPrice with q:={laterPrice.q with canPrepay:=true}}=none ∧
    first laterMain=none ∧ first {laterMain with q:={laterMain.q with canPrepay:=true}}=first base ∧
    first {laterMain with q:={laterMain.q with loanLaw:=true}}=none ∧
    plausible currency=true ∧ obs currency=obs waiting ∧ first currency=none ∧
    first (withPrice base {base.q.a.price with bars:=[.agreement]})=none ∧
    first (withPrice base {base.q.a.price with expiry:=some ⟨3,2⟩})=none := by
  repeat' first | apply And.intro | rfl

def invalid (e : Evidence) := {base with otherPaper:={two with valid:=e}}
def reference (k : Key) := withPrice base
  {base.q.a.price with b:={base.q.a.price.b with source:=k}}
def foreignSource := {base with otherPaper:={two with signs:={two.signs with draft:=99}}}
def wrongVote := {base with otherPaper:={two with signs:={two.signs with votes:=[⟨10,87⟩,⟨20,95⟩]}}}
def proposed := {base with q:={base.q with work:={base.q.work with accepted:=.unknown}}}
def unperformed :=
  let w := base.q.work
  {base with q:={base.q with work:={w with delivered:={w.delivered with what:={w.delivered.what with units:=0}}}}}

def raised :=
  let y := {base with q:={base.q with work:={base.q.work with agreedPrice:=12}}}
  withPrice y {y.q.a.price with b:=fee y}

theorem signedText :
    raised.q.a.price.b=fee raised ∧ raised.q.a.price.b.units=12 ∧
    raised.otherPaper=base.otherPaper ∧ obs raised=none ∧
    obs {raised with otherPaper:={two with text:=(raised.q.work.job,fee raised,raised.q.a.price.term)}}=
      some (0,5,7,0,0) ∧
    obs (withPrice laterPrice {laterPrice.q.a.price with term:=.missing})=none := by
  repeat' first | apply And.intro | rfl



theorem attacks :
    (ledger .receipt (reference 3491).q.a stamp []).map Accounts.used=some 7 ∧
    (ledger .receipt (invalid .no).q.a stamp []).map Accounts.used=some 7 ∧
    obs (reference 3491)=none ∧ first (reference 1350)=none ∧
    obs foreignSource=none ∧ obs wrongVote=none ∧ obs unperformed=none ∧
    obs {base with kind:=.service}=none ∧ obs {base with cause:=.loan}=none ∧
    obs {base with otherPaper:={two with live:=.no}}=none ∧
    obs {base with mainPaper:={joint with valid:=.unknown}}=none ∧
    plausible proposed=true ∧ obs proposed=none ∧
    plausible (invalid .unknown)=true ∧ plausible (invalid .conflict)=false ∧
    plausible (invalid .no)=false ∧ first (invalid .unknown)=none ∧
    first (invalid .conflict)=none ∧ first (invalid .no)=none ∧
    obs (withPrice base {base.q.a.price with b:={base.q.a.price.b with creditor:=11}})=none ∧
    obs {base with complete:=.unknown}=none ∧
    obs {base with given:={base.given with uid:=4}}=none := by
  repeat' first | apply And.intro | rfl

def pact (t : Moment) : Contract.Deed :=
  ⟨base.q.a.loan.file,10,t,.price [(10,4),(11,2),(12,1)]⟩
def signed (t : Moment) :=
  {plain with signatures:=[10,11,12].map fun p => Contract.Acceptance.mk p t (pact t)}
def asAgreed (t : Moment) :=
  (substitute base (signed t)).bind fun f =>
    Contract.inside f.b f.t f.steps (pact t) (signed t).signatures f.expense

theorem exceptions :
    first base {plain with own:=.unknown}=none ∧
    first base {plain with own:=.no}=none ∧
    risk base 11 {plain with complete:=.unknown}=none ∧
    first base {plain with terms:=.unknown}=none ∧
    first base (signed stamp)=none ∧ risk base 11 (signed stamp)=none ∧
    asAgreed stamp=some (.costs [(11,2),(12,1)]) ∧
    first base (signed now)=first base ∧ risk base 11 (signed now)=none ∧
    risk base 11 (signed ⟨3,9⟩)=risk base ∧
    risk base 11 plain {closure with noOtherTerms:=.unknown}=none ∧
    risk base 11 plain {closure with fullLedger:=.unknown}=none ∧
    risk base 11 plain {closure with closing:={closure.closing with entity:=11}}=none ∧
    risk {base with q:={base.q with t:=⟨3,5⟩}}=none ∧
    afterLoss base plain closure ⟨3,6⟩ 11=none ∧
    risk (other 7 [contributionBy 6 12 1])=none ∧
    risk (other 7 [contributionBy 5 12 3])=none := by
  repeat' first | apply And.intro | rfl

def duo :=
  let b := base.q.a.loan
  let f := {b.file with group:={b.file.group with payers:=⟨10,[12]⟩}}
  let votes := {joint.signs with rest:=[12],votes:=[⟨20,1⟩,⟨10,1⟩,⟨12,1⟩]}
  {base with mainPaper:={joint with signs:=votes,text:=(f,base.cause,base.q.a.term)},q:={base.q with a:={base.q.a with loan:={b with file:=f}}}}

theorem survivor :
    burden repaid plain closure now 10=some (⟨4,3⟩,⟨6,2⟩) ∧
    burden repaid plain closure now 11=burden repaid plain closure now 10 ∧
    burden repaid plain closure now 12=none ∧
    first duo=some ⟨⟨7,2⟩,[12],⟨7,2⟩,⟨7,2⟩⟩ ∧
    burden duo plain closure now 10=some (⟨7,2⟩,⟨7,1⟩) ∧
    risk duo 10=none ∧ risk duo 12=none ∧ risk duo 11=none := by
  repeat' first | apply And.intro | rfl

theorem everyone (ps : List Person) (n : Nat) :
    demand base.q.a.loan (answer base.q).debt.due ps n=false :=
  (initialEffects (x:=base) (i:=plain) gap.2.2.2.2.1).2.1 ps n


theorem reachable :
    Effect base stamp 7 ∧ Simple base.q ∧ Ordinary base plain stamp 7 ∧
    Known (original 7) ∧ clean (original 7).q=true ∧
    before=some (applied base.q) := by
  have e := (occurrence base stamp 7).mp rfl
  exact ⟨e,by repeat' first | apply And.intro | rfl,
    ((inspect_iff e plain (splitFor base)).mp rfl).1,
    ((assessed (original 7) (answer (original 7).q)).mp rfl).1,rfl,
    ledgerAgreement (x:=base) e.1 (by repeat' first | apply And.intro | rfl) rfl rfl⟩

end Dogma.Plural.Against.SourceKind.Tests
