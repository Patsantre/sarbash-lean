import Dogma.GiftAgreementBalance
import Dogma.GiftSeriesTests

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Dogma.GiftAgreement.Tests
open Replacement InnerGift GiftSeries
open GiftSeries.Tests (input start completed disputed principal debitAt first donated)

def base (uid := 51) : Request :=
  let q := input 10 10 uid 5
  {q with f:={q.f with t:={q.f.t with assistance:=[]}}}

def proposal (q : Request) (key := 810) : Offer :=
  ⟨⟨key,q.f.bond,q.f.act,30,10,⟨5,0⟩⟩,true,⟨5,0⟩,true⟩
def reply (o : Offer) (a : Bool) : Paper := ⟨o.terms,10,a,⟨5,0⟩,⟨5,1⟩,true⟩
def act := proposal (base 51)
def yes := reply act true
def no := {yes with accepts:=false}
def file (ps : List Paper) : File :=
  {book:=start 10,request:=base 51,offer:=some act,papers:=ps}
def check (ps : List Paper) := evaluate (file ps)
def status (f : File) :=
  let x := evaluate f
  (x.assent,x.bank.map (·.after.principal.units),
   x.row.map fun z => (z.gift,z.quotation.right,z.explanation.right))



theorem ten :
    let q := base 51
    let o := proposal q 50
    submit q o (reply o true) = completed ∧ submit q o (reply o false) = disputed ∧
    posting (start 10) q o [reply o true] = record (start 10) completed .someValue ∧
    posting (start 10) q o [reply o false] = record (start 10) disputed .someValue ∧
    status (file [yes])=(.response .yes,some 0,some (.given,.entitled 10,.noTransfer)) ∧
    status (file [no])=(.response .no,some 0,some (.intended,.entitled 10,.unreconciled)) ∧
    (check [yes]).bank=(check [no]).bank ∧
    (check [yes]).author=some ⟨0,10,-10⟩ ∧ (check [no]).author=none ∧
    (check [yes]).quotation=some ⟨0,0,0⟩ ∧ (check [no]).quotation=some ⟨0,0,0⟩ := by
  repeat' first | apply And.intro | rfl



theorem clash810 :
    yes.terms.number=810 ∧ no.terms.number=810 ∧
    status (file [yes,no])=(.response .conflict,some 0,none) ∧
    (check [yes,no]).bank=(check [yes]).bank ∧
    ((check [yes,no]).bank.bind (·.quotation.detail)) =
      some ⟨20,0,{principal 10 with creditor:=30},GiftSeries.Tests.terms⟩ ∧
    (check [yes,no]).author=none ∧
    check [yes,no]=check [no,yes] ∧
    check [yes,{no with accepts:=true}]=check [yes] ∧
    (check [yes,yes]).row.map (fun z => z.after.history.map Item.uid)=some [51] ∧
    (check [no,no]).row.map (·.gift)=some .intended ∧
    status (file [])=(.response .unknown,some 0,none) ∧
    (evidence (base 51) act []).options=[false,true] ∧
    (evidence (base 51) act [yes,no]).options=[] := by
  repeat' first | apply And.intro | rfl


theorem payment810 :
    let q := base 810
    let o := proposal q 50
    let f : File := {book:=start 10,request:=q,offer:=some o,
                      papers:=[reply o true,reply o false]}
    status f=(.response .conflict,some 0,none) ∧
    (evaluate f).bank.map (fun x => x.after.history.map Item.uid) = some [810] ∧
    status {f with papers:=[reply o true]}=
      (.response .yes,some 0,some (.given,.entitled 10,.noTransfer)) := by
  exact ⟨rfl,rfl,rfl⟩

def atCut (ps : List Paper) (t : Moment) :=
  {file ps with request:={base 51 with cut:=t}}
def newProof := {yes with proved:=⟨6,0⟩}
def late := {newProof with expressed:=⟨5,2⟩}
def boundary := {newProof with expressed:=⟨5,1⟩}

theorem times :
    status (atCut [newProof] ⟨5,9⟩)=(.response .unknown,some 0,none) ∧
    status (atCut [newProof] ⟨6,0⟩)=status (file [yes]) ∧
    status (atCut [late] ⟨6,0⟩)=(.response .unknown,some 0,none) ∧
    status (atCut [boundary] ⟨6,0⟩)=status (file [yes]) ∧
    status (atCut [no,newProof] ⟨5,9⟩)=status (file [no]) ∧
    status (atCut [no,newProof] ⟨6,0⟩)=status (file [no,yes]) ∧
    evaluate (atCut [no,late] ⟨6,0⟩)=evaluate (atCut [no] ⟨6,0⟩) ∧
    evaluate (atCut [boundary,newProof] ⟨6,0⟩)=evaluate (atCut [newProof,boundary] ⟨6,0⟩) ∧
    (evaluate (atCut [newProof] ⟨5,9⟩)).bank=(evaluate (atCut [newProof] ⟨6,0⟩)).bank ∧
    check [{yes with expressed:=⟨4,9⟩}]=check [] ∧
    check [{yes with proved:=⟨4,9⟩}]=check [] ∧
    (evaluate (atCut [yes] ⟨5,0⟩)).bank=none := by
  repeat' first | apply And.intro | rfl

def swap (x : Terms) := {yes with terms:=x}
def wrong (o : Offer) := {file [reply o true] with offer:=some o}

theorem substitutions :
    check [swap {act.terms with number:=811}]=check [] ∧
    check [swap {act.terms with about:={act.terms.about with deal:=18}}]=check [] ∧
    check [swap {act.terms with about:={act.terms.about with source:=98}}]=check [] ∧
    check [swap {act.terms with payment:={act.terms.payment with uid:=52}}]=check [] ∧
    check [swap {act.terms with payment:={act.terms.payment with
      what:={act.terms.payment.what with units:=9}}}]=check [] ∧
    check [swap {act.terms with donor:=31}]=check [] ∧
    check [no,swap {act.terms with donee:=11}]=check [no] ∧
    check [{yes with signer:=20}]=check [] ∧ check [{yes with reliable:=false}]=check [] ∧
    status (wrong {act with intent:=false})=(.incompatible,some 0,none) ∧
    status (wrong {act with proved:=⟨6,0⟩})=(.incompatible,some 0,none) ∧
    status (wrong {act with terms:={act.terms with number:=51}})=(.incompatible,some 0,none) ∧
    status (wrong {act with terms:={act.terms with
      about:={act.terms.about with deal:=18}}})=(.incompatible,some 0,none) := by
  repeat' first | apply And.intro | rfl

def change (q : Request) := {file [yes] with request:=q}
def naked : File := {book:=start 10,request:=base 51}
def barred := change {base 51 with limits:={personalBan:=true}}

theorem separation :
    let q := base 51
    status naked=(.absent,some 0,some (.other,.entitled 10,.notDetermined)) ∧
    status (change {q with f:={q.f with received:=false}})=(.response .yes,none,none) ∧
    status (change {q with f:={q.f with otherCompensation:=1}})=(.incompatible,some 0,none) ∧
    status (change {q with f:={q.f with own:=some (InnerGift.Tests.credit 1)}})=
      (.incompatible,some 0,none) ∧
    status (change completed)=(.incompatible,some 0,none) ∧
    status {naked with request:=completed}=(.absent,some 0,none) ∧
    status barred=status (file [yes]) ∧ (evaluate barred).quotation=none ∧
    (evaluate barred).author=some ⟨0,10,-10⟩ ∧
    (evaluate {file [yes] with book:={start 10 with history:=[q.f.act]}}).bank=none ∧
    (evaluate {file [yes] with book:={start 10 with history:=[q.f.act]}}).row=none := by
  repeat' first | apply And.intro | rfl

def pair (n : Nat) : File :=
  let d := {InnerGift.Tests.second with units:=n}
  {book:=InnerGift.Tests.ledger d,request:=InnerGift.Tests.target d,other:={complete:=true}}

def residual (f : File) :=
  (evaluate f).row.map fun x =>
    (x.after.principal.units,face x.after,x.quotation.right,x.explanation.right)

def separateClaim : Bond :=
  {InnerGift.Tests.second with deal:=910,creditor:=20,units:=1}



theorem hundred :
    (pair 100).request=InnerGift.Tests.two ∧
    residual (pair 100)=some (0,0,.entitled 100,.noTransfer) ∧
    (evaluate (pair 100)).triangle=some true ∧
    (evaluate (pair 100)).author=some ⟨0,0,0⟩ ∧
    (evaluate (pair 100)).quotation=some ⟨0,-100,100⟩ ∧
    residual (pair 101)=some (0,1,.entitled 100,.noTransfer) ∧
    (evaluate (pair 101)).author=some ⟨0,0,0⟩ ∧
    (evaluate (pair 101)).triangle=some false ∧
    (evaluate (pair 99)).bank=(evaluate (pair 100)).bank ∧
    (evaluate (pair 99)).row=none ∧
    (evaluate {(pair 100) with other:={}}).other=.unknown ∧
    (evaluate {(pair 100) with other:={}}).triangle=some false ∧
    (evaluate {(pair 100) with other:={claims:=[separateClaim]}}).other=.yes ∧
    (evaluate {(pair 100) with other:={complete:=true,claims:=[separateClaim]}}).triangle=
      some false ∧
    (evaluate {(pair 100) with request:=InnerGift.Tests.target {InnerGift.Tests.second with deal:=19}}).row=none := by
  repeat' first | apply And.intro | rfl

def part : File :=
  let q := input 100 31 62 8
  let g := proposal q
  {book:=InnerGift.Tests.initial,request:=q,offer:=some g,papers:=[reply g true]}

theorem partialRelease :
    residual part=some (69,100,.entitled 31,.noTransfer) ∧
    (evaluate part).author=some ⟨0,31,-31⟩ ∧
    (evaluate part).triangle=some false ∧ (evaluate part).quotation=some ⟨0,0,0⟩ ∧
    (evaluate part).row.map (·.gift)=some .given ∧
    ((evaluate part).row.bind (·.quotation.detail)).map (·.acquired.units)=some 31 ∧
    (evaluate {part with request:={part.request with limits:={monetaryPartBan:=true}}}).quotation=none := by
  repeat' first | apply And.intro | rfl

def begin : File := {book:=start 10,request:=first}
def finish (a : Bool) : File :=
  let q := input 6 6 42 6 .no
  let g := {proposal q 57 with terms:={(proposal q 57).terms with proposed:=⟨6,0⟩},proved:=⟨6,0⟩}
  let p := {reply g a with expressed:=⟨6,0⟩,proved:=⟨6,1⟩}
  {book:=post (start 10) first.f,request:=q,offer:=some g,papers:=[p]}


theorem history (a : Bool) :
    (evaluate begin).row.map (·.after) = some (finish a).book ∧
    (evaluate (finish a)).row.map (fun z =>
      (z.after.principal.units,face z.after,z.after.history.map Item.uid,z.gift))=
        some (0,6,[41,42],label a) ∧
    (evaluate (finish a)).author=(if a then some ⟨0,6,-6⟩ else none) ∧
    ((evaluate begin).row.bind fun x =>
       (evaluate (finish a)).row.map fun y => (x,y)) =
      run (start 10) first (donated a) .someValue ∧
    (evaluate (finish a)).bank=(evaluate (finish (!a))).bank := by
  cases a <;> repeat' first | apply And.intro | rfl

def neighbor (e : Evidence) (m : Benefit.Meaning) : File :=
  {book:=start 10,request:=choose m (GiftSeries.Tests.one e)}

theorem commonMeaning :
    (evaluate (neighbor .yes .someValue)).row.isSome=true ∧
    (evaluate (neighbor .yes .equivalent)).row=none ∧
    (evaluate (neighbor .yes .someValue)).bank=(evaluate (neighbor .yes .equivalent)).bank ∧
    (evaluate (neighbor .yes .someValue)).quotation=some ⟨0,-3,3⟩ ∧
    (∀ m, run (start 10) (GiftSeries.Tests.one .yes) (GiftSeries.Tests.two .no) m=none) :=
  ⟨rfl,rfl,rfl,rfl,GiftSeries.Tests.noCommonBenefit.2.2.1⟩



theorem witnesses :
    (∃ z, Finding (start 10) (base 51) act [yes] z ∧ z.gift=.given) ∧
    (∃ z, Finding (start 10) (base 51) act [no] z ∧ z.gift=.intended) ∧
    (∃ z, Decision (pair 100) z ∧ closed (pair 100).request z (pair 100).other=true) ∧
    (∃ s, Settled (outside (start 10)) (base 51) s) :=
  ⟨⟨_,(finding_iff ..).mp rfl,rfl⟩,⟨_,(finding_iff ..).mp rfl,rfl⟩,
    ⟨_,(decision_iff ..).mp rfl,rfl⟩,⟨_,(cash_iff ..).mp rfl⟩⟩



theorem cannotInfer :
    ¬∃ decideGift : Terms → Option GiftSeries.Receipt → Stage,
      ∀ ps z, Finding (start 10) (base 51) act ps z →
        decideGift act.terms (check ps).bank=z.gift := by
  rintro ⟨fn,h⟩
  obtain ⟨⟨x,s,k⟩,⟨y,t,l⟩,_⟩ := witnesses
  have i := h _ _ s
  have j := h _ _ t
  have same : (check [yes]).bank=(check [no]).bank := rfl
  rw [same,j,k,l] at i
  contradiction

end Dogma.GiftAgreement.Tests
