import Dogma.SuretyQualityPrice
import Dogma.SuretyQualityGround
import Dogma.PleaBargainTests



set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Dogma.Personal.SuretyQuality.Tests
open RightBeforeSurety Promise

def deal := Plea.Bargain.Tests.contract {Plea.Bargain.Tests.sale with price:=9} 9
def packet (g : Nat) : Item Delivery := ⟨92,11,⟨3,2⟩,⟨8,1,0,.thing 17,g⟩⟩
def transfer (p : Nat) : Item Delivery := ⟨93,11,⟨4,1⟩,⟨7,0,1,.money 1,p⟩⟩
def history (xs : List (Item Delivery)) (t : Moment) : Input :=
  {sale:={deal with record:={deal.record with events:=xs,atTime:=⟨8,9⟩}},cut:=t}
def checkAt (g p : Nat) (t : Moment) := history [packet g,transfer p] t
def standard := checkAt 7 2 ⟨5,0⟩
def priceCover : Cover :=
  ⟨{bank with scope:=.specified 7,totalPaymentLimit:=some 9},.document 11,
    [Sale.fee deal.record.terms],[11],⟨1,1⟩,0⟩
def bill (n : Nat) : Suit := ⟨1,2,100,7,.money 1,n⟩


theorem changedPayment :
    valid standard=true ∧ accepted standard=7 ∧ paid standard=2 ∧ debt standard=7 ∧
    claim standard priceCover 5=some (bill 5) ∧ claim standard priceCover 6=none ∧
    let more := checkAt 7 3 ⟨5,0⟩
    valid more=true ∧ accepted more=7 ∧ paid more=3 ∧ debt more=6 ∧
    court more 4=some .pass ∧ inspect more 5=some (.doubtful .exchange) ∧
    claim more priceCover 4=some (bill 4) ∧ claim more priceCover 5=none := by
  repeat' first | apply And.intro | rfl

def notice : Notice := ⟨0,1,⟨3,3⟩,Alternative.Buyer.fixDefect,⟨5,4⟩⟩
def good : UnitTest := ⟨10,none⟩
def below (day : Nat) (quality := 10) : UnitTest := ⟨9,some ⟨⟨day,1⟩,1,quality⟩⟩
def clean (n : Nat) : Lot := ⟨⟨packet n,12,true⟩,12,2,10,List.replicate n good,none⟩
def one : Lot :=
  {clean 7 with units:=below 6 :: List.replicate 6 good,choice:=some notice}
def two : Lot :=
  {one with units:=below 6 :: below 7 :: List.replicate 5 good}
def pay (f : Input) (l : Lot) (n : Nat) := priceClaim f l .untilFixed priceCover n

theorem levels :
    admitted standard (clean 7)=true ∧ admitted standard one=true ∧ admitted standard two=true ∧
    faults one=1 ∧ faults two=2 ∧ receivedUnits two standard.cut=7 ∧
    pay standard (clean 7) 5=some (bill 5) ∧ pay standard (clean 7) 6=none ∧
    pay standard one 4=some (bill 4) ∧ pay standard one 5=none ∧
    pay standard two 3=some (bill 3) ∧ pay standard two 4=none ∧
    priceClaim standard two .quantityOnly priceCover 5=some (bill 5) ∧
    pay (checkAt 7 3 ⟨5,0⟩) two 2=some (bill 2) ∧ pay (checkAt 7 3 ⟨5,0⟩) two 3=none ∧
    pay standard two 0=none := by
  repeat' first | apply And.intro | rfl

theorem range (n : Nat) :
    (pay standard one n=some (bill n) ↔ 0<n ∧ n≤4) ∧
    (pay standard two n=some (bill n) ↔ 0<n ∧ n≤3) := by
  have band (l : Lot) (ok : admitted standard l=true) :=
    interval standard l .untilFixed priceCover (bill 9) n ((admitted_iff ..).mp ok)
      rfl (by decide) (fun h => by cases h.1.2.1) (by simp [Opposed,standard,checkAt,history])
      ⟨rfl,by decide,by decide⟩ rfl
  exact ⟨band one rfl,band two rfl⟩

def day (d i : Nat) := checkAt 7 2 ⟨d,i⟩

theorem repairDates :
    pending two ⟨3,1⟩=0 ∧ pending two ⟨3,2⟩=2 ∧
    correction (day 3 2) two=none ∧ correction (day 3 3) two=some (notice,2) ∧
    correction (day 5 4) two=some (notice,2) ∧ correction (day 5 5) two=some (notice,2) ∧
    correction (day 6 1) two=some (notice,1) ∧ correction (day 7 1) two=none ∧
    repairLate two ⟨5,4⟩=false ∧ repairLate two ⟨5,5⟩=true ∧
    pay (day 6 0) two 4=none ∧ pending two ⟨6,1⟩=1 ∧
    pay (day 6 1) two 4=some (bill 4) ∧ pay (day 6 1) two 5=none ∧
    pay (day 7 0) two 5=none ∧ pending two ⟨7,1⟩=0 ∧
    repairLate two ⟨7,1⟩=false ∧ accepted (day 7 1)=7 ∧ debt (day 7 1)=7 ∧
    pay (day 7 1) two 5=some (bill 5) ∧ pay (day 7 1) two 6=none ∧
    observed (day 7 1) two .quality=true ∧
    pay (day 7 1) {two with units:=below 6 :: below 7 9 :: List.replicate 5 good} 5=none := by
  repeat' first | apply And.intro | rfl

theorem unchanged (c : Cover) (n : Nat) :
    priceClaim standard two .quantityOnly c n=claim standard c n ∧
    priceClaim (day 7 1) two .untilFixed c n=claim (day 7 1) c n :=
  ⟨original _ _ _ _ _ ((admitted_iff ..).mp rfl) rfl,
   original _ _ _ _ _ ((admitted_iff ..).mp rfl) rfl⟩

def noBalance := checkAt 7 5 ⟨5,0⟩
def pleaded : Input :=
  {day 8 9 with process:=some ⟨47,6,⟨7,0⟩,[⟨47,cash standard,0,⟨8,9⟩⟩]⟩}
def impediment : Input :=
  {standard with
    blocks:=[⟨7,11,1,0,⟨4,2⟩,some ⟨5,2⟩,.omission .terms true⟩],
    readyWithHelp:=true,noOtherWay:=true}

theorem debtAndAccess :
    born (day 1 1)=false ∧ debt (day 2 0)=9 ∧
    debt (day 4 1)=7 ∧ due (day 4 1)=true ∧ pay (day 4 999) two 3=none ∧
    debt standard=7 ∧ delayed standard=true ∧ pay standard two 3=some (bill 3) ∧
    debt noBalance=4 ∧ delayed noBalance=true ∧ claim noBalance priceCover 1=some (bill 1) ∧
    pay noBalance two 1=none ∧ debt impediment=7 ∧ court impediment 3=some .pass ∧
    pay impediment two 3=none ∧ pay {impediment with noOtherWay:=false} two 3=some (bill 3) ∧
    debt pleaded=7 ∧ court pleaded 5=some .pass ∧ timeBar pleaded=true ∧ pay pleaded two 5=none ∧
    pay (day 8 9) two 5=some (bill 5) := by
  repeat' first | apply And.intro | rfl

theorem exhausted (n : Nat) (q : Suit) :
    Outstanding noBalance ∧ pay noBalance two n ≠ some q := by
  refine ⟨(outstanding_iff ..).mp (by decide),?_⟩
  by_cases p : 0<n
  · apply held_back
    change 7 < 5+n+2
    omega
  intro h
  exact p ((price_iff ..).mp h).1.2.2.2.2.2.1

def capped := {priceCover with guaranty:={priceCover.guaranty with totalPaymentLimit:=some 3}}
theorem personalBar :
    supported standard two .untilFixed 3=true ∧
    priceClaim standard two .untilFixed capped 3=some (bill 3) ∧
    priceClaim standard two .untilFixed {capped with spent:=1} 3=none ∧
    priceClaim standard two .untilFixed {capped with spent:=1} 2=some (bill 2) ∧
    priceClaim standard two .untilFixed {capped with spent:=3} 1=none ∧
    priceClaim standard two .untilFixed
      {capped with guaranty:={capped.guaranty with activeOn:=fun d => decide (d<5)}} 3=none ∧
    priceClaim standard two .untilFixed
      {capped with guaranty:={capped.guaranty with route:=.subsidiary}} 3=none := by
  repeat' first | apply And.intro | rfl



def supplies : Cover :=
  ⟨{bank with id:=101,debtor:=1,creditor:=0,scope:=.specified 8,totalPaymentLimit:=some 4},
    .document 11,[item standard],[11],⟨1,1⟩,0⟩
def deliveryBill (n : Nat) : Suit := ⟨0,2,101,8,.money 1,n⟩
def episode : Episode :=
  ⟨[],.negligence,⟨item standard,.signedDocument,⟨2,0⟩,none,[.quality,.late,.place],3,none⟩⟩
def fine (f : Input) (l : Lot) (n : Nat) := fineClaim f l episode supplies n
def whole (d i : Nat) := checkAt 9 2 ⟨d,i⟩
def fullOne : Lot :=
  {clean 9 with units:=below 6 :: List.replicate 8 good,choice:=some notice}
def fullTwo : Lot :=
  {fullOne with units:=below 6 :: below 7 :: List.replicate 7 good}



theorem fullDelivery :
    secured (whole 1 1) fullTwo supplies=false ∧ secured (whole 2 0) fullTwo supplies=true ∧
    openGoods (whole 3 1) fullTwo=9 ∧ secured (whole 3 1) fullTwo supplies=true ∧
    breach (whole 3 1) fullTwo [] .quality=false ∧ fine (whole 3 1) fullTwo 1=none ∧
    (report (whole 3 2) fullTwo).finished=true ∧
    openGoods (whole 3 2) fullTwo=2 ∧ breach (whole 3 2) fullTwo [] .quality=true ∧
    fine (whole 3 2) fullTwo 1=none ∧ secured (whole 3 3) fullTwo supplies=true ∧
    fine (whole 3 3) fullTwo 3=some (deliveryBill 3) ∧ fine (whole 3 3) fullTwo 4=none ∧
    fine (whole 3 3) fullOne 3=some (deliveryBill 3) ∧
    fine (whole 3 3) (clean 9) 1=none ∧ secured (whole 3 3) (clean 9) supplies=false ∧
    openGoods (whole 6 1) fullTwo=1 ∧ secured (whole 6 1) fullTwo supplies=true ∧
    openGoods (whole 7 1) fullTwo=0 ∧ secured (whole 7 1) fullTwo supplies=false ∧
    breach (whole 7 1) fullTwo [] .quality=true ∧ fine (whole 7 1) fullTwo 3=some (deliveryBill 3) := by
  repeat' first | apply And.intro | rfl

theorem twoCuts :
    (∀ n, fine (whole 3 1) fullTwo n=none) ∧
    (∀ n, fine (whole 3 3) fullTwo n=some (deliveryBill n) ↔ 0<n ∧ n≤3) := by
  have r := continuity (whole 3 3) fullTwo episode supplies ⟨3,1⟩
    ((linked_iff ..).mp rfl) rfl rfl (by decide)
    (by simp [Permitted,episode]) ((scope_iff ..).mp rfl) ((scope_iff ..).mp rfl)
  refine ⟨r.2.2.2.1,?_⟩
  intro n
  have legal : FineDue (whole 3 3) fullTwo episode n ↔ 0<n ∧ n≤3 := by
    rw [← callable_iff]
    change (true && decide (0<n ∧ n≤3))=true ↔ _
    simp
  have atAct : ScopeAt (whole 3 3) supplies fullTwo.offer.act.time := (scope_iff ..).mp rfl
  rw [show fine (whole 3 3) fullTwo n=fineClaim (whole 3 3) fullTwo episode supplies n from rfl,
    r.2.2.2.2.2,legal]
  exact ⟨And.left,fun a => ⟨a,atAct,fun k eq => by
    change some 4=some k at eq
    cases eq
    change 0+n ≤ 4
    omega,rfl⟩⟩

theorem sameSale :
    openGoods standard two=4 ∧ accepted standard=7 ∧
    pay standard two 3=some (bill 3) ∧ fine standard two 3=some (deliveryBill 3) ∧
    fineClaim standard two episode priceCover 3=none ∧
    priceClaim standard two .untilFixed supplies 3=none ∧
    fine standard (clean 7) 1=none ∧ openGoods standard (clean 7)=2 := by
  repeat' first | apply And.intro | rfl

def moved (t : Moment) : Lot :=
  {clean 9 with offer:=⟨{packet 9 with time:=t},12,true⟩}
def record (l : Lot) := history (batch l ++ [transfer 2]) ⟨5,0⟩
def later := moved ⟨3,3⟩
def elsewhere := {clean 9 with offer:={(clean 9).offer with place:=13}}
def notTaken : Lot :=
  {fullOne with
    offer:={fullOne.offer with received:=false}
    units:=⟨9,none⟩ :: List.replicate 8 good
    choice:=none}

theorem otherModes :
    linked (record (clean 9)) (clean 9)=true ∧ linked (record later) later=true ∧
    observed (record (clean 9)) (clean 9) .late=false ∧
    observed (record later) later .quality=false ∧ observed (record later) later .late=true ∧
    receivedUnits later ⟨5,0⟩=9 ∧ openGoods (record later) later=0 ∧
    fine (record (clean 9)) (clean 9) 1=none ∧ fine (record later) later 3=some (deliveryBill 3) ∧
    breach (record elsewhere) elsewhere [] .place=true ∧
    fine (record elsewhere) elsewhere 3=some (deliveryBill 3) ∧
    admitted (record later) later=false ∧ admitted (record elsewhere) elsewhere=false ∧
    linked (record notTaken) notTaken=true ∧ observed (record notTaken) notTaken .quality=true ∧
    pending notTaken ⟨5,0⟩=0 ∧ receivedUnits notTaken ⟨5,0⟩=0 ∧
    openGoods (record notTaken) notTaken=9 ∧ fine (record notTaken) notTaken 1=none ∧
    pay (record notTaken) notTaken 1=none ∧ linked standard notTaken=false := by
  repeat' first | apply And.intro | rfl

def permission : Permission := ⟨item standard,.quality,⟨3,0⟩,⟨3,2⟩⟩
def excusing (p : Permission) := {episode with permissions:=[p]}
def restricted (ks : List Flaw) := {episode with clause:={episode.clause with causes:=ks}}
def test (e : Episode) (n : Nat) := fineClaim standard two e supplies n
def testClause (a : Clause) := test {episode with clause:=a} 1

theorem defences :
    assessed standard two episode=.yes ∧ secured standard two supplies=true ∧
    observed standard two .quality=true ∧ breach standard two [permission] .quality=false ∧
    test (excusing permission) 1=none ∧
    test (excusing {permission with last:=⟨3,1⟩}) 1=some (deliveryBill 1) ∧
    test (excusing {permission with debt:=cash standard}) 1=some (deliveryBill 1) ∧
    test (restricted [.late,.place]) 1=none ∧
    fineClaim (record later) later (restricted [.quality]) supplies 1=none ∧
    test {episode with proof:=.diligent} 1=none ∧
    assessed standard two {episode with proof:=.unresolved}=.unknown ∧
    test {episode with proof:=.unresolved} 1=none ∧
    testClause {episode.clause with form:=.oral}=none ∧
    testClause {episode.clause with starts:=⟨3,3⟩}=none ∧
    testClause {episode.clause with stops:=some ⟨3,2⟩}=none ∧
    testClause {episode.clause with debt:={item standard with source:=28}}=none ∧
    testClause {episode.clause with paidAt:=some (⟨4,9⟩,3)}=none ∧
    testClause {episode.clause with paidAt:=some (⟨5,1⟩,3)}=some (deliveryBill 1) ∧
    testClause {episode.clause with paidAt:=some (⟨3,1⟩,1)}=none := by
  repeat' first | apply And.intro | rfl

def under (i : Instrument) := fineClaim standard two episode {supplies with guaranty:=i} 1
theorem document :
    callable standard two episode 3=true ∧
    fineClaim standard two episode {supplies with spent:=1} 3=some (deliveryBill 3) ∧
    fineClaim standard two episode {supplies with spent:=2} 3=none ∧
    fineClaim standard two episode {supplies with spent:=2} 2=some (deliveryBill 2) ∧
    under {supplies.guaranty with activeOn:=fun d => decide (d≤5)}=some (deliveryBill 1) ∧
    under {supplies.guaranty with activeOn:=fun d => decide (d<5)}=none ∧
    under {supplies.guaranty with effectiveFrom:=4}=none ∧
    under {supplies.guaranty with scope:=.specified 7}=none ∧
    under {supplies.guaranty with id:=8}=none ∧
    under {supplies.guaranty with creditor:=4}=none ∧
    under {supplies.guaranty with debtor:=2}=none ∧
    under {supplies.guaranty with route:=.subsidiary}=none ∧
    under {supplies.guaranty with covers:=fun x => x==.principal}=none ∧
    under {supplies.guaranty with covers:=fun x => x==.penalty}=some (deliveryBill 1) ∧
    fineClaim standard two episode {supplies with signed:=⟨3,3⟩} 1=none ∧
    fineClaim standard two episode {supplies with words:=.document 12} 1=none := by
  repeat' first | apply And.intro | rfl



theorem falsification :
    linked standard {two with units:=List.replicate 6 good}=false ∧
    linked standard {one with units:=below 3 :: List.replicate 6 good}=false ∧
    linked standard {one with units:=⟨10,some ⟨⟨6,1⟩,1,10⟩⟩ :: List.replicate 6 good}=false ∧
    linked standard {one with units:=⟨9,some ⟨⟨6,1⟩,2,10⟩⟩ :: List.replicate 6 good}=false ∧
    linked standard {two with choice:=some {notice with byWhom:=1}}=false ∧
    linked standard {two with choice:=some {notice with act:=Alternative.Buyer.lower}}=false ∧
    linked standard {two with choice:=some {notice with byTime:=notice.reached}}=false ∧
    linked standard {two with offer:={two.offer with act:={packet 7 with uid:=94}}}=false ∧
    linked (checkAt 7 10 ⟨5,0⟩) two=false ∧ fine (checkAt 7 10 ⟨5,0⟩) two 1=none ∧
    linked (day 8 10) two=false ∧
    fine (day 8 10) two 1=none ∧ pay (day 8 10) two 1=none := by
  repeat' first | apply And.intro | rfl

def closing (r : Evidence) : Closing := ⟨⟨97,11,⟨4,3⟩,⟨0,8,92,r⟩⟩,[]⟩
def counted : Closing :=
  {closing .yes with awards:=[⟨95,11,⟨3,5⟩,⟨.penalty,8,1,0,3,3⟩⟩,
    ⟨96,11,⟨3,6⟩,⟨.damages,8,1,0,2,2⟩⟩]}
def discharged := {episode with clause:={episode.clause with paidAt:=some (⟨3,5⟩,3)}}
def decideBoth (l : Lot) (e : Episode) (x : Closing) (v : Accepted.View) :=
  joint (record l) l e supplies x v 3





theorem acceptance :
    item (whole 3 1)=item (record fullTwo) ∧ secured (whole 3 1) fullTwo supplies=true ∧
    fine (whole 3 1) fullTwo 3=none ∧
    decideBoth fullTwo episode (closing .no) .acceptance=
      [(⟨.remains,false,true,false,false⟩,some (deliveryBill 3))] ∧
    decideBoth fullTwo episode (closing .yes) .acceptance=
      [(⟨.ended,false,true,false,true⟩,some (deliveryBill 3))] ∧
    decideBoth fullTwo episode (closing .yes) .qualitySurvives=
      [(⟨.noConclusion,false,true,false,true⟩,some (deliveryBill 3))] ∧
    decideBoth fullTwo discharged counted .acceptance=[(⟨.ended,false,true,true,true⟩,none)] ∧
    decideBoth fullTwo discharged counted .qualitySurvives=[(⟨.remains,false,true,true,true⟩,none)] ∧
    decideBoth fullTwo episode counted .qualitySurvives=[] ∧
    decideBoth later episode (closing .yes) .acceptance=
      [(⟨.ended,true,false,false,true⟩,some (deliveryBill 3))] ∧
    decideBoth later episode (closing .no) .acceptance=
      [(⟨.remains,true,false,false,false⟩,some (deliveryBill 3))] ∧
    decideBoth later episode (closing .unknown) .acceptance=
      [(⟨.remains,true,false,false,false⟩,some (deliveryBill 3)),
       (⟨.ended,true,false,false,true⟩,some (deliveryBill 3))] := by
  repeat' first | apply And.intro | rfl




def reverseTerms : Sale.Terms := ⟨12,28,⟨2,0⟩,0,1,17,1,9,18,17⟩
def reverseAct : Item Delivery := ⟨94,12,⟨3,2⟩,⟨18,0,1,.thing 17,9⟩⟩
def reversed (t : Moment) : Input :=
  let page : Plea.Bargain.Text := ⟨1,reverseTerms,9,3,4,false⟩
  let book : Plea.Bargain.Record :=
    ⟨reverseTerms,⟨0,1,[],1,[⟨0,1⟩,⟨1,1⟩]⟩,[reverseAct],⟨8,9⟩⟩
  {sale:=⟨book,3,4,false,9,(0,page),(1,page)⟩,cut:=t}
def alternate (r : Nat) : Lot :=
  {fullTwo with
    offer:=⟨reverseAct,12,true⟩
    units:=⟨9,some ⟨⟨6,1⟩,0,10⟩⟩ :: ⟨r,none⟩ :: List.replicate 7 good
    choice:=some {notice with byWhom:=1,toWhom:=0}}
def otherBond := item (reversed ⟨5,0⟩)
def signedFine := {episode with clause:={episode.clause with debt:=otherBond}}
def otherCover : Cover :=
  ⟨{bank with id:=102,scope:=.specified 18},.document 12,[otherBond],[12],⟨1,1⟩,0⟩

theorem identicalParties :
    (cash standard).debtor=otherBond.debtor ∧ (cash standard).creditor=otherBond.creditor ∧
    priceCover.guaranty.surety=otherCover.guaranty.surety ∧
    secured (reversed ⟨3,1⟩) (alternate 10) otherCover=true ∧
    secured (reversed ⟨5,0⟩) (alternate 10) otherCover=true ∧
    fineClaim (reversed ⟨3,1⟩) (alternate 10) signedFine otherCover 3=none ∧
    fineClaim (reversed ⟨5,0⟩) (alternate 10) signedFine otherCover 3=
      some ⟨1,2,102,18,.money 1,3⟩ ∧
    fineClaim (reversed ⟨5,0⟩) (alternate 9) signedFine otherCover 3=
      some ⟨1,2,102,18,.money 1,3⟩ ∧
    openGoods (reversed ⟨6,1⟩) (alternate 10)=0 ∧
    openGoods (reversed ⟨6,1⟩) (alternate 9)=1 ∧
    fineClaim (reversed ⟨5,0⟩) (alternate 9) signedFine priceCover 1=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.SuretyQuality.Tests
