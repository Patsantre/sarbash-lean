import Dogma.MercyEventCourt
import Dogma.ForfeitFineTests


set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
namespace Dogma.MercyEvent.Tests
open Forfeit.Court Forfeit.Law.File.Fine
open Forfeit.Writing.Trials (office)
open Redress.Fault.Trials (day no)

def draft (n : Nat) := {office with tariff:=⟨n,0,none⟩}
def fine (n : Nat) : Bench.Claim :=
  let x := Forfeit.Law.File.Fine.Tests.sheet (draft n)
  ⟨{x with asOf:=day 10,papers:={x.papers with active:=day 1}},
    33,90,day 9,x.calendar.debt,day 4,n,.contract⟩
def h : History := ⟨fine 100,[]⟩
def fee100 := Bench.Compensate.charge (fine 100) 100
def notice : Book.PartialNotice :=
  ⟨fee100,30,⟨⟨41,4,day 6,⟨90,3,2,false⟩⟩,some (day 7),day 8,[]⟩⟩
def objection (d : Nat) : Item Forgiveness.Rejection := ⟨42,4,day d,⟨41,2,3⟩⟩
def opposed := {notice with paper:={notice.paper with mailed:=[objection 8]}}
def pact : Mercy.Pact := ⟨41,4,90,3,2,true,true,day 6,30,⟨false,true,false⟩,true⟩
def early := {pact with signed:=day 3}
def refused := {pact with debtorYes:=false}

theorem B1048_letter :
    unanimous (fine 100).page=some (.owed 100) ∧
    Book.release fee100 (fine 100).missed 30 notice (day 9)=some 70 ∧
    Book.release fee100 (day 6) 30 notice (day 9)=none ∧
    Book.release fee100 (day 4) 30 notice (day 8)=none ∧
    Forgiveness.review {fee100 with units:=30} notice.paper (day 8)=some (.pending (day 7)) ∧
    Book.release fee100 (day 4) 30 opposed (day 9)=none ∧
    Forgiveness.review {fee100 with units:=30} opposed.paper (day 9)=some .objected ∧
    Book.release fee100 (day 4) 31 notice (day 9)=none ∧
    Book.release {fee100 with creditor:=4} (day 4) 30 notice (day 9)=none := by
  repeat' first | apply And.intro | rfl

theorem B1048_pact :
    Mercy.amount .contract pact fee100 (day 9) []=30 ∧
    Mercy.amount .contract refused fee100 (day 9) []=0 ∧
    Mercy.amount .contract early fee100 (day 9) []=30 ∧
    Mercy.amount .contract {pact with byCreditor:=2} fee100 (day 9) []=0 := by
  repeat' first | apply And.intro | rfl

def offer : Proposal := ⟨41,90,day 6,draft 70,.total⟩
def amendment := {offer with signed:=day 3}
def remainder := {offer with meaning:=.rest}
def pay (n : Nat) : Item Delivery := ⟨38,4,day 5,⟨90,2,3,.money 1,n⟩⟩
def cash : History := {h with payments:=[pay 25]}

theorem stages :
    evaluate h (.amount amendment)=some ⟨.advance (day 3),70,0,0,0,70⟩ ∧
    evaluate h (.amount offer)=some ⟨.total (day 6),100,0,30,0,70⟩ ∧
    evaluate h (.express pact [])=some ⟨.pact (day 6),100,0,0,30,70⟩ ∧
    evaluate h (.notice notice)=some ⟨.silent (day 7),100,0,0,30,70⟩ ∧
    evaluate h (.express early [])=none ∧
    evaluate h (.express {pact with signed:=day 4} [])=none ∧
    evaluate h (.amount {offer with signed:=day 4})=none ∧
    evaluate h (.express {pact with signed:=⟨4,1⟩} [])=some ⟨.pact ⟨4,1⟩,100,0,0,30,70⟩ := by
  repeat' first | apply And.intro | rfl

theorem cash25 :
    evaluate cash (.amount amendment)=some ⟨.advance (day 3),70,25,0,0,45⟩ ∧
    evaluate cash (.amount offer)=some ⟨.total (day 6),100,25,30,0,45⟩ ∧
    evaluate cash (.amount remainder)=some ⟨.rest (day 6),100,25,5,0,70⟩ ∧
    evaluate cash (.express pact [])=some ⟨.pact (day 6),100,25,0,30,45⟩ ∧
    evaluate cash (.notice notice)=some ⟨.silent (day 7),100,25,0,30,45⟩ ∧
    evaluate cash (.express refused [])=some ⟨.refused (day 6),100,25,0,0,75⟩ ∧
    evaluate cash (.notice opposed)=some ⟨.opposed,100,25,0,0,75⟩ := by
  repeat' first | apply And.intro | rfl

def asAt (d : Nat) : History :=
  {cash with claim:={cash.claim with page:={cash.claim.page with asOf:=day d}}}

def late := {opposed with paper:={opposed.paper with mailed:=[objection 9]}}
def harm : Mercy.Interest := ⟨3,12,41,true,true⟩
def harmful : Book.PartialNotice :=
  let m := notice.paper.message
  {notice with paper:={notice.paper with message:={m with what:={m.what with harmsRights:=true}}}}

theorem oneFact :
    evaluate (asAt 8) (.express pact [])=some ⟨.pact (day 6),100,25,0,30,45⟩ ∧
    evaluate (asAt 8) (.notice notice)=some ⟨.pending (day 7),100,25,0,0,75⟩ ∧
    evaluate (asAt 8) (.notice opposed)=some ⟨.opposed,100,25,0,0,75⟩ ∧
    evaluate cash (.notice late)=some ⟨.silent (day 7),100,25,0,30,45⟩ ∧
    evaluate cash (.notice {notice with paper:={notice.paper with delivery:=none}})=
      some ⟨.undelivered,100,25,0,0,75⟩ ∧
    evaluate cash (.notice harmful)=some ⟨.harmed,100,25,0,0,75⟩ ∧
    evaluate cash (.express pact [harm])=none ∧
    evaluate cash (.express {pact with remission:=5} [])=some ⟨.pact (day 6),100,25,0,5,70⟩ ∧
    evaluate cash (.express {pact with remission:=74} [])=some ⟨.pact (day 6),100,25,0,74,1⟩ ∧
    evaluate cash (.express {pact with remission:=75} [])=none ∧
    evaluate cash (.notice {notice with amount:=76})=none := by
  repeat' first | apply And.intro | rfl

def post (e : Item Delivery) : History := {cash with payments:=[e]}
def p25 := pay 25
def wrong : History := post {p25 with what:={p25.what with forKey:=7}}
def twice : History := {cash with payments:=[p25,p25]}
def namedAt (d : Nat) : History :=
  let x := cash.claim.page
  {cash with claim:={cash.claim with page:={x with papers:={x.papers with active:=day d}}}}

theorem reject :
    evaluate wrong (.express pact [])=none ∧
    evaluate twice (.express pact [])=none ∧
    evaluate (post {p25 with time:=day 4}) (.notice notice)=none ∧
    evaluate (post {p25 with time:=day 6}) (.express pact [])=none ∧
    evaluate (post {p25 with uid:=41}) (.express pact [])=none ∧
    evaluate (namedAt 4) (.express pact [])=none ∧
    evaluate (namedAt 5) (.express pact [])=none ∧
    evaluate {h with claim:={h.claim with missed:=day 2}} (.express early [])=none ∧
    evaluate {h with claim:={h.claim with original:=70}} (.express pact [])=none ∧
    evaluate {h with claim:={h.claim with origin:=.statute}} (.express pact [])=none ∧
    evaluate h (.express {pact with byCreditor:=2} [])=none ∧
    evaluate h (.express {pact with key:=7} [])=none ∧
    evaluate h (.amount {offer with penalty:=7})=none ∧
    evaluate h (.notice {notice with title:={fee100 with units:=70}})=none := by
  repeat' first | apply And.intro | rfl

def statute (v : Forfeit.Writing.Reading) : History :=
  let c := cash.claim
  let law : Forfeit.Law.Statute := ⟨c.principal,.delay,⟨100,0,none⟩,.yes⟩
  let papers := {c.page.papers with law:=some law,draft:=none}
  {cash with claim:={c with page:={c.page with papers:=papers,view:=v},origin:=.statute}}

theorem floor :
    evaluate (statute .author) (.amount amendment)=some ⟨.advance (day 3),100,25,0,0,75⟩ ∧
    evaluate (statute .citation) (.amount amendment)=none ∧
    evaluate (statute .author) (.express pact [])=some ⟨.pact (day 6),100,25,0,30,45⟩ ∧
    evaluate (statute .citation) (.express pact [])=some ⟨.pact (day 6),100,25,0,30,45⟩ := by
  repeat' first | apply And.intro | rfl

def disputed := Event.express refused []
def rejected := Event.notice opposed
def declined := Event.amount {offer with offer:={offer.offer with debtor:=⟨2,false⟩}}
def motion : Motion := ⟨33,90,2,true,⟨9,1⟩⟩
def proved : Redress.Fault.Finding := ⟨day 9,.yes⟩
def record : Proofs := ⟨⟨33,90,2,3⟩,day 10,[motion],proved,proved,proved,false⟩
def noMotion := {record with requests:=[]}
def ordinary : History :=
  let c := cash.claim
  let i := c.page.incident
  let f := i.file
  let k := {f with facts:={f.facts with businessPerson:=false,inBusiness:=false},review:=⟨no,no⟩}
  {cash with claim:={c with page:={c.page with incident:={i with file:=k}}}}

theorem disagreement :
    collect cash declined=some 75 ∧ collect cash rejected=some 75 ∧
    collect cash disputed=some 75 ∧ collect cash (.express pact [])=none ∧
    collect cash (.notice late)=none ∧ collect (asAt 8) (.notice notice)=none ∧
    suit cash rejected record=some 75 ∧
    suit {cash with claim:={cash.claim with filed:=day 8}} rejected record=none ∧
    suit cash disputed {record with about:={record.about with penalty:=91}}=none ∧
    suit cash disputed {record with heard:=day 9}=none := by
  repeat' first | apply And.intro | rfl

theorem discretion :
    authority cash disputed noMotion=some false ∧ authority cash disputed record=some true ∧
    authority cash disputed {record with obvious:=⟨day 9,.unknown⟩}=some false ∧
    authority cash disputed {record with obvious:=⟨day 4,.yes⟩}=some false ∧
    authority cash disputed {record with requests:=[{motion with sender:=3}]}=some false ∧
    authority cash disputed {record with requests:=[{motion with filed:=day 8}]}=some false ∧
    authority cash disputed {record with extraordinary:=⟨day 9,.no⟩}=some false ∧
    authority cash disputed {record with danger:=⟨day 9,.no⟩}=some false ∧
    authority (statute .author) disputed {record with danger:=⟨day 9,.no⟩}=some true ∧
    authority ordinary disputed noMotion=some true ∧
    authority ordinary disputed {noMotion with obvious:=⟨day 9,.unknown⟩}=some false ∧
    permits .preserve cash disputed noMotion 75=true ∧
    permits .preserve cash disputed noMotion 70=false ∧
    permits .preserve cash disputed record 75=true ∧
    permits .preserve cash disputed record 70=true ∧
    permits .preserve cash disputed record 76=false ∧
    permits .preserve cash disputed record 0=false ∧
    permits .allowZero cash disputed record 0=true := by
  repeat' first | apply And.intro | rfl

def atReceipt : Redress.Fault.Finding := ⟨day 5,.yes⟩
def absent := {record with obvious:=⟨day 9,.unknown⟩}
def earlyNotice := {notice with paper:={notice.paper with message:={notice.paper.message with time:=day 3}}}

theorem context :
    illustration cash (.express pact []) atReceipt=some ⟨.pact (day 6),100,25,0,30,45⟩ ∧
    illustration cash (.express pact []) proved=none ∧
    evaluate cash (.express pact [])=some ⟨.pact (day 6),100,25,0,30,45⟩ ∧
    illustration cash disputed atReceipt=some ⟨.refused (day 6),100,25,0,0,75⟩ ∧
    suit cash disputed absent=some 75 ∧ authority cash disputed absent=some false ∧
    illustration h (.amount amendment) atReceipt=none := by
  repeat' first | apply And.intro | rfl

theorem challenge :
    evaluate h (.notice earlyNotice)=none ∧
    evaluate cash (.amount {amendment with id:=38})=none ∧
    evaluate cash (.amount {offer with offer:={offer.offer with separate:=false}})=none ∧
    evaluate cash (.amount {offer with offer:={offer.offer with other:=false}})=none ∧
    evaluate cash (.express {pact with creditorYes:=false} [])=none ∧
    evaluate cash (.express {pact with effectiveForm:=false} [])=none ∧
    evaluate cash (.express {pact with signed:=day 11} [])=none ∧
    evaluate (post (pay 30)) (.amount remainder)=none ∧
    evaluate (post (pay 70)) (.amount offer)=none ∧
    evaluate (post (pay 70)) (.express pact [])=none := by
  repeat' first | apply And.intro | rfl


theorem witness :
    evaluate cash (.amount offer)=some ⟨.total (day 6),100,25,30,0,45⟩ ∧
    evaluate cash (.express pact [])=some ⟨.pact (day 6),100,25,0,30,45⟩ ∧
    evaluate cash (.amount remainder)=some ⟨.rest (day 6),100,25,5,0,70⟩ :=
  comparison cash offer pact [] ((valid_iff _).mp rfl) ((addressed_iff ..).mp rfl) rfl
    ((Mercy.agreement ..).mp rfl) rfl rfl rfl ((prior_iff ..).mp rfl) rfl (by decide) (by decide)

end Dogma.MercyEvent.Tests
