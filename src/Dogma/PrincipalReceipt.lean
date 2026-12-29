import Dogma.OptionalReading
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Optional
open Alternative

theorem omitPaid (r) (x : Text) (z t h) (d : Time.ReceivedMain x.terms z t h) :
    decision r x z t h≠some .demand := by
  intro p
  obtain ⟨_,_,c⟩ := (decision_iff ..).mp p
  have k := ((Time.reply_iff ..).mp c).2.2.2.2.2
  exact k.2.2.2.2.2.2.2 d

theorem paidAsPrincipal (r) (x : Text) (z : Pair) (t) (h : Time.History) (b : Tender) (e : h.tender=some b)
    (p : Qualifies (owes x.terms z.principal) b.offer)
    (u : x.terms.fromTime.through b.offer.time=true) (w : b.offer.time.through t=true)
    (q : Accepted x.terms (Time.asMain z) t b) :
    decision r x z t h≠some .demand :=
  omitPaid _ _ _ _ _ ⟨b,e,p,u,w,.inl q⟩

theorem paidInFact (r) (x : Text) (z : Pair) (t) (h : Time.History) (b : Tender) (e : h.tender=some b)
    (p : Qualifies (owes x.terms z.principal) b.offer)
    (u : x.terms.fromTime.through b.offer.time=true) (w : b.offer.time.through t=true)
    (q : Accepted x.terms (Time.asPaid z b) t b) :
    decision r x z t h≠some .demand :=
  omitPaid _ _ _ _ _ ⟨b,e,p,u,w,.inr q⟩

open Time in
theorem sameReport (r : Rule) (x : Text) (z : Pair) (t : Moment) (s : Step)
    (d l : Option Step) :
    decision r x z t ⟨some s,none,d,l,none⟩ =
    decision r x z t ⟨none,some s,d,l,none⟩ := by
  simp [decision,reply,tie,undecided,alreadyBlocked,compatible,identifiers,EventKeys.opt,
    claim,commenced,usable,principalBegun,startOf,settled,discrepancy,principalReceipt,
    Option.any,Option.all]

theorem startInTender (r) (x : Text) (z t h) (b : Tender) (k : h.tender=some b)
    (atStart : At x.terms z.principal x.terms.deadline x.terms.d x.terms.k b.start) :
    decision r x z t h ≠ some .demand := by
  intro claim
  have begun := (Time.starts_iff x.terms z h).mpr
    (.inr ⟨b.start,Time.fromTender h b k,atStart⟩)
  exact (Time.barred r x.terms z t h begun).1 ((decision_iff ..).mp claim).2.2

namespace Examples
def withPayment (b : Tender) := {Time.blank with tender:=some b}
def dayAt (p : Nat) (b : Tender) :=
  decision .deadline optional clause ⟨12,p⟩ (withPayment b)
def part (n : Nat) := {payment with offer:={payment.offer with what:={payment.offer.what with units:=n}}}

def later := {payment with start:=Time.start 8 4 sum}
def askAt (h : Time.History) := decision .literal optional clause ⟨9,1⟩ h
theorem sameStart :
    askAt {Time.blank with primary:=some payment.start} = some .noTitleHere ∧
    askAt (withPayment payment) = some .noTitleHere ∧
    askAt {withPayment payment with primary:=some payment.start} = some .inconsistent ∧
    askAt {Time.blank with reserve:=some payment.start} = some .noTitleHere ∧
    askAt (withPayment later) = some .demand ∧
    askAt (withPayment {payment with start:={payment.start with deal:=18}}) = some .demand ∧
    dayAt 2 payment=some .noTitleHere ∧ dayAt 4 {payment with acceptance:=none}=some .noTitleHere ∧
    dayAt 4 {payment with offer:={payment.offer with deal:=28}}=some .noTitleHere := by
  repeat' first | apply And.intro | rfl

theorem main :
    Time.claim .deadline terms clause time (withPayment payment)=false ∧
    decision .deadline optional clause time (withPayment payment)=some .noTitleHere ∧
    dayAt 2 later=some .demand ∧ dayAt 3 later=some .noTitleHere ∧
    dayAt 4 {later with offer:=(part 40).offer}=some .noTitleHere ∧ dayAt 4 {later with offer:=(part 0).offer}=some .demand ∧
    dayAt 4 {later with acceptance:=none}=some .demand ∧
    dayAt 4 {later with offer:={later.offer with deal:=28}}=some .demand ∧
    dayAt 4 {later with offer:={later.offer with what:={later.offer.what with recipient:=21}}}=some .demand ∧
    dayAt 4 {later with acceptance:=some ⟨4,17,⟨12,3⟩,⟨17,20,10,sum,some 8⟩⟩}=some .demand ∧
    dayAt 4 {later with offer:={later.offer with uid:=1}}=some .inconsistent ∧
    dayAt 4 actual=some .replacementDone ∧
    decision .deadline switched clause time (withPayment payment)=none := by
  repeat' first | apply And.intro | rfl
def acknowledgement (n : Nat) := {later with offer:=(part 40).offer, acceptance:=some ⟨4,17,⟨12,3⟩,⟨17,20,10,{sum with units:=n},some 3⟩⟩}

theorem receipts :
    dayAt 2 (acknowledgement 40)=some .demand ∧
    dayAt 3 (acknowledgement 40)=some .noTitleHere ∧
    dayAt 3 (acknowledgement 100)=some .noTitleHere ∧
    dayAt 3 (acknowledgement 39)=some .inconsistent ∧
    dayAt 3 (acknowledgement 41)=some .inconsistent ∧
    Time.recorded terms clause time (acknowledgement 39)=false ∧
    Time.recorded terms clause time (acknowledgement 41)=false ∧
    Time.claim .deadline terms clause time (withPayment (acknowledgement 41))=false := by
  repeat' first | apply And.intro | rfl

theorem oneAction (r : Time.Rule) :
    let v := if r=.literal then Time.Reply.demand else .noTitleHere
    decision r optional clause ⟨9,1⟩ {Time.blank with primary:=some actual.start}=some v ∧
    decision r optional clause ⟨9,1⟩ {Time.blank with reserve:=some actual.start}=some v := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem atSuit :
    let d := {Time.disputeAt 7 1 with primary:=some (Time.start 7 1),reserve:=none}
    Time.test .firstDemand d=.priorityOpen ∧ Time.test .litigation d=.priorityOpen ∧
    Time.test .litigation {d with reserve:=some {Time.start 6 4 with uid:=8}}=.noTitleHere ∧
    Time.test .litigation {d with primary:=some {Time.start 7 1 with deal:=18}}=.demand := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end Examples
end Dogma.Optional
