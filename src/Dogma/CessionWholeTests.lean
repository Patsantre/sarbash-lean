import Dogma.CessionEntirePayment
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Bank.Whole

theorem beforeNotice (x i p t a v b z)
    (ok : review x i p t a v b=some z) (old : p.number=x.former)
    (dates : Mail.sequenceOK b x.m p.booked=true)
    (silent : Mail.seen b p.booked x.m=false) :
    ∃ r, z.options=some r ∧ r.effective=p.amount ∧ r.unapplied=0 ∧
      ∀ u w, represents r u w ↔ u≤z.before.prior.b.units ∧
        w≤z.before.acquired.b.units ∧ u+w=p.amount := by
  obtain ⟨s,q,d,h,_,rfl⟩ := (review_iff ..).mp ok
  have room := (parts _ _ _ d).1
  have both := (risk x p b).mpr (And.intro dates (And.intro (by rw [old]; exact ((place_iff ..).mp d).2.2.1 : p.number ≠ x.current)
    (by simp [silent] : ¬ Mail.seen b p.booked x.m=true)))
  have cost : p.amount≤x.r.b.units := by
    simp only [wholePosting,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,and_assoc] at h
    obtain ⟨_,_,_,_,_,_,k,_,_,_,_,_,_,_,_u,_⟩ := h
    omega
  let f : Rooms := ⟨s.prior.b.units,s.acquired.b.units⟩
  refine ⟨range f p.amount,by simp [calculate,both,rooms,f],?_,?_,?_⟩
  · simp only [range,f]; omega
  · simp only [range,f]; omega
  · intro u w
    rw [Whole.exact]
    simp only [admissible,f,calculate]
    omega

theorem actualRecipient (x i p t a v b number) :
    (review x {i with number:=number} p t a v b).map
      (fun z => (z.recipient,z.options,z.expense)) =
    (review x i p t a v b).map (fun z => (z.recipient,z.options,z.expense)) := by
  have ok : wholePosting x {i with number:=number} p t=wholePosting x i p t := rfl
  cases k : place x t <;> cases l : wholePosting x i p t <;>
    cases q : owner x p.number <;> simp [review,k,ok,l,q,calculate]

namespace Trials
open Cession.Trials Mail.Trials Bank.Tests
def sent (pos : Nat) := letter m 3 9 pos
def run (n : Nat) (ls : List Mail.Letter) (number := 110) (ps : List Mail.Paper := [])
    (c := tariff) (p := booking) :=
  review share {remit with amount:=n} {p with amount:=n,number:=number} endDay c .paragraph
    (inbox ls .writing ps)
def rangeAt (n : Nat) (ls : List Mail.Letter) (number := 110) :=
  (run n ls number).bind Report.options
def details (ls : List Mail.Letter) (ps : List Mail.Paper) :=
  (run 100 ls 110 ps).map fun z =>
    (z.intended,z.recipient,z.waitForProof,z.scope,z.options.map Range.effective,z.expense.map Cost.Balance.openSum)

theorem total :
    rangeAt 100 []=some ⟨100,60,60,0⟩ ∧
    rangeAt 100 [sent 3]=some ⟨100,60,60,0⟩ ∧
    rangeAt 100 [sent 1]=some ⟨60,60,60,40⟩ ∧
    rangeAt 100 [sent 2]=none ∧
    (run 100 [sent 2]).map Report.scope=some .timingOpen ∧
    rangeAt 100 [sent 2,sent 1]=some ⟨60,60,60,40⟩ ∧
    rangeAt 100 [{sent 1 with addressed:=9}]=some ⟨100,60,60,0⟩ ∧
    rangeAt 100 [oral]=some ⟨100,60,60,0⟩ ∧
    rangeAt 100 [] 120=some ⟨40,0,0,60⟩ ∧
    rangeAt 100 [sent 2] 120=some ⟨40,0,0,60⟩ ∧
    rangeAt 70 []=some ⟨70,30,60,0⟩ ∧ rangeAt 40 []=some ⟨40,0,40,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem feeSeparate :
    details [] []=some (some 6,3,false,.eitherPart,some 100,some 2) ∧
    details [sentByNew] []=some (some 6,3,true,.retained,some 60,some 2) ∧
    details [sentByNew] [proven]=some (some 6,3,false,.retained,some 60,some 2) ∧
    details [sent 2] []=some (some 6,3,false,.timingOpen,none,some 2) ∧
    ((run 70 [] 110 [] {tariff with posting:=53}).map
      (fun z => (z.options,z.expense)))=some (some ⟨70,30,60,0⟩,none) ∧
    ((run 70 [] 110 [] {tariff with customer:=9}).bind Report.expense)=none ∧
    ((run 70 [] 110 [] {tariff with move:=u}).bind Report.expense)=none ∧
    run 100 [] 111=none ∧ run 101 []=none ∧
    run 100 [] 110 [] tariff {booking with unit:=2}=none ∧
    run 100 [] 110 [] tariff {booking with id:=51}=none ∧
    run 100 [] 110 [] tariff {booking with received:=false}=none ∧
    run 100 [] 110 [] tariff {booking with fromParty:=3}=none := by
  repeat' first | apply And.intro | rfl

def reverseTime := {sent 1 with sent:=⟨9,2⟩}
theorem impossible :
    rangeAt 100 [reverseTime]=none ∧
    (run 100 [reverseTime]).map (fun z => (z.recipient,z.scope))=some (3,.timingOpen) ∧
    rangeAt 100 [sent 1]=some ⟨60,60,60,40⟩ ∧
    rangeAt 100 [{reverseTime with about:=u}]=some ⟨100,60,60,0⟩ ∧
    (examine share remit Bank.Tests.former endDay tariff .paragraph (inbox [reverseTime])).map
      (fun z => (z.postedTo,z.statement))=some (3,none) := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Cession.Bank.Whole
