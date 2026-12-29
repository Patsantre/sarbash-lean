import Dogma.AgencyReleaseTests
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Redress.Release.Postings
open Agency.Ledger

theorem unchanged (v x a t r d)
    (ok : Trace.Admissible (allBefore (originals a) t)) :
    decision v x a t r d=(if parents a t && linked x (portion a t) then released r d x t (postings v (portion a t)) else .conflict) := by
  simp [decision,Trace.ordered_iff,ok]

theorem collision (v x a t r d) (e f)
    (i : e∈originals a) (j : f∈originals a)
    (p : e.time.through t=true) (q : f.time.through t=true) (ne : e≠f)
    (k : e.time=f.time ∨ e.uid=f.uid) : decision v x a t r d=.conflict := by
  have no : ¬Trace.Admissible (allBefore (originals a) t) :=
    fun h => ne (inTime _ _ h _ _ i j p q k)
  simp [decision,Trace.ordered_iff,no]

theorem beforeSale (c v ys a t r d)
    (ok : Trace.Admissible (allBefore (ys++originals a) t)) :
    Worth.Forwarded.assess c v ys a t r d=
      (if parents a t && Worth.Forwarded.documents c v (Exchange.Batch.seen ys t) (portion a t) t then
        Worth.review c (Worth.Forwarded.all v (Exchange.Batch.seen ys t) (portion a t)) t r d else none) := by
  simp [Worth.Forwarded.assess,Trace.ordered_iff,ok]

theorem saleCollision (c v ys a t r d) (e f)
    (i : e∈ys++originals a) (j : f∈ys++originals a)
    (p : e.time.through t=true) (q : f.time.through t=true) (ne : e≠f)
    (k : e.time=f.time ∨ e.uid=f.uid) : Worth.Forwarded.assess c v ys a t r d=none := by
  have no : ¬Trace.Admissible (allBefore (ys++originals a) t) :=
    fun h => ne (inTime _ _ h _ _ i j p q k)
  simp [Worth.Forwarded.assess,Trace.ordered_iff,no]

namespace PairTests
open Trials
open Dogma.Redress.Release.Postings.Tests
open Worth Worth.Tests
open Sign.Tests (pos)
def feeWire (id : Nat) : Pay := ⟨54,4,⟨19,1⟩,⟨id,67,3,.money 1,3⟩⟩
def two (n : Nat) (p:=Recipient.Capacity.none) : EvidenceBook :=
  let a := held (wire 1 15 11 3)
  let b := {held (wire 2 15 12 6) with time:=⟨15,n⟩}
  ⟨evidence (charge sample) [⟨a,[feeWire 1]⟩] p,
    evidence (loss sample) [⟨b,[{sent with time:=⟨19,2⟩}]⟩] p⟩

def extended (n : Nat) (p:=Recipient.Capacity.none) : EvidenceBook :=
  let a := held (fine 3 7)
  let b := {held (repay 6) with time:=pos n}
  let u := {{throughAgent with uid:=36} with what:={throughAgent.what with forKey:=17,units:=3}}
  ⟨evidence (charge paper) [⟨a,[u]⟩] p,
    evidence (loss paper) [⟨b,[{throughAgent with time:=pos 9}]⟩] p⟩

theorem twoClocks :
    ask (two 0)=.conflict ∧ ask (two 0 .valid)=.conflict ∧
    ask (two 0) .economic .joined=.conflict ∧
    ask (two 1)=.yes ∧ ask (two 1 .valid)=.yes ∧
    ask (two 1) .both .distinct sample ⟨19,1⟩=.no ∧
    ask (two 1) .both .distinct sample ⟨19,2⟩=.yes ∧
    ask (two 1 .valid) .both .distinct sample ⟨15,1⟩=.yes ∧
    ask (two 0) .both .distinct sample ⟨14,8⟩=.no ∧
    resultOf (extended 7)=none ∧ resultOf (extended 7 .valid)=none ∧
    resultOf (extended 6)=Postings.Tests.after ∧ resultOf (extended 6 .valid)=Postings.Tests.after ∧
    resultOf (extended 6) .both .distinct prior (pos 8)=some (0,(0,6),[(false,true)]) ∧
    resultOf (extended 2)=none ∧ resultOf (extended 2 .valid)=none := by
  repeat' first | apply And.intro | rfl
end PairTests
end Dogma.Redress.Release.Postings
