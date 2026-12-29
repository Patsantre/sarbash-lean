import Dogma.Foundations
import Dogma.Possession



set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2300000
namespace Dogma.FullThird
open Actor Foreign Revision

def asCash (r : Frame) : Item Foundations.Remittance :=
  ⟨r.proposal.uid,r.principal.key,r.proposal.time,
    ⟨r.proposal.what.giver,r.proposal.what.recipient,r.principal.debtor,r.proposal.what.units⟩⟩

def linked (r : Frame) (a : Life.Terms) :=
  r.remote && r.same && Foreign.money r.principal.object &&
  r.principal.key == a.debt && r.principal.debtor == a.original &&
  r.principal.creditor == a.creditor && r.principal.units == a.principal

def Linked (r : Frame) (a : Life.Terms) :=
  Outsider r ∧ Same r ∧ (∃ k, r.principal.object = .money k) ∧
  r.principal.key = a.debt ∧ r.principal.debtor = a.original ∧
  r.principal.creditor = a.creditor ∧ r.principal.units = a.principal

theorem linked_iff (r : Frame) (a : Life.Terms) : linked r a = true ↔ Linked r a := by
  simp [linked,Linked,remote_iff,same_iff,money_iff,and_assoc]

def checkReceipt (r : Frame) (q : Integrated.Request) (p : Integrated.Policy) :=
  (Foundations.contents q p).map fun xs =>
    linked r q.input.story.raw.terms && xs.any (· == asCash r)

theorem receipt_iff (r : Frame) (q : Integrated.Request) (p : Integrated.Policy) :
    checkReceipt r q p = .ok true ↔ Linked r q.input.story.raw.terms ∧
      ∃ z, Integrated.Recorded q z ∧ z.passes p = true ∧
        Foundations.toLedger (asCash r) ∈ z.history := by
  rw [← Foundations.delivered_iff]
  unfold checkReceipt
  cases Foundations.contents q p <;>
    simp [Except.map,Bool.and_eq_true,linked_iff,List.any_eq_true]



def shown (r : Frame) (q : Integrated.Request) (got surety : Bool)
    (p : Integrated.Policy) :=
  (checkReceipt r q p).map fun confirmed =>
    let ref := q.base.facts.grounds r.proposal.uid
    confirmed && got && surety && r.proposal.what.giver == q.input.story.raw.terms.surety &&
      ref.any (fun g => g.data.surety == some true &&
        decide (g.day ≤ q.input.story.raw.asOf))

theorem with_support (r : Frame) (q : Integrated.Request) (got surety : Bool)
    (p : Integrated.Policy) :
    shown r q got surety p = .ok true ↔
    checkReceipt r q p = .ok true ∧ got = true ∧ surety = true ∧
    r.proposal.what.giver = q.input.story.raw.terms.surety ∧
    ∃ g, q.base.facts.grounds r.proposal.uid = some g ∧
     g.data.surety = some true ∧ g.day ≤ q.input.story.raw.asOf := by
  unfold shown
  cases checkReceipt r q p <;> cases q.base.facts.grounds r.proposal.uid <;>
    simp [Except.map,Option.any,and_assoc]

end Dogma.FullThird


namespace Dogma.FullThird.Probe
open Life Life.Ledger Mixed Revision
def controlRules : Life.Model.Rules :=
  ⟨.establishedUnlessDeclined,.residual,.contextual,.unresolved,false,
    ⟨.byPerson,.dispatch,.receipt,.receipt,.isolated⟩,some 1,none,.ownExpense,.unverified,none,[]⟩
def mixed : Input :=
  let ev := fun (id day : Nat) (f : Fact) => Event.mk id 17 day id f
  let xs := [ev 1 1 .opened,ev 2 1 (.security 2 10 true),ev 3 1 (.demand 2 6),
    ev 4 1 (.demandReceived 3),ev 5 1 (.replySent 3 true),ev 6 1 (.replyReceived 5),
    ev 7 2 (.paid 2 1 2 2),ev 8 3 (.paid 2 1 2 1),ev 9 3 (.remedies 3 0 0 false),
    ev 10 4 (.paid 4 1 2 1)]
  let docs : E.Facts :=
    ⟨fun j => if j = 10 then some ⟨4,10,{surety := some true}⟩ else none,
     fun j q => if j = 10 ∧ q = .suretyRight then some ⟨5,1,⟨some 5,some true⟩⟩ else none⟩
  ⟨⟨⟨⟨17,1,2,3,4,10,true⟩,5,xs⟩,some 5,controlRules⟩,{facts := docs},{}⟩
def record := Integrated.Tests.recorded mixed
def totals (p : Integrated.Policy) := (Integrated.evaluate record p).map fun z =>
  (z.answer.principal.book.remaining,z.answer.principal.book.offset,
    z.answer.principal.spent,z.answer.review 10 .suretyRight)

def f : Actor.Frame :=
  ⟨⟨17,17,1,.agreement,2,1,.doAct,.money 1,10⟩,
   ⟨10,17,⟨4,10⟩,⟨17,4,1,.money 1,1⟩⟩,[],[]⟩

def otherPayer := {f with proposal:={f.proposal with what:={f.proposal.what with giver:=3}}}
def otherDebt := {f with principal:={f.principal with key:=18}, proposal:={f.proposal with what:={f.proposal.what with forKey:=18}}}
def later := {f with proposal:={f.proposal with time:=⟨4,11⟩}}

theorem tenth :
    totals Integrated.strict = .ok (6,0,1,.alternative ⟨10,.suretyRight,4,2,1,0⟩) ∧
    totals Integrated.journal = totals Integrated.strict ∧
    shown f record true true Integrated.strict = .ok true ∧
    shown otherPayer record true true Integrated.strict = .ok false ∧
    shown otherDebt record true true Integrated.strict = .ok false ∧
    shown f record false true Integrated.strict = .ok false ∧
    shown f record true false Integrated.strict = .ok false ∧
    shown later record true true Integrated.strict = .ok false := by
  repeat' first | apply And.intro | rfl
end Dogma.FullThird.Probe
