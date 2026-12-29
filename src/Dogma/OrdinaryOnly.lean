import Dogma.TenderLedger



set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

namespace Dogma.ForeignOffset
open Life Life.Ledger Mixed Revision

def main (q : Integrated.Request) := principalInput q.input.story

theorem ordinary_only {q : Integrated.Request} {z : Integrated.Report}
    {p : Integrated.Policy} (ok : Integrated.evaluate q p = .ok z)
    (xs ys : List Event) (e : Event) (w n : Nat)
    (cut : Life.visible (main q).raw = xs ++ e :: ys)
    (fact : e.fact = .offsetApplied w n) :
    (Model.debt ⟨(main q).raw.terms,e.day,xs⟩ (main q).rules).debtor w = some true ∧
    ∃ s, q.input.offsets.papers.read e = some s ∧
      (s.byWhom = (main q).raw.terms.creditor ∨ s.byWhom = w) ∧
      (q.input.offsets.papers.titles s.title).holder = w ∧ s.reciprocal = some true := by
  have r := (DerivedReturn.graph.mp (Integrated.graph.mp ok).1.ledger).run
  have a := Revision.accepted r
  have m := B.offset_at a.1 cut fact
  obtain ⟨s,h⟩ := Notice.documented a.2.1 xs e ys w n cut fact
  refine ⟨m.2.2.1,s,h.paper,?_,h.holder,h.reciprocal⟩
  rcases h.mode with ⟨_,k⟩|⟨_,k⟩
  · exact .inl k
  · exact .inr k

theorem signer_impossible {q : Integrated.Request} {z : Integrated.Report}
    {p : Integrated.Policy} (xs ys : List Event) (e : Event) (w n : Nat)
    (cut : Life.visible (main q).raw = xs ++ e :: ys)
    (fact : e.fact = .offsetApplied w n)
    (s : B.Statement) (read : q.input.offsets.papers.read e = some s)
    (other : s.byWhom ≠ w) (notK : s.byWhom ≠ (main q).raw.terms.creditor) :
    Integrated.evaluate q p ≠ .ok z := by
  intro ok
  obtain ⟨_,b,h,g,_⟩ := ordinary_only ok xs ys e w n cut fact
  cases Option.some.inj (h.symm.trans read)
  exact other (g.resolve_left notK)

end Dogma.ForeignOffset

namespace Dogma.ForeignOffset.Probe
open Life Life.Ledger Mixed Revision

def terms : Terms := ⟨7,20,10,40,50,100,true⟩
def posted (w n : Nat) : Event := ⟨2,7,10,2,.offsetApplied w n⟩
def request (w byWhom owner : Nat) (reciprocal : Bool) : Integrated.Request :=
  let active : B.Title := ⟨owner,60,⟨10,0⟩⟩
  let sent : B.Statement :=
    ⟨9,byWhom,60,some ⟨10,1⟩,⟨10,1⟩,some reciprocal,some true,some true,some true,some true⟩
  let folder : Notice.File :=
    {titles:=fun k => if k == 9 then some active else none
     statements:=fun k => if k == 17 then some sent else none
     ref:=fun j => if j == 2 then some 17 else none}
  let rules := {Dogma.FullThird.Probe.controlRules with offsetBy:=.counterparty}
  let input : Input :=
    ⟨⟨⟨terms,10,[⟨1,7,1,1,.opened⟩,posted w 60]⟩,some 10,rules⟩,{},folder⟩
  Integrated.Tests.recorded input
def check (w byWhom owner : Nat) (reciprocal : Bool) :=
  (Integrated.evaluate (request w byWhom owner reciprocal) Integrated.strict).map
    fun z => (z.answer.principal.book.offset,z.answer.principal.book.remaining)


theorem comparison :
    check 10 10 10 true = .ok (60,40) ∧
    check 10 30 30 false = .error (.history (.primary (.offset (.rejected 2 .signer)))) ∧
    check 30 30 30 false = .error (.history (.primary (.original (.chronology
      (.atEvent 1 (posted 30 60) (.wrongPerson .against 30)))))) := by
  repeat' first | apply And.intro | rfl
end Dogma.ForeignOffset.Probe
