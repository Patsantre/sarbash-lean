import Dogma.PriorityLaw
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 18000
namespace Dogma.Secondary.Public
open Life Life.Ledger Revision Integrated Mixed
open PlanCheck.Tests

def paidPair (sub : Bool) (amount := 70) :=
  Integrated.Tests.recorded
    (input 100 [security 50 sub,pay 3 2 60,pay 4 4 amount] [] (doc none ready))
    [⟨4,(.suretyRight : Path).pool,.suretyRight⟩]

def share (s : Integrated.Request) (j : Nat) (v : Integrated.Policy := {}) :=
  (Integrated.evaluate s v).toOption.map fun z =>
    (z.answer.principal.book.remaining,z.answer.principal.book.excess,
     z.answer.review j .suretyRight,z.answer.review j .repeatRegress)

theorem actual :
    share (paidPair false) 4 = some (0,30,.title ⟨4,.suretyRight,4,2,40,0⟩ (.payable 40),.gap .outsideScope) ∧
    share (paidPair true) 4 = some (0,30,.title ⟨4,.suretyRight,4,2,40,0⟩ (.payable 40),.gap .outsideScope) ∧
    (Integrated.evaluate (paidPair false)).toOption.map (fun z => z.answer.review 4 .refund) =
      some (.alternative ⟨4,.refund,4,1,30,0⟩) := by
  repeat' first | apply And.intro | rfl

def bothPaid (support : Bool) :=
  let i := input 1 [sec 1,pay 3 4 2,pay 4 2 1 4,pay 5 1 1 4]
    [⟨4,3,.suretyRight⟩,⟨5,3,.refund⟩] (doc none {ready with surety:=some support})
  Integrated.Tests.recorded {i with story:={i.story with rules:={i.story.rules with breachD:=some 1}}}
    [⟨3,(.suretyRight : Path).pool,.suretyRight⟩]

def mixedReview (support : Bool) (p : Integrated.Policy := {}) :=
  (Integrated.evaluate (bothPaid support) p).toOption.map fun z =>
    (z.hasPlan,z.answer.review 3 .suretyRight,z.answer.review 3 .refund,(z.answer.accounts 3).paid)

theorem whole :
    mixedReview false = some (false,.conditional ⟨3,.suretyRight,4,2,1,1⟩ .excluded,
      .title ⟨3,.refund,4,1,1,1⟩ .satisfied,1) ∧
    mixedReview false Integrated.strict = none ∧
    mixedReview true Integrated.strict = some (true,.title ⟨3,.suretyRight,4,2,1,1⟩ .satisfied,
      .title ⟨3,.refund,4,1,1,1⟩ .satisfied,1) := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Public
