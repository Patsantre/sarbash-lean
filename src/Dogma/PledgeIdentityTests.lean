import Dogma.PledgeOutsideTests
set_option autoImplicit false
set_option maxHeartbeats 11200000
set_option maxRecDepth 15000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

theorem relevant (w l i r v a xs z)
    (ok : byOffer w l i r v a xs=some z)
    (dated : a ≠ .face)
    (used : z.net=.independent ∨ (∃ rows, z.net=.quoted rows) ∨
      (∃ x p q, z.net=.alternatives x p q)) :
    Attached i w := by
  by_cases k : Attached i w
  · exact k
  have h := outside _ _ _ _ _ _ _ _ ok dated k
  rcases h with h|⟨_,h⟩|h|h <;> simp [h] at used

namespace Check
open Trial
def alter (t : Moment) (k : Option Key) (p : Person) (s : Moment) (q := 5) :=
  let i := caseAt q 6 t
  let f := i.file.payment
  let l := {i.old.lien with provider:=p}
  {i with
    facts:={i.facts with grantor:=p,owner:=p,since:=s},
    old:={i.old with lien:=l}, now:={i.now with lien:=l},
    file:={i.file with payment:={f with primary:={f.primary with terms:={f.primary.terms with security:=k}}}}}

def view (w : From) (i : Input) (a := On.beforeRefusal) :=
  (decide (Attached i w), (basis w Lost.law i).isSome,
    (byOffer w Lost.law i (.death heirs) .atRefusal a ⟨[],[]⟩).map (·.net))

def abrupt (k : Option Key) (p : Person) (s : Moment) : Prop :=
  view .start (alter ⟨1,3⟩ k p s)=(false,false,some .needEvidence) ∧
  view .start (alter ⟨3,0⟩ k p s)=(false,false,some .needEvidence)

theorem different :
    abrupt (some 70) 3 ⟨0,2⟩ ∧ abrupt none 3 ⟨0,2⟩ ∧
    abrupt (some 9) 2 ⟨0,2⟩ ∧ abrupt (some 9) 1 ⟨0,2⟩ ∧
    abrupt (some 9) 3 ⟨4,0⟩ := by
  unfold abrupt
  repeat' first | apply And.intro | rfl

def look (w : From) (p : Person) (k : Nat) :=
  let i := alter ⟨3,0⟩ (some 9) p ⟨1,k⟩
  let a := (byOffer w Lost.law i (.death heirs) .atRefusal .beforeRefusal
    ⟨[],[Ledger.Check.after 1]⟩).map summary
  (decide (Attached i w),a)

theorem creation :
    look .signing 3 1=(true,some (face,.declined .declinedOwn)) ∧
    look .start 3 1=(true,some (face,.declined .declinedOwn)) ∧
    look .start 3 2=(true,some (face,.declined .declinedOwn)) ∧
    look .signing 3 2=(false,some (face,.missing)) ∧
    look .start 3 3=(false,some (face,.missing)) ∧
    look .start 0 1=(true,some (face,.declined .declinedOwn)) ∧
    look .start 2 1=(false,some (face,.missing)) ∧
    view .start (alter ⟨3,0⟩ none 3 ⟨0,2⟩) .face=(false,false,some .independent) ∧
    run (alter ⟨3,0⟩ none 3 ⟨0,2⟩ 10) .beforeRefusal=all_ := by
  repeat' first | apply And.intro | rfl
end Check
end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
