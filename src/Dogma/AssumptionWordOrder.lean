import Dogma.AssumptionLanguage
set_option autoImplicit false
namespace Dogma.Assumption

theorem oneNotice (a : Pact) (signed t s given d : Moment) (l : Letter) (withdrawn : Bool)
    (prior : given.earlier signed=true) (reported : s.earlier l.established=false)
    (rule : a.notBefore=none) :
    decideOn a signed t s (.inAdvance true withdrawn given) l=.changed d ↔
    t.through s=true ∧ t.earlier signed=false ∧ l.ref=a.ref ∧
      (l.sender=a.ref.original ∨ l.sender=a.ref.incoming) ∧ l.recipient=a.ref.creditor ∧
      signed.through l.sent=true ∧ l.established.through s=true ∧
      l.delivered=some d ∧ l.sent.through d=true ∧ d.through l.established=true ∧ d.through t=true := by
  rw [prior_iff a signed t s given d l withdrawn prior reported rule,letter_iff]
  simp only [and_assoc]

namespace Word
open Life.Transfer

def profile (p : Priority) : Premises :=
  ⟨none,.establishedUnlessDeclined,.residual,.inclusive,p,true⟩

def fixed (m : Life.Transfer.Mode) :=
  m==.solidary || m==.subsidiary || m==.released

theorem stages (s f r : Bool) (p : Priority) (valid : r=true → f=true) :
    (choose .inclusive ⟨s,f,r⟩ p=some [] ∧ fixed (resolve (profile p) ⟨s,f,r⟩)=true) ↔
    s=true ∧ f=true ∧ r=false ∧ p≠.unresolved := by
  cases s <;> cases f <;> cases r <;> cases p <;> simp at valid <;> decide

theorem underContext (s f r : Bool) (p : Priority) (valid : r=true → f=true) :
    (choose .context ⟨s,f,r⟩ p=some [.both] ↔ s=false ∧ (f=false ∨ r=true)) ∧
    (choose .context ⟨s,f,r⟩ p=some [.secondary] ↔ s=true ∧
      (f=false ∨ r=true ∨ p=.subsidiaryFirst)) ∧
    (choose .context ⟨s,f,r⟩ p=some [.released] ↔ f=true ∧ r=false ∧
      (s=false ∨ p=.releaseFirst)) := by
  cases s <;> cases f <;> cases r <;> cases p <;> simp at valid <;> decide

theorem twoDeviations :
    choose .inclusive ⟨true,true,false⟩ .releaseFirst=some [] ∧
    resolve (profile .releaseFirst) ⟨true,true,false⟩=.released ∧
    choose .inclusive ⟨true,true,false⟩ .subsidiaryFirst=some [] ∧
    resolve (profile .subsidiaryFirst) ⟨true,true,false⟩=.subsidiary ∧
    choose .context ⟨true,true,true⟩ .releaseFirst=some [.secondary] ∧
    resolve (profile .releaseFirst) ⟨true,true,true⟩=.printedVsSub := by
  repeat' first | apply And.intro | rfl
end Word
end Dogma.Assumption
