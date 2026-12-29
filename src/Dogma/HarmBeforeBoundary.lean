import Dogma.HarmBeforeTests

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Guarantee.Harm.Before



theorem withoutPayout {h b es z} (r : run h b es=some z) (nil : principalLoss h=0) :
    z.bank+z.applicant+prior es=damage (dossier h) es ∧
    z.bank+z.applicant≤actual es ∧
    (z.bank+z.applicant=0 ↔ prior es=damage (dossier h) es) := by
  have b := balance _ _ _ _ r
  omega

theorem secondLimit {h b es z} (r : run h b es=some z) :
    z.bank+z.applicant≤principalLoss h+actual es ∧
    (principalLoss h+actual es=z.bank+z.applicant ↔
      prior es=0 ∧ damage (dossier h) es=actual es) := by
  have b := balance _ _ _ _ r
  omega

namespace Trial
theorem totalCredit :
    run (refusal denied) 0 [check]=some ⟨7,0,0⟩ ∧
    run (refusal denied) 0 [{check with priorBank:=6}]=some ⟨1,0,0⟩ ∧
    run (refusal denied) 0 [{check with priorBank:=7}]=some zero ∧
    run (refusal denied) 0 [{check with priorBank:=8}]=none ∧
    run history 40 [{shared with priorBank:=4,priorPrincipal:=3}]=some ⟨60,40,0⟩ ∧
    run history 40 [{shared with priorBank:=3,priorPrincipal:=4}]=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Guarantee.Harm.Before
