import Dogma.BatchArchive
import Dogma.Restoration
import Dogma.AcceptanceCases

set_option autoImplicit false
namespace Dogma.Exchange.Batch.Trials




def verdict (o : Order) (xs : Entries) :=
  (view .author .suspend o xs cut, sue .accepted o {} xs cut {} (priceClaim o 40) none)

theorem distinct_questions :
    verdict pack [piece] = (some (.fixed 60),some .pass) ∧
    verdict allAtOnce [piece] = (some (.deferred 100),some .early) ∧
    verdict optOut [piece] = (some (.fixed 100),some .pass) ∧
    sue .accepted optOut {} [piece] cut {} (priceClaim optOut 40) (some (hold 100)) = some .suspension := by
  decide

theorem one_limit :
    ¬∃ n, (verdict allAtOnce [piece]).1 = some (.deferred n) ∧
      (verdict pack [piece]).1 = some (.fixed n) := by
  have u := distinct_questions
  simp [u.1,u.2.1]

theorem same_response_different_reason :
    sue .accepted pack {} fixed ⟨3,0⟩ {} (priceClaim pack 100) none = some .insufficient ∧
    sue .accepted pack {} fixed ⟨3,0⟩ {} (priceClaim pack 100) (some (hold 60)) = some .suspension ∧
    sue .accepted pack {} fixed ⟨3,1⟩ {} (priceClaim pack 100) (some (hold 60)) = some .pass := by decide

end Dogma.Exchange.Batch.Trials

namespace Dogma.Deposit



def directEnd (b : Bond) (x : Item Delivery) (t : Moment) (consent : Bool) :=
  b.direct x && x.what.units == b.units && x.time.through t && consent

theorem directEnd_iff (b : Bond) (x : Item Delivery) (t : Moment) (consent : Bool) :
    directEnd b x t consent = true ↔
      Qualifies b x ∧ x.what.units = b.units ∧ x.time.through t = true ∧ consent = true := by
  simp [directEnd,direct_iff,and_assoc]

theorem routes_disjoint (f : File) (d : Contribution) (t : Moment) (xs : Tape) (p : Phase)
    (consent : Bool) (g : Accounted f d xs t p) : directEnd f.debt d.receipt t consent = false := by
  have h := not_paid_directly f d t ((effect_iff _ _ _).mpr g.1)
  simp [directEnd,h]

theorem ordinary (a : Accepted.File) (v : Accepted.View) (yes : Bool)
    (h : Accepted.classify v a yes = .ended) : yes = true :=
  ((Accepted.end_iff _ _ _).mp h).2.1

namespace Trials

theorem compare :
    directEnd money.debt (offer true).payment moment true = true ∧
    directEnd money.debt (offer true).payment moment false = false ∧
    directEnd money.debt (tender money).receipt moment true = false ∧
    value money [] moment = some 100 ∧
    value money (path 0 0) ⟨8,3⟩ = some 0 ∧
    value money (path 1 0) ⟨8,3⟩ = some 100 := by decide
end Trials
end Dogma.Deposit
