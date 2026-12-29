import Obligations.Basic





namespace Obligations.SeveralDebtors

structure ClaimFacts where
  valid : Prop
  periodExpired : Prop
  limitationPleaded : Prop



def ClaimFacts.PassesTwoChecks (c : ClaimFacts) : Prop :=
  c.valid ∧ ¬ (c.periodExpired ∧ c.limitationPleaded)

inductive PersonalEvent where
  | invalidityEstablished
  | periodExpires
  | limitationPleaded

def PersonalEvent.apply (e : PersonalEvent) (c : ClaimFacts) : ClaimFacts :=
  match e with
  | .invalidityEstablished => { c with valid := False }
  | .periodExpires => { c with periodExpired := True }
  | .limitationPleaded => { c with limitationPleaded := True }



def record {Debtor : Type} [DecidableEq Debtor] (facts : Debtor → ClaimFacts)
    (affected : Debtor) (event : PersonalEvent) (d : Debtor) : ClaimFacts :=
  if d = affected then event.apply (facts d) else facts d

theorem otherDebtorUnchanged {Debtor : Type} [DecidableEq Debtor] (facts : Debtor → ClaimFacts)
    (affected other : Debtor) (different : other ≠ affected) (event : PersonalEvent) :
    record facts affected event other = facts other := by
  simp [record, different]

theorem invalidityDefeatsClaim (c : ClaimFacts) :
    ¬ (PersonalEvent.invalidityEstablished.apply c).PassesTwoChecks := by
  exact fun h => h.1



theorem expiryEffect (c : ClaimFacts) :
    (PersonalEvent.periodExpires.apply c).PassesTwoChecks ↔
      c.valid ∧ ¬ c.limitationPleaded := by
  simp [PersonalEvent.apply, ClaimFacts.PassesTwoChecks]



theorem pleadedExpiryPreservesValidity (c : ClaimFacts) (expired : c.periodExpired) :
    ¬ (PersonalEvent.limitationPleaded.apply c).PassesTwoChecks ∧
      ((PersonalEvent.limitationPleaded.apply c).valid ↔ c.valid) := by
  exact ⟨fun h => h.2 ⟨expired, trivial⟩, Iff.rfl⟩



theorem defenceIsPersonal {Debtor : Type} [DecidableEq Debtor] (facts : Debtor → ClaimFacts)
    (first second : Debtor) (different : second ≠ first)
    (secondPasses : (facts second).PassesTwoChecks) :
    let afterExpiry := record facts first .periodExpires
    let afterPlea := record afterExpiry first .limitationPleaded
    ¬ (afterPlea first).PassesTwoChecks ∧ (afterPlea second).PassesTwoChecks := by
  dsimp only
  constructor
  · simp [record, PersonalEvent.apply, ClaimFacts.PassesTwoChecks]
  · simpa [record, different] using secondPasses



def promiseOfSurety {Party Act : Type} (debtor creditor named : Party)
    (obtainSuretyOf : Party → Act) : Obligation Party Act :=
  ⟨debtor, creditor, .perform (obtainSuretyOf named)⟩

theorem namingThirdPartyCreatesNoDutyForThem {Party Act : Type} (debtor creditor named : Party)
    (different : named ≠ debtor) (obtainSuretyOf : Party → Act) (requested : Content Act) :
    ¬ (promiseOfSurety debtor creditor named obtainSuretyOf).MatchesClaim creditor named requested := by
  intro claim
  exact different claim.2.1

end Obligations.SeveralDebtors
