



namespace Obligations

inductive Content (Act : Type) where
  | perform (act : Act)
  | refrain (act : Act)
  deriving DecidableEq


def Content.Respected {Act : Type} (occurred : Act → Prop) : Content Act → Prop
  | .perform a => occurred a
  | .refrain a => ¬ occurred a


theorem openingDefeatsRestraint {Act : Type} (occurred : Act → Prop) (openShop : Act)
    (opened : occurred openShop) : ¬ Content.Respected occurred (.refrain openShop) := by
  intro respected
  exact respected opened

structure Obligation (Party Act : Type) where
  debtor : Party
  creditor : Party
  content : Content Act



def Obligation.MatchesClaim {Party Act : Type} (o : Obligation Party Act)
    (claimant respondent : Party) (requested : Content Act) : Prop :=
  claimant = o.creditor ∧ respondent = o.debtor ∧ requested = o.content

end Obligations
