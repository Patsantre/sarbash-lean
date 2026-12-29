import Dogma.CessionVotes
import Dogma.CashObligation
set_option autoImplicit false
namespace Dogma.Cession.Votes



structure Facts where
  ban : Bool := false
  byLaw : Bool := false
  essential : Bool := false
  group : Group := .ordinary
  approvals : List Approval := []
  burden : Bool := false
  divisible : Bool := false
  cashPartBan : Bool := false
  specialPart : Option Bool := none
  deriving Repr, DecidableEq

def permission (r : Right) (m : Move) (f : Facts) :=
  yes m m.debtor m.date f.approvals ||
  (!f.essential && !f.byLaw && (Foreign.cashBond r.b || !f.burden))

theorem permission_iff (r : Right) (m : Move) (f : Facts) :
    permission r m f = true ↔
    (∃ a, a ∈ f.approvals ∧ a.transfer = m ∧ a.voter = m.debtor ∧
      a.date.through m.date = true) ∨
    (f.essential = false ∧ f.byLaw = false ∧
      ((r.b.conduct=.doAct ∧ ∃ k, r.b.object = .money k) ∨ f.burden = false)) := by
  simp [permission,yes_iff,Foreign.cashBond_iff,and_assoc]

def partialOK (r : Right) (f : Facts) :=
  if Foreign.cashBond r.b then !f.cashPartBan else
    f.specialPart.getD (f.divisible && !f.burden)

def Shareable (r : Right) (f : Facts) :=
  ((r.b.conduct=.doAct ∧ ∃ k, r.b.object = .money k) ∧ f.cashPartBan = false) ∨
  ((¬(r.b.conduct=.doAct ∧ ∃ k, r.b.object = .money k)) ∧
    (f.specialPart = some true ∨ f.specialPart = none ∧ f.divisible = true ∧ f.burden = false))

theorem partial_iff (r : Right) (f : Facts) :
    partialOK r f = true ↔ Shareable r f := by
  unfold partialOK Shareable
  simp only [←Foreign.cashBond_iff]
  cases Foreign.cashBond r.b <;> cases f.specialPart <;> simp [Option.getD]


def features (r : Right) (m : Move) (n : Nat) (f : Facts) :=
  !f.ban && permission r m f && signedByAll m m.date f.approvals f.group &&
    decide (0 < n ∧ n ≤ r.b.units) && (n == r.b.units || partialOK r f)

def Permitted (r : Right) (m : Move) (n : Nat) (f : Facts) :=
  f.ban = false ∧ permission r m f = true ∧
  (∃ ps, voters m f.group = some ps ∧ ∀ p ∈ ps, yes m p m.date f.approvals = true) ∧
  0 < n ∧ n ≤ r.b.units ∧ (n = r.b.units ∨ Shareable r f)

theorem features_iff (r : Right) (m : Move) (n : Nat) (f : Facts) :
    features r m n f = true ↔ Permitted r m n f := by
  simp [features,Permitted,all_iff,yes_iff,partial_iff,and_assoc]

def allowed (r : Right) (m : Move) (t : Moment) (c : Bargain) (f : Facts) (b : Ban.Situation) :=
  inspect r m t == .pass && signed m c && features r m c.quantity f &&
  !Ban.breach .listed {b with release:=yes m m.debtor m.date f.approvals,sale:=⟨false,false⟩}

theorem approval_iff (r : Right) (m : Move) (t : Moment) (c : Bargain) (f : Facts) (b : Ban.Situation) :
    allowed r m t c f b = true ↔
    m.date.through t = true ∧ Matches r m ∧ 0 < r.b.units ∧ r.char = .ordinary ∧
      c.fromParty = m.old ∧ c.toParty = m.next ∧ c.willGive = true ∧ c.willTake = true ∧
      Permitted r m c.quantity f ∧
      (b.ban = false ∨ yes m m.debtor m.date f.approvals = true) ∧ b.prepaidShort = 0 := by
  simp [allowed,pass_iff,signed,features_iff,Ban.breach,Ban.forced,and_assoc]

def result (r : Right) (m : Move) (t : Moment) (c : Bargain) (f : Facts) (b : Ban.Situation)
    (identity : Evidence) :=
  Evidence.conclude identity.options (fun h => allowed r m t c {f with essential:=h} b)

theorem all_answers (r : Right) (m : Move) (t : Moment) (c : Bargain) (f : Facts)
    (b : Ban.Situation) (identity : Evidence) (y : Bool) :
    (result r m t c f b identity).allows y = true ↔
      ∃ h, identity.allows h = true ∧ allowed r m t c {f with essential:=h} b = y := by
  simp only [result,Evidence.conclude_iff,Evidence.option_iff]

inductive Effect where | retain | prevent | unknown
  deriving DecidableEq, Repr




def consequence (mode : Effect) (votes : Bool) : Option Bool :=
  if votes then some true else
  match mode with
  | .retain => some true
  | .prevent => some false
  | .unknown => none

def lawfulSubject (r : Right) (m : Move) (n : Nat) (f : Facts) :=
  !f.ban && (voters m f.group).isSome &&
  decide (0 < n ∧ n ≤ r.b.units) && (n == r.b.units || partialOK r f)

theorem object_iff (r : Right) (m : Move) (n : Nat) (f : Facts) :
    lawfulSubject r m n f = true ↔
     f.ban = false ∧ (∃ ps, voters m f.group = some ps) ∧ 0 < n ∧ n ≤ r.b.units ∧
     (n = r.b.units ∨ Shareable r f) := by
  unfold lawfulSubject
  cases voters m f.group <;> simp [partial_iff,and_assoc]

def title (r : Right) (m : Move) (t : Moment) (c : Bargain)
    (f : Facts) (mode : Effect) :=
  let p := if lawfulSubject r m c.quantity f then consequence mode (features r m c.quantity f) else some false
  explain r ⟨m,.agreement c,some m.date⟩ t p

theorem title_iff (r : Right) (m : Move) (t : Moment) (c : Bargain)
    (f : Facts) (mode : Effect) (s : Share) :
    title r m t c f mode = .shifted s ↔
     lawfulSubject r m c.quantity f = true ∧ (Permitted r m c.quantity f ∨ mode = .retain) ∧
       Change r ⟨m,.agreement c,some m.date⟩ t true s := by
  unfold title;rw [explain_iff,←features_iff]
  cases mode <;> cases lawfulSubject r m c.quantity f <;> cases features r m c.quantity f <;> simp [consequence]

end Dogma.Cession.Votes
