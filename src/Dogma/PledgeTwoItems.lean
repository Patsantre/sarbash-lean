import Dogma.PledgeRelief



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage.Assets

inductive End where | exclusive | inclusive
  deriving Repr, DecidableEq
inductive Kind where
  | discharge
  | rent (tenant : Person) (expiry : Moment) (encumbered : Nat)
  deriving Repr, DecidableEq

structure Bill where
  deal : Deal
  key : Key
  collateral : Key
  holder : Person
  owner : Person
  act : Moment
  signedByBoth : Evidence
  operative : Evidence
  main : Key
  retained : Key
  target : Key
  clean : Nat
  other : Nat
  appraised : Moment
  alteration : Kind
  deriving Repr, DecidableEq

def duration (i : Input) (u : Bill) : Prop :=
  match u.alteration with
  | .discharge => i.facts.event=Lost.Event.releasedPart
  | .rent a t n => i.facts.event=Lost.Event.lease ∧ a≠u.owner ∧ a≠u.holder ∧
      u.act.earlier t=true ∧ n≤u.clean
instance (i u) : Decidable (duration i u) := by
  unfold duration
  cases u.alteration <;> infer_instance

def matchesFile (i : Input) (u : Bill) :=
  u.deal=i.facts.b.deal ∧ u.key=i.facts.b.key ∧ u.collateral=i.facts.pledge ∧
  u.owner=i.facts.owner ∧ u.holder=i.facts.b.creditor ∧ u.act=i.facts.changed ∧
  u.signedByBoth=.yes ∧ u.operative=.yes ∧ i.facts.affectedByK=true ∧
  u.main≠u.retained ∧ u.target=u.main ∧ u.appraised=i.file.cut ∧
  i.file.payment.move.date.through u.appraised=true ∧ duration i u
instance (i u) : Decidable (matchesFile i u) := by unfold matchesFile; infer_instance

def lasts (v : End) (t c : Moment) :=
  match v with
  | .exclusive => c.earlier t
  | .inclusive => c.through t

def price (v : End) (u : Bill) :=
  u.other + match u.alteration with
   | .discharge => 0
   | .rent _ t n => if lasts v t u.appraised then n else u.clean

def inputs (v : End) (i : Input) (u : Bill) :=
  i.facts.old.netSaleProceeds=u.other+u.clean ∧
  i.facts.now.netSaleProceeds=price v u
instance (v i u) : Decidable (inputs v i u) := by unfold inputs;infer_instance

def fits (w : From) (i : Input) (v : End) (u : Bill) :=
  admission i.facts.starts i.file i.data i.offer=true ∧ Same w i.file i.data i.old i.facts ∧
    0<i.old.maximum ∧ i.old=i.now ∧ matchesFile i u ∧ inputs v i u
instance (w i v u) : Decidable (fits w i v u) := by unfold fits;infer_instance

theorem decline (w i v u) (h : fits w i v u) :
    i.facts.now.netSaleProceeds < i.facts.old.netSaleProceeds ↔
    match u.alteration with
    | .discharge => 0<u.clean
    | .rent _ t n => lasts v t u.appraised=true ∧ n<u.clean := by
  obtain ⟨a,b⟩ := h.2.2.2.2.2
  rw [a,b]
  unfold price
  cases u.alteration with
  | discharge => simp;omega
  | rent p t n => cases q : lasts v t u.appraised <;> simp [q] <;> omega

theorem endpoints (t c : Moment) :
    lasts .exclusive t c ≠ lasts .inclusive t c ↔ t=c := by
  have eq : t=c ↔ t.day=c.day ∧ t.pos=c.pos := by
    cases t;cases c;simp
  have different (a b : Bool) : a≠b ↔ ¬ (a=true ↔ b=true) := by cases a <;> cases b <;> decide
  simp only [lasts,different,eq,Moment.before_iff,Moment.through_iff]
  omega

end Dogma.Personal.Transfer.Collateral.Damage.Assets
