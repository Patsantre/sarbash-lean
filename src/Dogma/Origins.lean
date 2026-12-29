import Dogma.Domain



set_option autoImplicit false
namespace Dogma.Origin

inductive ActKind where | agreement | unilateral | damage | unsupportedGain | conduct | event
  deriving Repr, DecidableEq

inductive Reference where | code | otherLaw | none
  deriving Repr, DecidableEq

inductive Reading where | explanation | quote
  deriving Repr, DecidableEq

def other (r : Reading) (k : Reference) : Bool :=
  k == .code || (r == .explanation && k == .otherLaw)

theorem other_iff (r : Reading) (k : Reference) :
    other r k = true ↔ k = .code ∨ (r = .explanation ∧ k = .otherLaw) := by
  simp [other]

theorem discrepancy (k : Reference) :
    other .explanation k ≠ other .quote k ↔ k = .otherLaw := by
  cases k <;> decide



structure Circumstance where
  occurred : Bool
  kind : ActKind
  reference : Reference
  deriving Repr, DecidableEq

def catalog (r : Reading) (a : Circumstance) : Option Ground :=
  if !a.occurred then none else
  match a.kind with
  | .agreement => some .agreement
  | .unilateral => some .unilateral
  | .damage => some .injury
  | .unsupportedGain => some .enrichment
  | .conduct | .event => if other r a.reference then some .statute else none




def Classifies (r : Reading) (a : Circumstance) (g : Ground) : Prop :=
  a.occurred = true ∧
  ((a.kind = .agreement ∧ g = .agreement) ∨
   (a.kind = .unilateral ∧ g = .unilateral) ∨
   (a.kind = .damage ∧ g = .injury) ∨
   (a.kind = .unsupportedGain ∧ g = .enrichment) ∨
   ((a.kind = .conduct ∨ a.kind = .event) ∧
    (a.reference = .code ∨ (r = .explanation ∧ a.reference = .otherLaw)) ∧
    g = .statute))

theorem classifies_iff (r : Reading) (a : Circumstance) (g : Ground) :
    catalog r a = some g ↔ Classifies r a g := by
  cases h : a.occurred <;> cases k : a.kind <;>
    simp [Classifies,catalog,h,k,← other_iff] <;>
    first | exact eq_comm | (cases t : other r a.reference <;> simp [t,eq_comm]) |
      (split <;> simp_all [other_iff,eq_comm])

theorem not_from_rule_alone (r : Reading) (kind : ActKind) (law : Reference) :
    catalog r ⟨false,kind,law⟩ = none := by rfl

theorem two_sources :
    catalog .quote ⟨true,.agreement,.none⟩ = some .agreement ∧
    catalog .quote ⟨true,.damage,.none⟩ = some .injury ∧
    catalog .quote ⟨true,.event,.code⟩ = some .statute ∧
    catalog .quote ⟨true,.conduct,.otherLaw⟩ = none ∧
    catalog .explanation ⟨true,.conduct,.otherLaw⟩ = some .statute ∧
    catalog .explanation ⟨true,.event,.none⟩ = none := by decide



structure Consent where
  actor : Person
  version : Nat
  deriving Repr, DecidableEq

structure Assembly where
  first : Person
  second : Person
  rest : List Person
  draft : Nat
  votes : List Consent
  deriving Repr, DecidableEq

def Assembly.people (a : Assembly) := a.first :: a.second :: a.rest

def concord (a : Assembly) :=
  a.first != a.second &&
    a.people.all (fun p => a.votes.any (fun c => c.actor == p && c.version == a.draft))

def Agreed (a : Assembly) : Prop :=
  a.first ≠ a.second ∧ ∀ p ∈ a.people, ∃ c ∈ a.votes, c.actor = p ∧ c.version = a.draft

theorem concord_iff (a : Assembly) : concord a = true ↔ Agreed a := by
  simp [concord,Agreed,List.all_eq_true,List.any_eq_true]

inductive Authority where
  | bilateral (meeting : Assembly)
  | single (actor : Person) (byLaw byAgreement : Bool)
  deriving Repr, DecidableEq

def supports (who : Person) : Authority → Bool
  | .bilateral m => concord m && m.people.any (· == who)
  | .single actor law contract => who == actor || law || contract

def Binds (who : Person) : Authority → Prop
  | .bilateral m => Agreed m ∧ who ∈ m.people
  | .single p l c => who = p ∨ l = true ∨ c = true

theorem supports_iff (who : Person) (a : Authority) :
    supports who a = true ↔ Binds who a := by
  cases a <;> simp [supports,Binds,concord_iff,List.any_eq_true,or_assoc]

inductive Change where | create (b : Bond) | replacePrice (n : Nat) | release | offset (n : Nat)
  deriving Repr, DecidableEq




structure Action where
  authority : Authority
  permissionByLaw : Bool
  permissionByContract : Bool
  counterDue : Nat
  deriving Repr, DecidableEq

def competent (a : Action) (b : Bond) :=
  b.debtor != b.creditor && match a.authority with
  | .bilateral m => concord m && m.people.any (· == b.debtor) && m.people.any (· == b.creditor)
  | .single actor _ _ => (actor == b.debtor || actor == b.creditor) &&
    (a.permissionByContract || a.permissionByLaw)

def CanChange (a : Action) (b : Bond) : Prop :=
  b.debtor ≠ b.creditor ∧ match a.authority with
  | .bilateral m => Agreed m ∧ b.debtor ∈ m.people ∧ b.creditor ∈ m.people
  | .single x _ _ => (x = b.debtor ∨ x = b.creditor) ∧
      (a.permissionByContract = true ∨ a.permissionByLaw = true)

theorem competent_iff (a : Action) (b : Bond) : competent a b = true ↔ CanChange a b := by
  cases h : a.authority <;>
    simp [competent,CanChange,h,concord_iff,List.any_eq_true,and_assoc]

inductive Effect where
  | established (b : Bond)
  | altered (b : Bond)
  | ended
  deriving Repr, DecidableEq

def introduction (a : Action) (b : Bond) :=
  match a.authority with
  | .bilateral _ => competent a b && b.basis == Ground.agreement
  | .single _ _ _ => b.debtor != b.creditor && supports b.debtor a.authority && b.basis == Ground.unilateral

def Formation (a : Action) (b : Bond) : Prop :=
  match a.authority with
  | .bilateral _ => CanChange a b ∧ b.basis = .agreement
  | .single _ _ _ => b.debtor ≠ b.creditor ∧ Binds b.debtor a.authority ∧ b.basis = .unilateral

theorem intro_iff (a : Action) (b : Bond) :
    introduction a b = true ↔ Formation a b := by
  cases h : a.authority <;>
    simp only [introduction,Formation,h,Bool.and_eq_true,competent_iff,supports_iff,beq_iff_eq,bne_iff_ne,and_assoc]

def money : Object → Bool
  | .money _ => true
  | _ => false
theorem money_iff (o) : money o=true ↔ ∃ k, o=Object.money k := by cases o <;> simp [money]

def applyAction (a : Action) : Option Bond → Change → Option Effect
  | none,.create b =>
    if introduction a b && decide (b.units > 0) then some (.established b) else none
  | some b,.replacePrice n =>
    if competent a b && money b.object && b.conduct == .doAct &&
        decide (0 < b.units ∧ 0 < n ∧ n ≠ b.units) then some (.altered {b with units := n}) else none
  | some b,.release =>
    if competent a b && decide (0 < b.units) then some .ended else none
  | some b,.offset n =>
    if competent a b && decide (0 < n ∧ n ≤ b.units ∧ n ≤ a.counterDue) then
      if n == b.units then some .ended else some (.altered {b with units := b.units-n})
    else none
  | _,_ => none

def Permitted (a : Action) (original : Option Bond) (x : Change) (e : Effect) : Prop :=
  match original,x with
  | none,.create b => Formation a b ∧ 0 < b.units ∧ e = .established b
  | some b, .replacePrice n => CanChange a b ∧ money b.object=true ∧ b.conduct = .doAct ∧
      0 < b.units ∧ 0 < n ∧ n ≠ b.units ∧ e = .altered {b with units := n}
  | some b,.release => CanChange a b ∧ 0 < b.units ∧ e = .ended
  | some b,.offset n =>
    CanChange a b ∧ 0 < n ∧ n ≤ b.units ∧ n ≤ a.counterDue ∧
    ((n = b.units ∧ e = .ended) ∨
     (n < b.units ∧ e = .altered {b with units := b.units-n}))
  | _,_ => False

theorem action_iff (a : Action) (old : Option Bond) (x : Change) (e : Effect) :
    applyAction a old x = some e ↔ Permitted a old x e := by
  cases old <;> cases x <;>
    simp [applyAction,Permitted,competent_iff,intro_iff,and_assoc,eq_comm (a := e)]
  split <;> simp_all [competent_iff,and_assoc,eq_comm (a := e)] <;> try split
  all_goals try simp_all [and_assoc,eq_comm (a := e)]
  all_goals try omega
  all_goals
    rename_i h
    intro hc hp hn hl
    exact False.elim (Nat.not_le.mpr (h hc hp hn) hl)

def b : Bond := ⟨3,7,1,.agreement,10,20,.doAct,.money 1,4⟩
def both : Assembly := ⟨10,20,[],1,[⟨10,1⟩,⟨20,1⟩]⟩
def signed : Action := ⟨.bilateral both,false,false,0⟩
def alone : Action := ⟨.single 10 false false,false,false,4⟩

theorem forms :
    applyAction signed none (.create b) = some (.established b) ∧
    applyAction signed (some b) (.replacePrice 6) = some (.altered {b with units := 6}) ∧
    applyAction signed (some b) .release = some .ended ∧
    applyAction signed (some b) (.create b) = none ∧
    applyAction alone (some b) (.replacePrice 6) = none ∧
    applyAction {alone with permissionByContract := true} (some b) (.replacePrice 6) =
      some (.altered {b with units := 6}) ∧
    applyAction {alone with permissionByLaw := true} (some b) (.offset 4) = some .ended ∧
    applyAction {alone with permissionByLaw := true} (some b) (.offset 2) =
      some (.altered {b with units := 2}) ∧
    applyAction {alone with permissionByLaw := true} (some b) (.offset 5) = none ∧
    concord {both with rest := [30]} = false ∧
    concord {both with votes := [⟨10,1⟩,⟨20,2⟩]} = false ∧
    concord {both with second := 10} = false ∧
    supports 20 (.single 10 false false) = false ∧
    supports 20 (.single 10 true false) = true ∧
    supports 20 (.single 10 false true) = true := by decide
end Dogma.Origin
