import Dogma.Plural




set_option autoImplicit false
namespace Dogma.Plural.Formation
open Parties

structure Credit where
  partners : Side
  banks : Side
  version : Key
  signatures : List (Person × Key)
  deriving Repr, DecidableEq

structure Conduct where
  actor : Person
  event : Key
  thing : Key
  caused : Bool
  deriving Repr, DecidableEq

structure Incident where
  first : Person
  second : Person
  common : Bool
  title : Key
  damaged : Key
  episode : Key
  wrongdoers : Side
  acts : List Conduct
  joint : Bool
  willing : List Person
  deriving Repr, DecidableEq

structure Base where
  number : Key
  deal : Deal
  currency : Nat
  amount : Nat

def planned (z : Base) (k : Credit) : File :=
  ⟨⟨k.partners,k.banks,.borrowing⟩,z.number,z.deal,k.version,.agreement,.money z.currency,z.amount⟩
def allSign (k : Credit) :=
  let people := k.partners.ids ++ k.banks.ids
  Many.distinct (k.signatures.map Prod.fst) &&
    people.all (fun p => decide ((p,k.version) ∈ k.signatures)) &&
    k.signatures.all (fun x => decide (x.1 ∈ people))
def credit (z : Base) (k : Credit) :=
  if wellFormed (planned z k) && k.partners.plural && allSign k then some (planned z k) else none

theorem voluntary (z k f) : credit z k=some f ↔
    Frame (planned z k) ∧ k.partners.plural=true ∧
    Many.Distinct (k.signatures.map Prod.fst) ∧
    (∀ p ∈ k.partners.ids ++ k.banks.ids, (p,k.version) ∈ k.signatures) ∧
    (∀ x ∈ k.signatures, x.1 ∈ k.partners.ids ++ k.banks.ids) ∧ planned z k=f := by
  simp only [credit,allSign]
  simp [frame_iff,Many.distinct_iff,List.all_eq_true,and_assoc]

def loss (z : Base) (h : Incident) : File :=
  ⟨⟨h.wrongdoers,⟨h.first,[h.second]⟩,if h.joint then .jointInjury else .another⟩,
    z.number,z.deal,h.episode,.injury,.money z.currency,z.amount⟩

def identified (h : Incident) :=
  h.common && h.title==h.damaged && (!h.wrongdoers.plural || h.joint) &&
    Many.distinct (h.acts.map Conduct.actor) &&
    h.wrongdoers.ids.all (fun p => decide (p ∈ h.acts.map Conduct.actor)) &&
    h.acts.all (fun a => h.wrongdoers.member a.actor && a.event==h.episode &&
      a.thing==h.damaged && a.caused)

def injury (z : Base) (h : Incident) :=
  if wellFormed (loss z h) && identified h then some (loss z h) else none

theorem incident_iff (z h f) : injury z h=some f ↔
    Frame (loss z h) ∧ h.common=true ∧ h.title=h.damaged ∧
    (h.wrongdoers.plural=true → h.joint=true) ∧ Many.Distinct (h.acts.map Conduct.actor) ∧
    (∀ p ∈ h.wrongdoers.ids, p ∈ h.acts.map Conduct.actor) ∧
    (∀ a ∈ h.acts, a.actor ∈ h.wrongdoers.ids ∧ a.event=h.episode ∧
      a.thing=h.damaged ∧ a.caused=true) ∧ loss z h=f := by
  have flip (p q : Bool) : (!p || q)=true ↔ (p=true → q=true) := by
    cases p <;> cases q <;> decide
  simp only [injury,identified]
  simp [frame_iff,Many.distinct_iff,flip,member_iff,List.all_eq_true,and_assoc]

theorem withoutAssent (z h xs) :
    injury z {h with willing:=xs}=injury z h := rfl

theorem debtors {z h f} (e : injury z h=some f) :
    solidary f.group=.yes ↔ ∃ p ∈ h.wrongdoers.ids, ∃ q ∈ h.wrongdoers.ids, p≠q := by
  obtain ⟨_,_,_,u,_,_,_,rfl⟩ := (incident_iff ..).mp e
  rw [←plural_iff]
  cases a : h.wrongdoers.plural
  · simp [loss,solidary,a]
  · simp [loss,solidary,a,u a]

theorem noInference {z k f} (e : credit z k=some f) :
    solidary f.group=.unknown := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (voluntary ..).mp e
  simp [solidary,planned]
end Dogma.Plural.Formation
