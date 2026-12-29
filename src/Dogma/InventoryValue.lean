import Dogma.CommonShop





set_option autoImplicit false
namespace Dogma.InventoryValue
open CommonFrame

inductive Description where
  | chattel
  | money (physical : Option Bool)
  | security (document : Option Bool)
  | otherProperty
  | assetRight
  | product
  | service
  | intellectual (protectedResult : Option Bool)
  | identifier (equivalent : Option Bool)
  | venture
  | unlisted
  deriving Repr, DecidableEq

inductive Group where
  | things | property | workOrService | intellectual
  deriving Repr, DecidableEq

inductive Finding where
  | named (under : Group)
  | incomplete
  | beyond
  deriving Repr, DecidableEq

def classify : Description → Finding
  | .chattel | .money (some true) | .security (some true) => .named .things
  | .otherProperty | .assetRight | .money (some false)
  | .security (some false) => .named .property
  | .product | .service => .named .workOrService
  | .intellectual (some true) | .identifier (some true) => .named .intellectual
  | .money none | .security none | .intellectual none | .identifier none => .incomplete
  | .intellectual (some false) | .identifier (some false)
  | .venture | .unlisted => .beyond


def Named (x : Description) : Group → Prop
  | .things => x=.chattel ∨ x=.money (some true) ∨ x=.security (some true)
  | .property => x=.otherProperty ∨ x=.money (some false) ∨
        x=.security (some false) ∨ x=.assetRight
  | .workOrService => x=.product ∨ x=.service
  | .intellectual => x=.intellectual (some true) ∨ x=.identifier (some true)

theorem named_iff (x : Description) (g : Group) :
    classify x=.named g ↔ Named x g := by
  cases x <;> (try rename_i f; rcases f with _|⟨_|_⟩)
    <;> cases g <;> simp [classify,Named]

theorem unique {x : Description} {g h : Group} (a : Named x g) (b : Named x h) : g=h :=
  Finding.named.inj (((named_iff ..).mpr a).symm.trans ((named_iff ..).mpr b))

theorem missing (x : Description) :
    classify x=.incomplete ↔
    x=.money none ∨ x=.security none ∨ x=.intellectual none ∨ x=.identifier none := by
  cases x <;> (try rename_i f; rcases f with _|⟨_|_⟩) <;> simp [classify]

theorem boundary (x : Description) :
    classify x=.beyond ↔
    x=.venture ∨ x=.unlisted ∨ x=.intellectual (some false) ∨ x=.identifier (some false) := by
  cases x <;> (try rename_i f; rcases f with _|⟨_|_⟩) <;> simp [classify]



def coarse (k : Nat) : Description → Object
  | .chattel | .security (some true) => .thing k
  | .money _ => .money k
  | .security (some false) | .assetRight => .right k
  | .product => .work k
  | .service => .service k
  | .venture => .contribution k
  | _ => .other k

theorem form_matters (k : Nat) :
    ¬ ∃ f : Object → Finding, ∀ x, f (coarse k x)=classify x := by
  rintro ⟨f,h⟩
  have cash : f (.money k)=.named .things := h (.money (some true))
  have bank : f (.money k)=.named .property := h (.money (some false))
  cases cash.symm.trans bank

def examine (a : Relation) (x : Demand) (k : Nat) (d : Description) : Option Finding :=
  if describes a x && x.conduct == .doAct && x.object == coarse k d
  then some (classify d) else none

theorem answer_iff (a x k d r) :
    examine a x k d=some r ↔
    Describes a x ∧ x.conduct=.doAct ∧ x.object=coarse k d ∧ classify d=r := by
  simp only [examine,Bool.and_eq_true,beq_iff_eq,describes_iff]
  split <;> simp_all [and_assoc,describes_iff]

theorem listed (a x k d g) :
    examine a x k d=some (.named g) ↔
    Describes a x ∧ x.conduct=.doAct ∧ x.object=coarse k d ∧ Named d g := by
  rw [answer_iff,named_iff]

theorem no_transfer (a : Relation) (h : a.mode=.abstain) (x k d) :
    examine a x k d=none := by
  cases e : examine a x k d with
  | none => rfl
  | some r =>
    obtain ⟨u,p,_⟩ := (answer_iff ..).mp e
    have b := u.2.2.2.1
    rw [p,h] at b
    cases b

theorem benefit (t : Shop.Terms) (sep : t.operator≠t.incumbent) :
    describes (store t) (Shop.restraint t).answer=true ∧
    ∀ x k d, examine (store t) x k d=none :=
  ⟨(distinctShop t).mpr sep,no_transfer _ rfl⟩

end Dogma.InventoryValue
