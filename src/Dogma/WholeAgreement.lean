import Dogma.WholeRegister





set_option autoImplicit false
namespace Dogma.Whole.Package
open Obligations.ContractTransfer
open Assumption.Defence (Time)
abbrev Contract := Case String String String
abbrev Account := Statement String String String
abbrev Ref := Obligations.DebtAssumption.Ref String String
abbrev Claim := Obligations.ClaimTransfer.Claim String String String
structure Line where
  id : String
  creditor : String
  debtor : String
  item : String
  unitCount : Nat
  cash : Bool
  kind : Obligations.ClaimTransfer.Character
  deriving DecidableEq
def line (q : Claim) : Line :=
  ⟨q.id,q.creditor,q.debtor,q.item,q.quantity,q.monetary,q.character⟩
def listed (c : Contract) :=
  c.source.credits.map (fun x => line x.origin.claim) ++
  c.source.duties.map (fun x => line x.source.claim)
structure Paper where
  about : Ref
  lines : List Line
  verified : Evidence

def scope (c : Contract) (p : Paper) :=
  let xs := listed c
  p.about==c.agreement.ref && p.verified==.yes && c.lease.isNone && c.retainedRent.isEmpty &&
   c.source.powers.isEmpty && !c.source.credits.isEmpty && !c.source.duties.isEmpty &&
   Many.distinct (xs.map Line.id) && Many.distinct (p.lines.map Line.id) &&
   xs.all (fun a => decide (0<a.unitCount ∧ a∈p.lines)) &&
   p.lines.all (fun a => decide (a∈xs))

def Full (c : Contract) (p : Paper) :=
  p.about=c.agreement.ref ∧ p.verified=.yes ∧ c.lease=none ∧ c.retainedRent=[] ∧
  c.source.powers=[] ∧ c.source.credits≠[] ∧ c.source.duties≠[] ∧
  Many.Distinct ((listed c).map Line.id) ∧ Many.Distinct (p.lines.map Line.id) ∧
  (∀ a ∈ listed c,0<a.unitCount ∧ a∈p.lines) ∧ (∀ a∈p.lines,a∈listed c)

theorem scope_iff (c p) : scope c p=true ↔ Full c p := by
  have e {α : Type} (xs : List α) : xs.isEmpty=false ↔ xs≠[] := by cases xs <;> simp [List.isEmpty]
  have f {α : Type} (xs : List α) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  simp only [scope,Full,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Many.distinct_iff,
    e,f,List.all_eq_true,decide_eq_true_eq,and_assoc]
  cases c.lease <;> simp

def belongs (c : Contract) (t : Time) :=
  c.facts.assents.all fun v => v.ref != c.agreement.ref || t.before v.effective ||
     decide (v.signer∈c.agreement.participants)

def Signers (c : Contract) (t : Time) :=
  ∀ v ∈ c.facts.assents,v.ref=c.agreement.ref → t.before v.effective=false →
    v.signer∈c.agreement.participants

theorem names (c t) : belongs c t=true ↔ Signers c t := by
  simp only [belongs,Signers,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  constructor
  · intro h v m a b
    exact (h v m).resolve_left (by simp [a,b])
  intro h v m
  by_cases k : v.ref=c.agreement.ref
  · cases g : t.before v.effective
    · exact .inr (h v m k g)
    exact .inl (.inr rfl)
  exact .inl (.inl k)
end Dogma.Whole.Package
