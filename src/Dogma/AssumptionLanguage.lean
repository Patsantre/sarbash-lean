import Dogma.AssumptionForm
set_option autoImplicit false
namespace Dogma.Assumption.Word
open Life.Transfer

inductive View where | context | inclusive | exclusive
  deriving Repr, DecidableEq
inductive Status where | both | secondary | released
  deriving Repr, DecidableEq

def fires (v : View) (s f : Bool) : Bool :=
  match v with
  | .context => !(s || f)
  | .inclusive => !(s && f)
  | .exclusive => s != f

def Antecedent (s f : Bool) : View → Prop
  | .context => s=false ∧ f=false
  | .inclusive => s=false ∨ f=false
  | .exclusive => (s=false ∧ f=true) ∨ (f=false ∧ s=true)
theorem print (v : View) (s f : Bool) : fires v s f = true ↔ Antecedent s f v := by
  cases v <;> cases s <;> cases f <;> simp [fires,Antecedent]

def compatible (v : View) (s f : Bool) (p : Status) : Prop :=
  ((p=.secondary ↔ s=true) ∧ (p=.released ↔ f=true)) ∧ (Antecedent s f v → p=.both)

def effects (v : View) (s f : Bool) :=
  [Status.both,.secondary,.released].filter fun p =>
     (if p=.secondary then s else !s) && (if p=.released then f else !f) &&
       (!fires v s f || p== .both)

theorem mode_iff (v : View) (s f : Bool) (p : Status) :
    p ∈ effects v s f ↔ compatible v s f p := by
  cases v <;> cases s <;> cases f <;> cases p <;>
    simp [effects,compatible,List.mem_filter,fires,Antecedent]

theorem clash (s f : Bool) :
    fires .inclusive s f ≠ fires .context s f ↔ s ≠ f := by
  cases s <;> cases f <;> decide

theorem three (s f : Bool) :
    (effects .context s f = [] ↔ s=true ∧ f=true) ∧
    (effects .inclusive s f = [] ↔ s=true ∨ f=true) ∧
    effects .exclusive s f = effects .inclusive s f := by
  cases s <;> cases f <;> decide

theorem no_converse :
    ¬ Antecedent false false .exclusive ∧
    compatible .exclusive false false .both ∧
    ¬ compatible .exclusive true false .secondary := by
  simp [Antecedent,compatible]

def interpret (c : Clauses) (p : Priority) : Bool × Bool :=
  if c.subsidiary && c.offered && !c.refused then match p with
  | .releaseFirst => (false,true)
  | .subsidiaryFirst => (true,false)
  | .unresolved => (true,true)
  else (c.subsidiary,c.offered && !c.refused)

def choose (v : View) (c : Clauses) (p : Priority) : Option (List Status) :=
  if c.allowed then some (effects v (interpret c p).1 (interpret c p).2) else none

theorem reach (v : View) (c : Clauses) (p : Priority) (m : Status) :
    (∃ xs, choose v c p = some xs ∧ m ∈ xs) ↔
    (c.refused=true → c.offered=true) ∧ compatible v (interpret c p).1 (interpret c p).2 m := by
  rw [← mode_iff]
  have ok : c.allowed=true ↔ (c.refused=true → c.offered=true) := by
    cases c with | mk s f r => cases f <;> cases r <;> simp [Clauses.allowed]
  rw [← ok]
  cases j : c.allowed <;> simp [choose,j]

def translate : Status → Life.Transfer.Mode
  | .both => .solidary
  | .secondary => .subsidiary
  | .released => .released

theorem resolved (s f r : Bool) (p : Priority) (m : Status) (prem : Premises)
    (valid : r=true → f=true)
    (policy : prem.priority=p) (agreed : prem.release=.establishedUnlessDeclined)
    (rule : prem.wording=.contextual) (fallback : prem.afterRefusal=.residual) :
    resolve prem ⟨s,f,r⟩=translate m ↔ choose .context ⟨s,f,r⟩ p=some [m] := by
  cases s <;> cases f <;> cases r <;> cases p <;>
    simp [resolve,policy,agreed,rule,fallback,Clauses.effective,Clauses.blocked] at valid ⊢ <;>
    cases m <;> decide

theorem divergence (s f : Bool) (p : Premises)
    (agreed : p.release=.establishedUnlessDeclined) (rule : p.wording=.inclusive)
    (one : s ≠ f) :
    resolve p ⟨s,f,false⟩ = (if s then .printedVsSub else .printedVsRelease) ∧
    effects .inclusive s f=[] ∧ effects .exclusive s f=[] := by
  cases s <;> cases f <;> simp [resolve,agreed,rule,Clauses.effective,Clauses.blocked] at one ⊢ <;> decide

theorem refusal (s : Bool) (p : Premises) (rule : p.wording=.contextual) :
    resolve p ⟨s,true,true⟩ =
      (if s then .subsidiary else if p.afterRefusal=.cautious then .retained else .solidary) := by
  cases s <;> simp [resolve,Clauses.effective,Clauses.blocked,rule]

theorem options :
    choose .context ⟨true,true,false⟩ .unresolved=some [] ∧
    choose .context ⟨true,true,false⟩ .releaseFirst=some [.released] ∧
    choose .context ⟨true,true,false⟩ .subsidiaryFirst=some [.secondary] ∧
    choose .context ⟨true,true,true⟩ .unresolved=some [.secondary] ∧
    choose .context ⟨false,true,true⟩ .unresolved=some [.both] ∧
    choose .context ⟨false,false,true⟩ .unresolved=none ∧
    fires .exclusive false false=false ∧ fires .inclusive false false=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Word
