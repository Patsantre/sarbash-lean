import Dogma.Unilateral
import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Unilateral.Group

inductive Enabling where | strictLaw | quote
  deriving Repr, DecidableEq

def qualifies (w : Enabling) (g : Ground) :=
  g != .agreement && (w == .quote || g != .regulation)
def special (w : Enabling) (q : Question) :=
  q.special.any (fun r => matchesParty q r && qualifies w r.ground)
def others (q : Question) (more : List Party) := q.c.second :: more
def members (q : Question) (more : List Party) := q.c.first :: others q more
def authorized (w : Enabling) (v : Reading) (q : Question) (more : List Party) :=
  (members q more).all (asBusiness v) ||
    (!asBusiness v q.c.first && ((others q more).any (asBusiness v) || v != .mixedOnly)) ||
    special w q

def Exception (w : Enabling) (q : Question) :=
  ∃ r∈q.special, Applies q r ∧ r.ground≠.agreement ∧ (w=.quote ∨ r.ground≠.regulation)
def Mandate (w : Enabling) (v : Reading) (q : Question) (more : List Party) :=
  (∀ p∈members q more, asBusiness v p=true) ∨
  (asBusiness v q.c.first=false ∧
    ((∃ p∈others q more, asBusiness v p=true) ∨ v≠.mixedOnly)) ∨ Exception w q

theorem scope (w v q m) : authorized w v q m=true ↔ Mandate w v q m := by
  simp [authorized,Mandate,special,Exception,qualifies,List.all_eq_true,
    List.any_eq_true,applies_iff,and_assoc,or_assoc]

def rights (w : Enabling) (v : Reading) (q : Question) (more : List Party) :=
  ((q.lawsAndTerms.filter (fun r => matchesParty q r &&
    (r.ground != .agreement || authorized w v q more)))).map Rule.ground

def Entitled (w : Enabling) (v : Reading) (q : Question) (m : List Party) (g : Ground) :=
  ∃ r∈q.lawsAndTerms, Applies q r ∧ r.ground=g ∧ (g≠.agreement ∨ Mandate w v q m)

theorem power (w v q m g) : g∈rights w v q m ↔ Entitled w v q m g := by
  simp only [rights,Entitled,List.mem_map,List.mem_filter,Bool.and_eq_true,
    Bool.or_eq_true,applies_iff,scope,bne_iff_ne]
  exact ⟨fun ⟨r,⟨h,k,t⟩,e⟩ => ⟨r,h,k,e,e ▸ t⟩,
    fun ⟨r,h,k,e,t⟩ => ⟨r,⟨h,k,e.symm ▸ t⟩,e⟩⟩

def read (w v q) (more : Option (List Party)) := do
  let m ← more
  if Many.distinct ((members q m).map Party.id)
  then some (rights w v q m) else none

theorem identified (w v q more g) :
    (∃ gs, read w v q more=some gs ∧ g∈gs) ↔
    ∃ m, more=some m ∧ Many.Distinct ((members q m).map Party.id) ∧ Entitled w v q m g := by
  cases more with
  | none => simp [read]
  | some m =>
    cases k : Many.distinct ((members q m).map Party.id) <;>
      simp [read,k,←Many.distinct_iff,power]

theorem authority (v q) : Mandate .quote v q [] ↔ CanAgree v q := by
  simp [Mandate,Exception,members,others,CanAgree,and_assoc]

theorem two (v q g) : g∈rights .quote v q [] ↔ g∈grounds v q := by
  simp only [power,grounds_iff,Power,Entitled,authority]

theorem negative (w v q m) :
    read w v q (some m)=some [] ↔
    Many.Distinct ((members q m).map Party.id) ∧ ¬∃ g, Entitled w v q m g := by
  cases k : Many.distinct ((members q m).map Party.id)
  · simp [read,k,←Many.distinct_iff]
  have a : read w v q (some m)=some (rights w v q m) := by simp [read,k]
  rw [a]
  simp only [k,Option.some.injEq,←Many.distinct_iff,true_and,←power]
  cases rights w v q m with
  | nil => simp
  | cons a xs => exact iff_of_false (by simp) (fun h => h ⟨a,List.mem_cons_self ..⟩)

end Dogma.Unilateral.Group
