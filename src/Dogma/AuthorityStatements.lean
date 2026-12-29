import Dogma.AuthorityConduct




set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share.Ranges.Presented.Statements

abbrev Pair := Bool × Bool

def About (f : File) (n : Nat) (t : Moment) (c : Conduct) : Prop :=
  c.document=f.g.document ∧ c.debt=f.p.bond ∧ c.payee=f.p.named ∧
    c.unit=n ∧ c.observed=t

def values (f : File) (n : Nat) (t : Moment) (cs : List Conduct) : List Pair :=
  (cs.filter fun c => c.document==f.g.document && c.debt==f.p.bond &&
    c.payee==f.p.named && c.unit==n && c.observed==t).map fun c =>
      (c.withheld,c.awaitingProof)

def Says (f n t) (cs : List Conduct) (z : Pair) :=
  ∃ c ∈ cs, About f n t c ∧ (c.withheld,c.awaitingProof)=z

theorem names (f n t cs z) : z ∈ values f n t cs ↔ Says f n t cs z := by
  simp only [values,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
    Says,About,and_assoc]

def contrary (xs : List Pair) := xs.any fun p => xs.any fun q => p != q

def Conflict (f n t cs) := ∃ p q, Says f n t cs p ∧ Says f n t cs q ∧ p≠q

theorem conflict (f n t cs) :
    contrary (values f n t cs)=true ↔ Conflict f n t cs := by
  simp only [contrary,List.any_eq_true,names,bne_iff_ne,Conflict]
  constructor
  · rintro ⟨p,h,q,j,d⟩
    exact ⟨p,q,h,j,d⟩
  · rintro ⟨p,q,h,j,d⟩
    exact ⟨p,h,q,j,d⟩



def account (f : File) (n : Nat) (t : Moment) (cs : List Conduct) : Evidence :=
  let xs := values f n t cs
  if contrary xs then .conflict
  else if xs.isEmpty then .unknown
  else if (true,true) ∈ xs then .yes else .no

theorem dispute (f n t cs) : account f n t cs=.conflict ↔ Conflict f n t cs := by
  rw [← conflict]
  unfold account
  simp only
  split <;> (try split) <;> (try split) <;> simp_all

theorem affirmative (f n t cs) : account f n t cs=.yes ↔
    ¬ Conflict f n t cs ∧ ∃ c ∈ cs, Current f n t c := by
  have pos : (true,true) ∈ values f n t cs ↔ ∃ c ∈ cs, Current f n t c := by
    simp only [names,Says,About,Current,Prod.mk.injEq,and_assoc]
  rw [← conflict,← pos]
  unfold account
  simp only
  cases values f n t cs with
  | nil => simp [contrary,List.isEmpty]
  | cons a xs =>
    simp only [List.isEmpty]
    split <;> (try split) <;> (try split) <;> simp_all

theorem silence (f n t cs) :
    account f n t cs=.unknown ↔ ¬∃ z, Says f n t cs z := by
  simp only [← names,account]
  cases values f n t cs with
  | nil => simp [contrary,List.isEmpty]
  | cons a xs =>
    have m : ∃ z, z ∈ a::xs := ⟨a,.head _⟩
    simp only [m,not_true_eq_false,iff_false,List.isEmpty]
    split <;> (try split) <;> (try split) <;> simp_all

theorem negative (f n t cs) : account f n t cs=.no ↔
    ¬ Conflict f n t cs ∧ (∃ z, Says f n t cs z) ∧ ¬ Says f n t cs (true,true) := by
  simp only [← conflict,← names,account]
  cases values f n t cs with
  | nil => simp [contrary,List.isEmpty]
  | cons a xs =>
    have m : ∃ z, z ∈ a::xs := ⟨a,.head _⟩
    simp only [m,List.isEmpty]
    split <;> (try split) <;> (try split) <;> simp_all


def protection (p r b f x gs n s t cs) :=
  if contrary (values f n t cs) then none else held p r b f x gs n s t cs

theorem preserved (p r b f x gs n s t cs a) :
    protection p r b f x gs n s t cs=some a ↔
    ¬ Conflict f n t cs ∧ held p r b f x gs n s t cs=some a := by
  unfold protection
  rw [← conflict]
  split <;> simp_all

theorem granted (p r b f x gs n s t cs) :
    protection p r b f x gs n s t cs=some true ↔
    account f n t cs=.yes ∧ ScopeOf p f x n s t ∧ Applicable r f x n s t ∧
    Overdue (posted f x t s).calendar n t ∧ MayWait r f x n s t ∧
    (b=true → Ready f gs t) := by
  rw [preserved,justified,affirmative]
  simp only [Observed,and_assoc,and_left_comm,and_comm]

end Dogma.Verification.CitizenWait.Share.Ranges.Presented.Statements
