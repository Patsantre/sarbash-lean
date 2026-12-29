import Dogma.Conditions



set_option autoImplicit false
namespace Dogma.Conditions.Influence
variable {α : Type}


def affects (cases : List α) (f : α → Bool → Bool) :=
  cases.any (fun e => f e false != f e true)
def Varies (cases : List α) (f : α → Bool → Bool) :=
  ∃ e ∈ cases, f e false ≠ f e true


def background (cases : List α) (f : α → Bool → Bool) :=
  cases.any fun e => cases.any fun g => f e false != f g false || f e true != f g true
def Also (cases : List α) (f : α → Bool → Bool) :=
  ∃ e ∈ cases, ∃ g ∈ cases, ∃ act, f e act ≠ f g act

theorem varies_iff (cs : List α) (f) : affects cs f = true ↔ Varies cs f := by
  simp [affects,Varies,List.any_eq_true]

theorem also_iff (cs : List α) (f) : background cs f = true ↔ Also cs f := by
  simp only [background,Also,List.any_eq_true,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨x,i,y,j,h|h⟩
    · exact ⟨x,i,y,j,false,h⟩
    · exact ⟨x,i,y,j,true,h⟩
  · rintro ⟨x,i,y,j,b,h⟩
    exact ⟨x,i,y,j,by cases b; exact Or.inl h; exact Or.inr h⟩

def classify (b : Bond) (x : Person) (e : Evidence) (cs : List α) (f : α → Bool → Bool) :=
  if e == .yes && !cs.isEmpty && b.debtor != b.creditor then
    some (if affects cs f then control b x (background cs f) else .outside)
  else none

def Depends (b : Bond) (x : Person) (e : Evidence) (cs : List α) (f : α → Bool → Bool) :=
  e=.yes ∧ b.debtor≠b.creditor ∧ (x=b.debtor ∨ x=b.creditor) ∧ Varies cs f

theorem classify_iff (b x e) (cs : List α) (f) (z : Power) :
    classify b x e cs f=some z ↔ e=.yes ∧ cs ≠ [] ∧ b.debtor ≠ b.creditor ∧
      ((Varies cs f ∧ control b x (background cs f)=z) ∨ (¬Varies cs f ∧ z=.outside)) := by
  have w : (!cs.isEmpty)=true ↔ cs≠[] := by cases cs <;> simp [List.isEmpty]
  simp only [classify,Bool.and_eq_true,w,beq_iff_eq,bne_iff_ne,←varies_iff]
  cases affects cs f <;> simp [and_assoc,eq_comm (a:=Power.outside)] <;>
    intros <;> cases cs <;> simp [List.isEmpty]

theorem absolute (b x e) (cs : List α) (f) :
    classify b x e cs f=some (.absolute x) ↔ Depends b x e cs f ∧ ¬Also cs f := by
  rw [classify_iff]
  have n : Varies cs f → cs ≠ [] := by rintro ⟨a,h,_⟩ rfl;cases h
  simp [Depends,solely,←also_iff]
  constructor
  · exact fun ⟨g,_,d,m,p,s⟩ => ⟨⟨g,d,p,m⟩,s⟩
  · exact fun ⟨⟨g,d,p,m⟩,s⟩ => ⟨g,n m,d,m,p,s⟩

theorem relative (b x e) (cs : List α) (f) :
    classify b x e cs f=some (.mixed x) ↔ Depends b x e cs f ∧ Also cs f := by
  rw [classify_iff]
  have n : Varies cs f → cs ≠ [] := by rintro ⟨a,h,_⟩ rfl;cases h
  simp [Depends,joint,←also_iff]
  constructor
  · exact fun ⟨g,_,d,m,p,s⟩ => ⟨⟨g,d,p,m⟩,s⟩
  · exact fun ⟨⟨g,d,p,m⟩,s⟩ => ⟨g,n m,d,m,p,s⟩

theorem potestative (b x e) (cs : List α) (f) :
    (classify b x e cs f=some (.absolute x) ∨ classify b x e cs f=some (.mixed x)) ↔
      Depends b x e cs f := by
  rw [absolute,relative]
  by_cases a : Also cs f <;> simp [a]
end Dogma.Conditions.Influence
