import Dogma.PactOrder


set_option autoImplicit false
namespace Dogma.Rank.Order

inductive Text where
  | queue (id : Key) (rows : Schedule)
  | shares (id : Key) (senior junior : Bond) (rule : Split)
  deriving DecidableEq, Repr

abbrev Acts := List (Person × Text)

def version (c : Pact) := Text.shares c.serial c.senior c.junior c.terms
def line (c : Pact) := Text.queue c.serial [c.senior,c.junior]

def signed (xs : Acts) (person : Person) (doc : Text) :=
  xs.any fun y => y == (person,doc)

theorem signed_iff (xs p d) : signed xs p d=true ↔ (p,d) ∈ xs := by
  simp [signed,List.any_eq_true]

def both (c : Pact) (xs : Acts) (doc : Text) :=
  signed xs c.senior.creditor doc && signed xs c.junior.creditor doc

def approve (c : Pact) (xs : Acts) :=
  quoted c && both c xs (version c)

theorem approve_iff (c xs) : approve c xs=true ↔ BankPair c ∧
    (c.senior.creditor,version c) ∈ xs ∧ (c.junior.creditor,version c) ∈ xs := by
  simp [approve,quoted_iff,both,signed_iff]

def complete (c : Pact) (xs : Acts) :=
  agreed .alike c.junior.debtor [c.senior,c.junior]
    ((xs.filter (fun y => y.2 == line c)).map (fun y => (y.1,[c.senior,c.junior])))

theorem complete_iff (c xs) (ok : quoted c=true) :
    complete c xs=true ↔ (c.senior.creditor,line c) ∈ xs ∧
      (c.junior.creditor,line c) ∈ xs := by
  obtain ⟨ss,h⟩ := pair c ok
  obtain ⟨u,v,k⟩ := (agreed_iff ..).mp h
  have w (p : Person) :
      (p,[c.senior,c.junior]) ∈
        ((xs.filter (fun y => y.2 == line c)).map (fun y => (y.1,[c.senior,c.junior]))) ↔
      (p,line c) ∈ xs := by
    simp only [List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq,and_true]
    exact ⟨fun ⟨⟨a,b⟩,⟨m,e⟩,t⟩ => by dsimp at e t; subst a b; exact m,
      fun g => ⟨(p,line c),⟨g,rfl⟩,rfl⟩⟩
  rw [complete,agreed_iff]
  constructor
  · rintro ⟨_,_,all⟩
    exact ⟨(w _).mp (all _ (by simp : c.senior ∈ [c.senior,c.junior])).2.2.1,
      (w _).mp (all _ (by simp : c.junior ∈ [c.senior,c.junior])).2.2.1⟩
  · rintro ⟨s,j⟩
    refine ⟨u,v,?_⟩
    intro x m
    obtain ⟨a,b,_,y⟩ := k _ m
    refine ⟨a,b,(w _).mpr ?_,y⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> assumption

def marks (c : Pact) (doc : Text) : Acts :=
  [(c.senior.creditor,doc),(c.junior.creditor,doc)]

theorem same_text (c z : Pact) (h : approve c (marks z (version z)) = true) :
    c.terms = z.terms ∧ c.serial = z.serial ∧ c.senior = z.senior ∧ c.junior = z.junior := by
  have a := ((approve_iff ..).mp h).2.1
  simp [marks,version] at a
  rcases a with ⟨_,s,x,y,t⟩|⟨_,s,x,y,t⟩ <;> exact ⟨t,s,x,y⟩

def quarter := {pact with terms:=.fraction 1 4}
def threeQuarters := {pact with terms:=.fraction 3 4}

theorem distribution :
    approve quarter (marks quarter (version quarter)) = true ∧
    approve threeQuarters (marks quarter (version quarter)) = false ∧
    approve threeQuarters (marks quarter (version threeQuarters)) = true ∧
    complete quarter (marks quarter (version quarter)) = false ∧
    complete quarter (marks quarter (line quarter)) = true ∧
    approve quarter (marks quarter (line quarter)) = false ∧
    quarter.terms.owed 40 = 10 ∧ threeQuarters.terms.owed 40 = 30 := by decide

end Dogma.Rank.Order
