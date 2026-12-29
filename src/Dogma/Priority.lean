import Dogma.Domain



set_option autoImplicit false
namespace Dogma.Priority

inductive Tier where
  | supply | sale | namedContract | contract | obligation | transaction
  | similar | principles | chapter59 | chapter60 | corporate | invalidity
  deriving Repr, DecidableEq

inductive Subject where | supply | named | harm | gain | corporate | restitution
  deriving Repr, DecidableEq

inductive Issue where | time | parts | place | penalty | substitution | other (tag : Nat)
  deriving Repr, DecidableEq



structure Rule where
  source : Nat
  measure : Nat := 0
  deriving Repr, DecidableEq

inductive Finding where
  | missing
  | resolved (r : Rule)
  | excluded
  | unknown
  | incompatible
  | competing (x y : Rule)
  deriving Repr, DecidableEq

def combination (code otherLaw : Finding) : Finding :=
  match code,otherLaw with
  | .missing,k | k,.missing => k
  | .incompatible,_ | _,.incompatible => .incompatible
  | .unknown,_ | _,.unknown => .unknown
  | .excluded,.excluded => .excluded
  | .resolved x,.resolved y => if x == y then .resolved x else .competing x y
  | _,_ => .incompatible

theorem different_rules (x y : Rule) :
    combination (.resolved x) (.resolved y) = .competing x y ↔ x ≠ y := by
  simp [combination]

inductive Answer where
  | reached (tier : Tier) (finding : Finding)
  | exhausted
  deriving Repr, DecidableEq

abbrev Record := Tier → Finding
def search (f : Record) : List Tier → Answer
  | [] => .exhausted
  | t :: ts => if f t == .missing then search f ts else .reached t (f t)

def Gaps (f : Record) (ts : List Tier) : Prop := ∀ t ∈ ts, f t = .missing

def At (f : Record) (ts : List Tier) (t : Tier) (a : Finding) : Prop :=
  ∃ prior later, ts = prior ++ t :: later ∧ Gaps f prior ∧ f t = a ∧ a ≠ .missing

theorem gaps_cons (f : Record) (t : Tier) (ts : List Tier) :
    Gaps f (t::ts) ↔ f t = .missing ∧ Gaps f ts := by
  simp [Gaps]

theorem at_head (f : Record) (s : Tier) (ts : List Tier) (t : Tier) (a : Finding) :
    At f (s::ts) t a ↔ (s=t ∧ f t = a ∧ a ≠ .missing) ∨
    (f s = .missing ∧ At f ts t a) := by
  constructor
  · rintro ⟨prior,later,e,g,h,k⟩
    cases prior with
    | nil =>
      obtain ⟨z,_⟩ := List.cons.inj e
      exact .inl ⟨z,h,k⟩
    | cons u us =>
      obtain ⟨rfl,z⟩ := List.cons.inj e
      obtain ⟨hs,gs⟩ := (gaps_cons _ _ _).mp g
      exact .inr ⟨hs,us,later,z,gs,h,k⟩
  · rintro (⟨rfl,he,hn⟩|⟨hs,us,later,e,g,h,k⟩)
    · exact ⟨[],ts,rfl,by simp [Gaps],he,hn⟩
    · exact ⟨s::us,later,by rw [e];rfl,(gaps_cons _ _ _).mpr ⟨hs,g⟩,h,k⟩

theorem first_iff (f : Record) (ts : List Tier) (t : Tier) (a : Finding) :
    search f ts = .reached t a ↔ At f ts t a := by
  induction ts with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨prior,later,eq,_⟩
      cases prior <;> cases eq
  | cons s ts ih =>
    rw [at_head,search]
    by_cases h : f s = .missing
    · rw [if_pos (by simp [h]),ih]
      constructor
      · exact fun k => .inr ⟨h,k⟩
      · rintro (⟨rfl,g,k⟩|⟨_,ok⟩)
        · exact False.elim (k (g.symm.trans h))
        · exact ok
    · rw [if_neg (by simpa using h)]
      simp only [Answer.reached.injEq,h,false_and,or_false]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,h⟩
      · rintro ⟨rfl,g,_⟩; exact ⟨rfl,g⟩

theorem exhausted_iff (f : Record) (ts : List Tier) :
    search f ts = .exhausted ↔ Gaps f ts := by
  induction ts with
  | nil => simp [search,Gaps]
  | cons s ts ih =>
    by_cases h : f s = .missing <;> simp [search,gaps_cons,h,ih]

theorem no_leap (f : Record) (ts : List Tier) (t : Tier) (k : Finding)
    (answer : search f ts = .reached t k) (u : Tier) (as bs : List Tier)
    (order : ts = as ++ u :: bs) (late : t ∉ as) (diff : t ≠ u) : f u = .missing := by
  subst ts
  induction as with
  | nil =>
    by_cases h : f u = .missing
    · exact h
    · simp [search,h,Ne.symm diff] at answer
  | cons s ss ih =>
    rw [List.cons_append,search] at answer
    simp only [List.mem_cons,not_or] at late
    split at answer
    · exact ih late.2 answer
    · exact False.elim (late.1 (Answer.reached.inj answer).1.symm)



def hierarchy : Subject → List Tier
  | .supply => [.supply,.sale,.contract,.obligation,.transaction,.similar,.principles]
  | .named => [.namedContract,.contract,.obligation]
  | .harm => [.chapter59,.obligation]
  | .gain => [.chapter60,.obligation]
  | .corporate => [.corporate,.obligation]
  | .restitution => [.invalidity,.obligation]

theorem general_for_supply (f : Record) (a : Finding) (h : f .obligation = a)
    (nz : a ≠ .missing) :
    search f (hierarchy .supply) = .reached .obligation a ↔
    f .supply = .missing ∧ f .sale = .missing ∧ f .contract = .missing := by
  simp [hierarchy,first_iff,at_head,h,nz]

theorem analogies (f : Record) (a : Finding) (nz : a ≠ .missing) :
    search f (hierarchy .supply) = .reached .principles a ↔
    Gaps f [.supply,.sale,.contract,.obligation,.transaction,.similar] ∧ f .principles = a := by
  have empty : ¬ At f [] .principles a := by rw [←first_iff];simp [search]
  simp [hierarchy,first_iff,at_head,empty,nz,gaps_cons,Gaps,and_assoc]

def forbid (s : Subject) :=
  match s with
  | .named | .supply => false
  | _ => true

inductive Disposition where
  | unnecessary
  | incompatibleNature
  | consider (answer : Answer)
  deriving Repr, DecidableEq

def generalFor (s : Subject) (f : Record) (needed barred : Bool) : Disposition :=
  if !needed then .unnecessary else
  let result := search f (hierarchy s)
  match result with
  | .reached .obligation _ =>
    if forbid s && barred then .incompatibleNature else .consider result
  | _ => .consider result

theorem application_iff (s : Subject) (f : Record) (needed barred : Bool) (r : Rule) :
    generalFor s f needed barred = .consider (.reached .obligation (.resolved r)) ↔
    needed = true ∧ At f (hierarchy s) .obligation (.resolved r) ∧
    (forbid s = true → barred = false) := by
  rw [←first_iff]
  unfold generalFor
  cases k : search f (hierarchy s) with
  | exhausted => cases needed <;> simp
  | reached t a =>
    cases t <;> cases needed <;> simp
    cases h : forbid s <;> cases barred <;> simp [h]

def sparse (specific sale : Finding) : Record := fun
  | .supply => specific
  | .sale => sale
  | .obligation => .resolved ⟨314,12⟩
  | _ => .missing

theorem test_rank :
    search (sparse (.resolved ⟨1,5⟩) (.resolved ⟨2,8⟩)) (hierarchy .supply) =
      .reached .supply (.resolved ⟨1,5⟩) ∧
    search (sparse .missing (.resolved ⟨2,8⟩)) (hierarchy .supply) =
      .reached .sale (.resolved ⟨2,8⟩) ∧
    search (sparse .missing .missing) (hierarchy .supply) =
      .reached .obligation (.resolved ⟨314,12⟩) ∧
    search (sparse .excluded .missing) (hierarchy .supply) = .reached .supply .excluded ∧
    search (sparse .unknown .missing) (hierarchy .supply) = .reached .supply .unknown ∧
    search (sparse .incompatible .missing) (hierarchy .supply) = .reached .supply .incompatible ∧
    search (fun _ => .missing) (hierarchy .supply) = .exhausted ∧
    search (fun t => if t == Tier.principles then .resolved ⟨6,2⟩ else .missing)
       (hierarchy .supply) = .reached .principles (.resolved ⟨6,2⟩) ∧
    search (fun t => if t == Tier.similar then .resolved ⟨6,1⟩ else .missing)
       (hierarchy .supply) = .reached .similar (.resolved ⟨6,1⟩) ∧
    combination (.resolved ⟨1,5⟩) (.resolved ⟨2,8⟩) = .competing ⟨1,5⟩ ⟨2,8⟩ := by decide

end Dogma.Priority
