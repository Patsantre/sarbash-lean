import Dogma.ExchangeBoxCases


set_option autoImplicit false
namespace Dogma.Cession.Warranty.Classification

inductive Scope where | narrow | broad
  deriving Repr, DecidableEq
inductive Heading where | invalid | separateCondition
  deriving Repr, DecidableEq

def category (s : Scope) (c : Concern) :=
  match s,c with
  | .broad,_ | _,.foundational _ => Heading.invalid
  | _,_ => Heading.separateCondition

theorem classification (s c) : category s c=.invalid ↔
    s=.broad ∨ ∃ k, c=.foundational k := by
  cases s <;> cases c <;> simp [category]

structure Request where
  assignment : Move
  applicant : Person
  target : Person
  cause : Concern
  head : Heading
  deriving Repr, DecidableEq

def route (m : Move) (s : Scope) (v : Voice) (c : Concern) :=
  Request.mk m m.next (if category s c=.invalid then respondent v m else m.old) c (category s c)

def notes (m : Move) (fs : List Finding) (t seen : Nat) (agreed : List Key)
    (allowed : Bool) (s : Scope) (v : Voice) :=
  if m.date.day≤t ∧ t≤seen then
    (defects m fs t seen agreed allowed).map (route m s v)
  else []

theorem entry (m fs t seen agreed allowed s v r) :
    r∈notes m fs t seen agreed allowed s v ↔
    m.date.day≤t ∧ t≤seen ∧ ∃ x∈fs, reaches m t seen x=true ∧
      shift agreed allowed x.why=false ∧ r=route m s v x.why := by
  by_cases h : m.date.day≤t ∧ t≤seen
  · rw [notes,if_pos h]
    simp only [h.1,h.2,true_and,List.mem_map,appears]
    constructor
    · rintro ⟨c,⟨x,i,p,rfl,k⟩,rfl⟩
      exact ⟨x,i,p,k,rfl⟩
    · rintro ⟨x,i,p,k,rfl⟩
      exact ⟨_,⟨x,i,p,rfl,k⟩,rfl⟩
  · rw [notes,if_neg h]
    simp only [List.not_mem_nil,false_iff]
    exact fun x => h ⟨x.1,x.2.1⟩

theorem context (m fs t seen agreed allowed s r)
    (h : r∈notes m fs t seen agreed allowed s .context) :
    r.applicant=m.next ∧ r.target=m.old ∧ r.assignment=m ∧
    r.cause∈defects m fs t seen agreed allowed := by
  obtain ⟨_,_,x,i,p,k,rfl⟩ := (entry ..).mp h
  exact ⟨rfl,by simp [route,respondent],rfl,(appears ..).2 ⟨x,i,p,rfl,k⟩⟩

theorem identity (m s v c) :
    (route m s v c).target ≠ m.old ↔
    v=.printed ∧ m.debtor≠m.old ∧ (s=.broad ∨ ∃ k, c=.foundational k) := by
  rw [← classification]
  cases v <;> cases h : category s c <;> simp [h,route,respondent]

theorem accounted (m : Move) (fs t seen agreed allowed s v c)
    (d : m.date.day≤t) (p : t≤seen) :
    route m s v c ∈ notes m fs t seen agreed allowed s v ↔
      c ∈ defects m fs t seen agreed allowed := by
  rw [entry,appears]
  constructor
  · rintro ⟨_,_,x,i,k,f,w⟩
    have j : c=x.why := congrArg Request.cause w
    exact ⟨x,i,k,j.symm,by rwa [j]⟩
  · rintro ⟨x,i,k,rfl,g⟩
    exact ⟨d,p,x,i,k,g,rfl⟩

theorem due {m policy v a p w l t seen fs xs r d}
    (h : Return.claim m policy v a p w l t seen fs xs=.due r d)
    (s : Scope) :
    route m s .context policy.priceLoss ∈ notes m fs t seen policy.accepted policy.allowed s .context ∧
      (route m s .context policy.priceLoss).target=m.old ∧
      (route m s .context policy.priceLoss).applicant=m.next := by
  obtain ⟨_,_,_,e,j,k,_⟩ := (Return.due_iff ..).mp h
  have u := (accounted _ _ _ _ _ _ s .context _ j k).mpr e
  have g := context _ _ _ _ _ _ _ _ u
  exact ⟨u,g.2.1,g.1⟩
end Dogma.Cession.Warranty.Classification
