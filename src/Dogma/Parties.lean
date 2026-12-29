import Dogma.Positions



set_option autoImplicit false
namespace Dogma.Parties

structure Side where
  one : Person
  others : List Person := []
  deriving Repr, DecidableEq

def Side.ids (s : Side) := s.one :: s.others
def Side.member (s : Side) (p : Person) := s.ids.any (· == p)
def Side.plural (s : Side) := s.others.any (· != s.one)

theorem member_iff (s : Side) (p : Person) :
    s.member p = true ↔ p ∈ s.ids := by simp [Side.member,List.any_eq_true]

theorem plural_iff (s : Side) :
    s.plural = true ↔ ∃ p ∈ s.ids, ∃ q ∈ s.ids, p ≠ q := by
  simp only [Side.plural,List.any_eq_true,bne_iff_ne,Side.ids]
  constructor
  · rintro ⟨p,h,d⟩
    exact ⟨p,List.mem_cons.mpr (.inr h),s.one,List.mem_cons.mpr (.inl rfl),d⟩
  · rintro ⟨p,hp,q,hq,d⟩
    by_cases b : p = s.one
    · subst p
      exact ⟨q,(List.mem_cons.mp hq).resolve_left (Ne.symm d),Ne.symm d⟩
    · exact ⟨p,(List.mem_cons.mp hp).resolve_left b,b⟩

inductive Association where | jointInjury | borrowing | another
  deriving Repr, DecidableEq

structure Group where
  payers : Side
  holders : Side
  formation : Association
  deriving Repr, DecidableEq

def shape (g : Group) := (g.payers.plural,g.holders.plural)

theorem represented (g : Group) : ∃ d k, g.payers.member d = true ∧
    g.holders.member k = true := by
  exact ⟨g.payers.one,g.holders.one,by simp [member_iff,Side.ids]⟩



def solidary (g : Group) : Evidence :=
  if g.payers.plural && g.formation == .jointInjury then .yes else .unknown

theorem joint_injury (g : Group) :
    solidary g = .yes ↔
      (∃ p ∈ g.payers.ids, ∃ q ∈ g.payers.ids, p ≠ q) ∧ g.formation = .jointInjury := by
  rw [←plural_iff]; simp [solidary]

def borrowers : Group := ⟨⟨10,[11]⟩,⟨20,[]⟩,.borrowing⟩
def syndicate : Group := {borrowers with holders := ⟨20,[21]⟩}
def damage : Group := ⟨⟨10,[]⟩,⟨20,[21]⟩,.jointInjury⟩
def several : Group := {damage with payers := ⟨10,[11]⟩}

theorem same_numbers :
    shape borrowers = (true,false) ∧ shape syndicate = (true,true) ∧
    shape damage = (false,true) ∧ shape several = (true,true) ∧
    solidary syndicate = .unknown ∧ solidary several = .yes ∧
    (Side.mk 10 [10]).plural = false := by decide

structure Plea where
  holder : Person
  debtor : Person
  invalid : Bool
  expired : Bool
  pleaded : Bool
  deriving Repr, DecidableEq

inductive Standing where
  | stranger | invalid | objectionOpen | objectionRaised | ordinary
  deriving Repr, DecidableEq

def state (g : Group) (k d : Person) (xs : List Plea) : Standing :=
  let localFacts := xs.filter (fun a => a.holder == k && a.debtor == d)
  if !(g.holders.member k && g.payers.member d) then .stranger
  else if localFacts.any Plea.invalid then .invalid
  else if localFacts.any Plea.expired then
    if localFacts.any Plea.pleaded then .objectionRaised else .objectionOpen
  else .ordinary

def Seen (xs : List Plea) (k d : Person) (f : Plea → Bool) :=
  ∃ x ∈ xs, x.holder = k ∧ x.debtor = d ∧ f x = true

theorem seen_iff (xs : List Plea) (k d : Person) (f : Plea → Bool) :
    ((xs.filter fun a => a.holder == k && a.debtor == d).any f = true) ↔ Seen xs k d f := by
  simp [List.any_eq_true,List.mem_filter,Seen,and_assoc]

open Classical in
theorem standing_iff (g : Group) (k d : Person) (xs : List Plea) (st : Standing) :
    state g k d xs = st ↔
    (if g.holders.member k && g.payers.member d then
       if Seen xs k d Plea.invalid then st = .invalid
       else if Seen xs k d Plea.expired then
         if Seen xs k d Plea.pleaded then st = .objectionRaised else st = .objectionOpen
       else st = .ordinary
     else st = .stranger) := by
  simp only [state,←seen_iff]
  cases (g.holders.member k && g.payers.member d) <;>
      simp only [Bool.not_true,Bool.not_false,if_true,if_false,Bool.false_eq_true]
  all_goals repeat' first | exact eq_comm | rfl | split

theorem unaffected (g : Group) (k d : Person) (xs : List Plea) (x : Plea)
    (diff : d ≠ x.debtor ∨ k ≠ x.holder) :
    state g k d (x::xs) = state g k d xs := by
  have no : (x.holder == k && x.debtor == d) = false := by
    rw [←Bool.not_eq_true, Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
    rintro ⟨h,t⟩
    exact diff.elim (fun a => a t.symm) (fun a => a h.symm)
  simp [state,List.filter,no]

theorem personal :
    state several 20 10 [⟨20,10,true,false,false⟩] = .invalid ∧
    state several 20 10 [⟨20,10,false,true,false⟩] = .objectionOpen ∧
    state several 20 10 [⟨20,10,false,true,true⟩] = .objectionRaised ∧
    state several 20 11 [⟨20,10,false,true,true⟩] = .ordinary ∧
    state several 21 10 [⟨20,10,true,false,false⟩] = .ordinary ∧
    state several 21 30 [] = .stranger := by decide

inductive Asset where | cash | securities | other
  deriving Repr,DecidableEq

inductive Receiver where | notary | court
  deriving Repr,DecidableEq

structure Dispute where
  first : Person
  second : Person
  evident : Bool
  obstructs : Bool
  subject : Asset
  courtRule : Bool
  deriving Repr,DecidableEq

def deposit (d : Dispute) (r : Receiver) :=
  d.first != d.second && d.evident && d.obstructs && d.subject != .other &&
    (r == .notary || d.courtRule)

theorem dispute_iff (d : Dispute) (r : Receiver) :
    deposit d r = true ↔
    d.first ≠ d.second ∧ d.evident = true ∧ d.obstructs = true ∧
      (d.subject = .cash ∨ d.subject = .securities) ∧
      (r = .court → d.courtRule = true) := by
  cases h : d.subject <;> cases r <;> simp [deposit,h,and_assoc]

def dispute : Dispute := ⟨20,30,true,true,.cash,false⟩

theorem obstacles :
    deposit dispute .notary = true ∧
    deposit {dispute with second := 20} .notary = false ∧
    deposit {dispute with evident := false} .notary = false ∧
    deposit {dispute with obstructs := false} .notary = false ∧
    deposit {dispute with subject := .other} .notary = false ∧
    deposit {dispute with subject := .securities} .notary = true ∧
    deposit dispute .court = false ∧
    deposit {dispute with courtRule := true} .court = true := by decide
end Dogma.Parties
