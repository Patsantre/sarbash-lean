import Dogma.PartnerPactRisk

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactQuorum




structure Target where
  paper : Key
  move : Move
  right : Right
  amount : Nat
  deriving Repr, DecidableEq

inductive Role where
  | give | take | vote
  deriving Repr, DecidableEq

structure Mark where
  target : Target
  role : Role
  person : Person
  time : Moment
  deriving Repr, DecidableEq

def Witness (x : Target) (s : List Mark) (r : Role) (p : Person) :=
  ∃ a ∈ s, a.target = x ∧ a.role = r ∧ a.person = p ∧
    (a.time.day < x.move.date.day ∨
      a.time.day = x.move.date.day ∧ a.time.pos ≤ x.move.date.pos)

def has (x : Target) (s : List Mark) (r : Role) (p : Person) :=
  s.any fun a => a.target == x && a.role == r && a.person == p && a.time.through x.move.date

theorem has_iff (x s r p) : has x s r p = true ↔ Witness x s r p := by
  simp [has,Witness,List.any_eq_true,Moment.through_iff,and_assoc]

def bargain (x : Target) (s : List Mark) : Bargain :=
  ⟨x.move.old,x.move.next,has x s .give x.move.old,has x s .take x.move.next,x.amount⟩

def Both (x : Target) (s : List Mark) :=
  Witness x s .give x.move.old ∧ Witness x s .take x.move.next

theorem signed_iff (x s) : signed x.move (bargain x s) = true ↔ Both x s := by
  simp [signed,bargain,Both,has_iff]

def Mark.approval (a : Mark) : Approval := ⟨a.target.move,a.person,a.time,false⟩



def approvals (x : Target) (s : List Mark) :=
  (s.filter fun a => a.role == .vote && a.target == x).map Mark.approval

theorem vote_iff (x s p) :
    PartnerPact.Assent x.move (approvals x s) p ↔ Witness x s .vote p := by
  constructor
  · rintro ⟨b,i,_,who,t⟩
    obtain ⟨a,k,rfl⟩ := List.mem_map.mp i
    obtain ⟨j,u⟩ := List.mem_filter.mp k
    simp only [Bool.and_eq_true,beq_iff_eq] at u
    obtain ⟨r,h⟩ := u
    exact ⟨a,j,h,r,who,(Moment.through_iff ..).mp t⟩
  · rintro ⟨a,j,h,r,w,t⟩
    exact ⟨a.approval,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨j,by simp [h,r]⟩,rfl⟩,
      congrArg Target.move h,w,(Moment.through_iff ..).mpr t⟩

theorem yes_iff (x s p) :
    yes x.move p x.move.date (approvals x s) = true ↔ Witness x s .vote p :=
  (PartnerPact.vote_iff ..).trans (vote_iff ..)

theorem no_reuse {x y s r p} (diff : x ≠ y)
    (only : ∀ a ∈ s, a.role = r → a.target = x) : ¬ Witness y s r p := by
  rintro ⟨a,i,h,k,_⟩
  exact diff ((only a i k).symm.trans h)




structure Quota where
  pool : List Person := []
  minimum : Nat := 0
  total : Nat := 0
  required : List Person := []
  deriving Repr, DecidableEq

def Eligible (xs ps : List Person) :=
  Many.Distinct ps ∧ ∀ p ∈ ps, p ∈ xs

def eligible (xs ps : List Person) :=
  Many.distinct ps && ps.all fun p => decide (p ∈ xs)

def LegalList (xs : List Person) (q : Quota) :=
  Eligible xs q.pool ∧ Eligible xs q.required ∧
    q.minimum ≤ q.pool.length ∧ q.total ≤ xs.length

def wellFormed (xs : List Person) (q : Quota) :=
  eligible xs q.pool && eligible xs q.required &&
    decide (q.minimum ≤ q.pool.length ∧ q.total ≤ xs.length)

theorem wellFormed_iff (xs q) : wellFormed xs q = true ↔ LegalList xs q := by
  simp [wellFormed,LegalList,eligible,Eligible,Many.distinct_iff,List.all_eq_true,and_assoc]



def Enough (P : Person → Prop) (xs : List Person) (n : Nat) :=
  ∃ ys : List Person, Many.Distinct ys ∧ n ≤ ys.length ∧ ∀ p ∈ ys, p ∈ xs ∧ P p

def Support (P : Person → Prop) (xs : List Person) (q : Quota) :=
  Enough P q.pool q.minimum ∧ Enough P xs q.total ∧ ∀ p ∈ q.required, P p

def tally (v : Person → Bool) (xs : List Person) (q : Quota) :=
  decide (q.minimum ≤ (q.pool.filter v).length) &&
  decide (q.total ≤ (xs.filter v).length) && q.required.all v

theorem filtered {xs : List Person} (d : Many.Distinct xs) (v : Person → Bool) :
    Many.Distinct (xs.filter v) := by
  induction d with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.filter_cons]
    split
    · exact .cons (fun e => h (List.mem_filter.mp e).1) ih
    exact ih

private theorem omit {p : Person} {xs : List Person} (i : p ∈ xs) :
    (xs.filter (· != p)).length < xs.length := by
  have bound (ys : List Person) : (ys.filter (· != p)).length ≤ ys.length := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons a ys ih =>
      rw [List.filter_cons]
      split <;> simp only [List.length_cons] <;> omega
  induction xs with
  | nil => cases i
  | cons a xs ih =>
    rw [List.filter_cons]
    split
    · next h =>
      have u := ih ((List.mem_cons.mp i).resolve_left (Ne.symm ((bne_iff_ne ..).mp h)))
      simp only [List.length_cons]; omega
    · have u := bound xs
      simp only [List.length_cons]; omega

theorem distinct_le {ys xs : List Person} (d : Many.Distinct ys)
    (h : ∀ p ∈ ys, p ∈ xs) : ys.length ≤ xs.length := by
  induction d generalizing xs with
  | nil => exact Nat.zero_le _
  | @cons a ys fresh _ ih =>
    have smaller := omit (h a (by simp))
    have u : ys.length ≤ (xs.filter (· != a)).length := by
      apply ih
      intro p i
      exact List.mem_filter.mpr ⟨h p (by simp [i]),(bne_iff_ne ..).mpr (fun e => fresh (e ▸ i))⟩
    simp only [List.length_cons]; omega

theorem count_iff {v : Person → Bool} {P : Person → Prop}
    (e : ∀ p, v p = true ↔ P p) {xs : List Person} (d : Many.Distinct xs) (n : Nat) :
    n ≤ (xs.filter v).length ↔ Enough P xs n := by
  constructor
  · exact fun h => ⟨_,filtered d v,h,fun p i =>
      ⟨(List.mem_filter.mp i).1,(e p).mp (List.mem_filter.mp i).2⟩⟩
  · rintro ⟨ys,u,h,k⟩
    exact Nat.le_trans h (distinct_le u fun p i =>
      List.mem_filter.mpr ⟨(k p i).1,(e p).mpr (k p i).2⟩)

theorem tally_iff {v : Person → Bool} {P : Person → Prop}
    (e : ∀ p, v p = true ↔ P p) {xs q} (d : Many.Distinct xs) (u : LegalList xs q) :
    tally v xs q = true ↔ Support P xs q := by
  simp only [tally,Support,Bool.and_eq_true,decide_eq_true_eq,count_iff e u.1.1,
    count_iff e d,List.all_eq_true,e,and_assoc]

theorem zero (P xs) : Enough P xs 0 :=
  ⟨[],.nil,Nat.le_refl _,by simp⟩

theorem one (P xs) : Enough P xs 1 ↔ ∃ p ∈ xs, P p := by
  constructor
  · rintro ⟨_ | ⟨p,ps⟩,_,h,u⟩
    · cases h
    exact ⟨p,u p (by simp)⟩
  · rintro ⟨p,i,w⟩
    exact ⟨[p],.cons (by simp) .nil,Nat.le_refl _,by simpa using And.intro i w⟩

end Dogma.Cession.Votes.PactQuorum
