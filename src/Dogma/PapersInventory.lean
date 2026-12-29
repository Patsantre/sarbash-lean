import Dogma.PapersBound
set_option autoImplicit false
namespace Dogma.Personal.Papers.Supplement
open Transfer Exceptions




inductive Inventory where
  | incomplete
  | absent (linked : Bond)
  | pledge (linked : Bond) (id : Key)
  | other (linked : Bond) (id : Key)
  deriving Repr, DecidableEq
inductive Answer where
  | inquire
  | mismatch
  | noSubject
  | displaced
  | due (amountLeft : Nat)
  deriving Repr, DecidableEq

def checkList (f : Fund) : Inventory → Except Answer Key
  | .incomplete => .error .inquire
  | .absent debt => .error (if debt=f.primary.b ∧ f.primary.terms.security=none
      then .noSubject else .mismatch)
  | .pledge debt key => if debt=f.primary.b ∧ f.primary.terms.security=some key
      then .ok key else .error .mismatch
  | .other debt key => if debt=f.primary.b ∧ f.primary.terms.security=none
      then .ok key else .error .mismatch

theorem linked_iff (f i k) : checkList f i=.ok k ↔
    (i=.pledge f.primary.b k ∧ f.primary.terms.security=some k) ∨
    (i=.other f.primary.b k ∧ f.primary.terms.security=none) := by
  cases i <;> simp [checkList]
  all_goals split <;> simp_all
  rintro h rfl
  exact (by assumption : _ → ¬_) h

def creditFor (z : Result) (f : Fund) (t : Moment) (k : Key) (a : Act) :=
  if a.byParty=f.i.creditor && a.toParty=f.i.surety && a.category==.accessory &&
      a.key==k && z.date.earlier a.when && a.when.through t && decide (a.quantity≤z.successor.units)
    then a.quantity else 0

theorem credit_iff (z f t k a n) (pos : 0<n) :
    creditFor z f t k a=n ↔
    a.byParty=f.i.creditor ∧ a.toParty=f.i.surety ∧ a.category=.accessory ∧ a.key=k ∧
      z.date.earlier a.when=true ∧ a.when.through t=true ∧ a.quantity≤z.successor.units ∧
      a.quantity=n := by
  unfold creditFor
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  · simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2]
  · simp only [Nat.ne_of_lt pos,false_iff]
    exact fun ⟨u,v,w,x,y,a,b,_⟩ => h ⟨u,v,w,x,y,a,b⟩

def inspect (r : Exceptions.Reading) (f : Fund) (xs : List Clause) (t : Moment)
    (i : Inventory) (a : Act) (z : Result) : Answer :=
  match checkList f i with
  | .error u => u
  | .ok k =>
    match retains r f.i .documents xs with
    | none => .inquire
    | some false => .displaced
    | some true => .due (z.successor.units-creditFor z f t k a)

def verify (r : Exceptions.Reading) (f : Fund) (x : Volume.Claim) (p : Parts)
    (xs : List Clause) (t : Moment) (i : Inventory) (a : Act) :=
  (convey r f x p xs t).map (fun z => (z.successor.units,inspect r f xs t i a z))

theorem separate (r f x p xs t i a) :
    (verify r f x p xs t i a).map Prod.fst =
     (convey r f x p xs t).map (fun z => z.successor.units) := by
  cases h : convey r f x p xs t <;> simp [verify,h]

theorem issued_iff (r f x p xs t i a n d) :
    verify r f x p xs t i a=some (n,.due d) ↔
    ∃ z k, convey r f x p xs t=some z ∧ n=z.successor.units ∧ checkList f i=.ok k ∧
      retains r f.i .documents xs=some true ∧ creditFor z f t k a + d=n := by
  cases h : convey r f x p xs t
  · simp [verify,h]
  rename_i z
  cases e : checkList f i with
  | error u =>
    have ne : u≠.due d := by
      intro eq; subst u
      cases i <;> simp [checkList] at e
      all_goals split at e <;> simp at e
    simp [verify,h,inspect,e,ne]
  | ok k =>
    have le : creditFor z f t k a≤z.successor.units := by
      unfold creditFor
      split <;> simp_all
    cases g : retains r f.i .documents xs with
    | none => simp [verify,h,inspect,e,g]
    | some b => cases b <;> simp [verify,h,inspect,e,g];omega

namespace Trials
open EvidenceTest
def run (f : Fund) (i : Inventory) (act : Act) (xs : List Clause := []) :=
  verify .literal f cost debt xs ⟨3,1⟩ i act
def letter (id n : Nat) := {send .accessory n with key:=id}
def pledge := Inventory.pledge (credit 40).primary.b 9

theorem oneFile :
    ask bare debt .accessory (send .receipt 40)=some (40,40) ∧
    run bare (.absent bare.primary.b) (send .receipt 40)=some (40,.noSubject) ∧
    run bare .incomplete (send .receipt 40)=some (40,.inquire) ∧
    run bare (.other bare.primary.b 7) (letter 7 40)=some (40,.due 0) ∧
    run (credit 40) (.absent bare.primary.b) (letter 9 40)=some (40,.mismatch) ∧
    run (credit 40) (.pledge {bare.primary.b with debtor:=5} 9) (letter 9 40)=some (40,.mismatch) ∧
    run (credit 40) pledge (letter 9 25)=some (40,.due 15) ∧
    run (credit 40) pledge (letter 9 40)=some (40,.due 0) ∧
    run (credit 40) pledge (letter 8 40)=some (40,.due 40) ∧
    run (credit 40) pledge {letter 9 40 with toParty:=5}=some (40,.due 40) ∧
    run (credit 40) pledge {letter 9 40 with category:=.endorsement}=some (40,.due 40) ∧
    run (credit 40) pledge {letter 8 40 with category:=.endorsement}=some (40,.due 40) ∧
    run (credit 40) pledge (letter 9 40) [pd .documents]=some (40,.displaced) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Personal.Papers.Supplement
