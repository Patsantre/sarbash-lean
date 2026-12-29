import Dogma.ReplacementCosts
import Dogma.BoundChoice
set_option autoImplicit false
namespace Dogma.Redress.Chattel
open Replacement

structure Claim where
  debt : Bond
  thing : Key
  title : Title
  individual : Bool
  defaulted : Bool
  terms : Key
  low : Moment
  high : Moment
  due : Moment
  filed : Option Moment
  deriving Repr, DecidableEq

structure File where
  debtor : Person
  thing : Key
  cut : Moment
  deriving Repr, DecidableEq

def live (f : File) (c : Claim) :=
  let b := c.debt
  b.debtor==f.debtor && b.debtor != b.creditor && b.units==1 && c.thing==f.thing && b.object==Object.thing f.thing &&
    b.conduct==Mode.doAct && under398 (.give c.thing c.title c.individual false) && c.defaulted
def Right (f : File) (c : Claim) :=
  let b := c.debt
  b.debtor=f.debtor ∧ b.debtor≠b.creditor ∧ b.units=1 ∧ c.thing=f.thing ∧ b.object=.thing f.thing ∧ b.conduct=.doAct ∧
    c.individual=true ∧ (c.title=.owner ∨ c.title=.economic ∨ c.title=.operational ∨ c.title=.rent)
    ∧ c.defaulted=true

theorem live_iff (f c) : live f c=true ↔ Right f c := by
  cases c with
  | mk b k r u d t l h s => cases r <;> simp [live,Right,under398,real,and_assoc]

def dates (f : File) (c : Claim) :=
  c.high.inside c.low f.cut &&
    match c.filed with | none => true | some u => u.inside c.high f.cut


def candidates (xs : List Claim) :=
  xs.filter fun x => xs.all (fun y => x.low.through y.high)

def Valid (xs : List Claim) (v : Claim → Moment) :=
  ∀ x ∈ xs, (v x).inside x.low x.high=true
def First (xs : List Claim) (v : Claim → Moment) (x : Claim) :=
  x ∈ xs ∧ ∀ y ∈ xs, (v x).through (v y)=true

theorem member (xs x) :
    x ∈ candidates xs ↔ x ∈ xs ∧ ∀ y ∈ xs, x.low.through y.high=true := by
  simp [candidates,List.mem_filter,List.all_eq_true]

theorem possible (xs x) (ok : ∀ y ∈ xs, y.low.through y.high=true) :
    x ∈ candidates xs ↔ ∃ v, Valid xs v ∧ First xs v x := by
  rw [member]
  constructor
  · rintro ⟨m,h⟩
    let v := fun y : Claim => if y=x then x.low else y.high
    refine ⟨v,?_,m,?_⟩
    · intro y n
      have k := ok y n
      by_cases e : y=x
      · subst y
        simp [v,Moment.inside,k,Moment.through]
        simpa [Moment.through] using k
      simp [v,Moment.inside,e,k,Moment.through]
      simpa [Moment.through] using k
    intro y n
    by_cases e : y=x
    · subst y; simp [v,Moment.through]
    simpa [v,e] using h y n
  rintro ⟨v,g,n,h⟩
  refine ⟨n,fun y m => ?_⟩
  exact Moment.inclusive (Bool.and_eq_true _ _ |>.mp (g x n)).1
    (Moment.inclusive (h y m) (Bool.and_eq_true _ _ |>.mp (g y m)).2)

def filedFirst (xs : List Claim) :=
  xs.filter fun x =>
    match x.filed with
    | none => false
    | some t => xs.all fun y => match y.filed with | none => true | some u => t.through u
theorem suit (xs x) : x ∈ filedFirst xs ↔ x ∈ xs ∧
    ∃ t, x.filed=some t ∧ ∀ y ∈ xs, ∀ u, y.filed=some u → t.through u=true := by
  cases h : x.filed with
  | none => simp [filedFirst,List.mem_filter,h]
  | some t =>
    simp [filedFirst,List.mem_filter,h,List.all_eq_true]
    intro _
    constructor
    · intro u y m s f
      simpa [f] using u y m
    · intro u y m
      cases f : y.filed with
      | none => rfl
      | some s => exact u y m s f

def only (xs : List Claim) (p : Person) := !xs.isEmpty && xs.all (fun x => x.debt.creditor==p)
theorem sole (xs p) : only xs p=true ↔ xs≠[] ∧ ∀ c ∈ xs, c.debt.creditor=p := by
  cases xs <;> simp [only,List.all_eq_true,List.isEmpty]

theorem one (xs p q) (a : only xs p=true) (b : only xs q=true) : p=q := by
  cases xs with
  | nil => simp [only,List.isEmpty] at a
  | cons x xs =>
    exact ((sole ..).mp a |>.2 x (by simp)).symm.trans ((sole ..).mp b |>.2 x (by simp))

inductive ProofState where | pending | impossible deriving DecidableEq, Repr
inductive Why where | creation | suit deriving DecidableEq, Repr

def priority (k : ProofState) (xs : List Claim) (p : Person) : Option Why :=
  let cs := candidates xs
  if only cs p then some .creation else
    if k==.impossible && cs.any (fun x => x.debt.creditor==p) &&
      only (filedFirst cs) p then some .suit else none

theorem created (k xs p) : priority k xs p=some .creation ↔
    candidates xs≠[] ∧ ∀ x ∈ candidates xs, x.debt.creditor=p := by
  rw [← sole]
  unfold priority
  simp only
  split <;> simp_all

theorem sued (k xs p) : priority k xs p=some .suit ↔
    only (candidates xs) p=false ∧ k=.impossible ∧
    (∃ x ∈ candidates xs, x.debt.creditor=p) ∧ only (filedFirst (candidates xs)) p=true := by
  by_cases h : only (candidates xs) p=true <;>
    simp [priority,h,List.any_eq_true,and_assoc]
  intro _
  constructor
  · rintro ⟨x,m,z,h⟩
    exact ⟨⟨x,m,z⟩,h⟩
  rintro ⟨⟨x,m,z⟩,h⟩
  exact ⟨x,m,z,h⟩

theorem unique (k xs p q i j) (a : priority k xs p=some i)
    (b : priority k xs q=some j) : p=q := by
  cases i <;> cases j
  · exact one _ _ _ ((sole ..).mpr ((created ..).mp a)) ((sole ..).mpr ((created ..).mp b))
  · obtain ⟨_,_,⟨x,m,h⟩,_⟩ := (sued ..).mp b
    exact (((created ..).mp a).2 x m).symm.trans h
  · obtain ⟨_,_,⟨x,m,h⟩,_⟩ := (sued ..).mp a
    exact h.symm.trans (((created ..).mp b).2 x m)
  exact one _ _ _ ((sued ..).mp a).2.2.2 ((sued ..).mp b).2.2.2



def ranking (k : ProofState) (xs : List Claim) : Option (Claim × Why) :=
  let cs := candidates xs
  match cs with
  | [x] => some (x,.creation)
  | _ =>
    if k=ProofState.impossible then
      match filedFirst cs with
      | [y] => some (y,.suit)
      | _ => none
    else none
def single (xs : List Claim) := ∃ x, xs=[x]
def Chosen (k : ProofState) (xs : List Claim) (x : Claim) : Why → Prop
  | .creation => candidates xs=[x]
  | .suit => ¬single (candidates xs) ∧ k=.impossible ∧ filedFirst (candidates xs)=[x]
theorem ranked (k xs x w) : ranking k xs=some (x,w) ↔ Chosen k xs x w := by
  cases h : candidates xs with
  | nil =>
    cases k <;> cases w <;> simp [ranking,h,Chosen,filedFirst]
  | cons y ys =>
    cases ys with
    | nil => cases w <;> simp [ranking,h,Chosen,single]
    | cons z zs =>
      cases k <;> cases w <;> simp [ranking,h,Chosen,single] <;>
        cases filedFirst (y::z::zs) with
        | nil => simp
        | cons a as => cases as <;> simp
def byClaim (k : ProofState) (xs : List Claim) (x : Claim) :=
  (ranking k xs).bind fun z => if z.1=x then some z.2 else none
theorem byClaim_iff (k xs x w) : byClaim k xs x=some w ↔ Chosen k xs x w := by
  rw [← ranked]
  cases h : ranking k xs with
  | none => simp [byClaim,h]
  | some a => cases a; simp [byClaim,h]
theorem sameRight (k xs x y i j) (a : byClaim k xs x=some i) (b : byClaim k xs y=some j) :
    x=y ∧ i=j := by
  rw [byClaim_iff,← ranked] at a b
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

end Dogma.Redress.Chattel
