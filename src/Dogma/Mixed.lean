import Dogma.FaultIntent
import Dogma.CompetingCreditors
set_option autoImplicit false
namespace Dogma.Redress.Shared

inductive Motion where | neither | may | must deriving DecidableEq, Repr
inductive Omission where | objective | fault deriving DecidableEq, Repr
inductive Risk where | corresponding | permissive deriving DecidableEq, Repr
structure Policy where
  omitted : Omission
  risk : Risk
  deriving DecidableEq, Repr
structure Facts where
  debtorCaused : Bool
  creditorCaused : Bool
  blame : Evidence
  grewThroughCreditor : Bool
  reasonable : Bool
  skipped : Bool
  couldPrevent : Bool
  priorDuty : Bool
  deriving DecidableEq, Repr

def joint (a : Facts) (blame : Bool) := a.debtorCaused && a.creditorCaused && blame
def later (v : Policy) (a : Facts) (blame : Bool) :=
  (a.grewThroughCreditor && blame) ||
    (a.reasonable && a.skipped && a.couldPrevent && (v.omitted==Omission.objective || blame))

def required (v : Policy) (businessRisk : Bool) (a : Facts) (culpable : Bool) :=
  joint a culpable && (!businessRisk || v.risk==Risk.corresponding)


structure Episodes where
  breach : Bool
  growth : Bool
  omission : Bool
  deriving Repr, DecidableEq

def Episodes.fits (c : Episodes) (a : Facts) (g o : Evidence) :=
  a.blame.allows c.breach && g.allows c.growth && o.allows c.omission

def splitPower (v : Policy) (r : Bool) (a : Facts) (c : Episodes) : Motion :=
  if required v r a c.breach then .must
  else if joint a c.breach || (a.grewThroughCreditor && c.growth) ||
     (a.reasonable && a.skipped && a.couldPrevent && (v.omitted==.objective || c.omission))
  then .may else .neither

theorem both (v r a c) : splitPower v r a c=.must ↔
    a.debtorCaused=true ∧ a.creditorCaused=true ∧ c.breach=true ∧
      (r=false ∨ v.risk=.corresponding) := by
  have law (x y : Bool) :
      (if x then Motion.must else if y then Motion.may else Motion.neither)=.must ↔ x=true := by
    cases x <;> cases y <;> decide
  rw [splitPower,law]
  simp [required,joint,and_assoc]
theorem laterChoice (v r a c) : splitPower v r a c=.may ↔
    required v r a c.breach=false ∧ (joint a c.breach=true ∨
      (a.grewThroughCreditor=true ∧ c.growth=true) ∨
      a.reasonable=true ∧ a.skipped=true ∧ a.couldPrevent=true ∧ (v.omitted=.objective ∨ c.omission=true)) := by
  have law (x y : Bool) :
      (if x then Motion.must else if y then Motion.may else Motion.neither)=.may ↔ x=false ∧ y=true := by
    cases x <;> cases y <;> decide
  rw [splitPower,law]
  simp [and_assoc,or_assoc]

def allEpisodes : List Episodes :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]
theorem exhaustive (e : Episodes) : e ∈ allEpisodes := by
  rcases e with ⟨b,g,o⟩
  cases b <;> cases g <;> cases o <;> decide

def alternatives (v r a g o) :=
  (allEpisodes.filter fun c => c.fits a g o).map (splitPower v r a)

theorem alternatives_iff (v r a g o m) : m ∈ alternatives v r a g o ↔
    ∃ c, a.blame.allows c.breach=true ∧ g.allows c.growth=true ∧ o.allows c.omission=true ∧
     splitPower v r a c=m := by
  simp [alternatives,List.mem_map,List.mem_filter,exhaustive,Episodes.fits,and_assoc]


def power (v : Policy) (risk : Bool) (a : Facts) (c : Bool) :=
  if required v risk a c then Motion.must
  else if joint a c || later v a c then Motion.may else Motion.neither

theorem uniform (v r a c) : power v r a c=splitPower v r a ⟨c,c,c⟩ := by
  simp only [power,splitPower,later,Bool.or_assoc]

def options (v risk) (a : Facts) := a.blame.options.map (power v risk a)

theorem exact (v risk a m) : m ∈ options v risk a ↔
    ∃ c, a.blame.allows c=true ∧ power v risk a c=m := by
  simp [options,List.mem_map,Evidence.option_iff]

theorem required_iff (v r a c) : power v r a c=.must ↔
    a.debtorCaused=true ∧ a.creditorCaused=true ∧ c=true ∧
      (r=false ∨ v.risk=.corresponding) := by
  have law (x y : Bool) :
      (if x then Motion.must else if y then Motion.may else Motion.neither)=.must ↔ x=true := by
    cases x <;> cases y <;> decide
  rw [power,law]
  simp [required,joint,and_assoc]
theorem optional_iff (v r a c) : power v r a c=.may ↔
    required v r a c=false ∧ (joint a c=true ∨
      (a.grewThroughCreditor=true ∧ c=true) ∨
      a.reasonable=true ∧ a.skipped=true ∧ a.couldPrevent=true ∧ (v.omitted=.objective ∨ c=true)) := by
  have law (x y : Bool) :
      (if x then Motion.must else if y then Motion.may else Motion.neither)=.may ↔ x=false ∧ y=true := by
    cases x <;> cases y <;> decide
  rw [power,law]
  simp [later,and_assoc,or_assoc]
theorem noDuty (v r a c k) : power v r {a with priorDuty:=k} c=power v r a c := rfl



def accepts (m : Motion) (base prior left : Nat) :=
  decide (prior+left≤base) &&
    match m with
    | .neither => prior+left==base
    | .may => true
    | .must => decide (0<left ∧ left<base)

def Valid (m : Motion) (base prior left : Nat) :=
  prior+left≤base ∧ (m=.neither → prior+left=base) ∧ (m=.must → 0<left ∧ left<base)

theorem valid_iff (m b p l) : accepts m b p l=true ↔ Valid m b p l := by
  cases m <;> simp [accepts,Valid]

def possible (v r a base prior) :=
  (throughZero base).filter fun l => (options v r a).any (fun m => accepts m base prior l)
theorem possible_iff (v r a b p l) : l ∈ possible v r a b p ↔
    ∃ c, a.blame.allows c=true ∧ Valid (power v r a c) b p l := by
  simp only [possible,List.mem_filter,throughZero_iff,List.any_eq_true,exact,valid_iff]
  constructor
  · rintro ⟨_,m,⟨c,h,rfl⟩,q⟩; exact ⟨c,h,q⟩
  rintro ⟨c,h,q⟩
  exact ⟨by have := q.1; omega,_,⟨c,h,rfl⟩,q⟩

structure Figures where
  further : Nat
  unpaid : Nat
  excess : Nat
  deriving Repr, DecidableEq
def account (b p l paid : Nat) : Figures := ⟨b-p-l,l-paid,paid-l⟩
theorem conserved (m b p l paid) (h : Valid m b p l) :
    let x := account b p l paid
    b = p + x.further + min l paid + x.unpaid ∧
    paid = min l paid + x.excess := by
  have := h.1
  simp only [account]; omega

inductive Outcome where | awaiting | finer | inconsistent | decided (result : Figures) deriving DecidableEq, Repr
structure Decision where
  amount : Nat
  left : Nat
  known : Moment
  deriving Repr, DecidableEq
def tooCoarse (m : Motion) (b p : Nat) (d : Decision) :=
  m==.must && b==1 && p==0 && d.amount==b && decide (d.left≤b)
theorem needUnit (b : Nat) :
    (∃ l, Valid .must b 0 l) ↔ 2≤b := by
  simp [Valid]
  constructor
  · rintro ⟨l,_,_,_⟩;omega
  intro h;exact ⟨1,by omega,by omega,by omega⟩
def assess (m : Motion) (b p paid : Nat) (t : Moment) (d : Decision) :=
  if !d.known.through t then Outcome.awaiting else
  if tooCoarse m b p d then .finer else
  if d.amount==b && accepts m b p d.left then .decided (account b p d.left paid) else .inconsistent
theorem assessment (m b p paid t d z) :
    assess m b p paid t d=.decided z ↔ d.known.through t=true ∧ d.amount=b ∧
    Valid m b p d.left ∧ account b p d.left paid=z := by
  have law (q : Bool) (x : Figures) :
      (if q then Outcome.decided x else Outcome.inconsistent)=.decided z ↔ q=true ∧ x=z := by
    cases q <;> simp
  cases k : tooCoarse m b p d
  · cases h : d.known.through t <;> simp [assess,h,k,law,valid_iff,and_assoc]
  simp only [tooCoarse,Bool.and_eq_true,beq_iff_eq] at k
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,a⟩,w⟩ := k
  have q : ¬Valid .must 1 0 d.left := fun u => by
    have := (needUnit 1).mp ⟨_,u⟩
    omega
  cases h : d.known.through t <;> simp [assess,h,tooCoarse,q,a,show d.left≤1 from of_decide_eq_true w]

theorem outsideScale (m b p paid t d) (excess : b<d.left) (known : d.known.through t=true) :
    assess m b p paid t d=.inconsistent := by
  have bad : ¬Valid m b p d.left := by cases m <;> simp [Valid] <;> omega
  simp [assess,tooCoarse,known,Nat.not_le.mpr excess,valid_iff,bad]

end Dogma.Redress.Shared
