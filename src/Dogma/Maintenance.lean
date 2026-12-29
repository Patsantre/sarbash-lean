import Dogma.CurrencyGap
import Dogma.AmountTerms




set_option autoImplicit false
namespace Dogma.Maintenance

inductive Kind where | ordinary | loan | sequestration | injury | life | rent | other
  deriving Repr, DecidableEq
structure Purpose where
  kind : Kind
  support : Bool
  special : Bool
  deriving Repr, DecidableEq

def directed (p : Purpose) :=
  p.support || p.special || p.kind == .loan || p.kind == .sequestration

inductive Criterion where | direct | broad
  deriving Repr, DecidableEq
inductive Initiative where | automatic | creditor | debtor
  deriving Repr, DecidableEq

structure Reading where
  scope : Criterion := .direct
  act : Initiative := .automatic
  deriving Repr, DecidableEq

structure Facts where
  bond : Bond
  citizen : Bool
  purpose : Purpose
  laterUse : Nat
  oldIndex : Nat
  newIndex : Nat
  legallyEstablished : Evidence
  differentLaw : Evidence
  waiver : Bool
  creditorAct : Bool
  debtorAct : Bool
  deriving Repr, DecidableEq

def chosen (r : Reading) (f : Facts) :=
  match r.scope with
  | .direct => f.purpose.support
  | .broad => directed f.purpose

def initiated (r : Reading) (f : Facts) :=
  match r.act with
  | .automatic => true
  | .creditor => f.creditorAct
  | .debtor => f.debtorAct

def subject (r : Reading) (f : Facts) :=
  f.citizen && f.bond.conduct == .doAct && Foreign.money f.bond.object && chosen r f

def Subject (r : Reading) (f : Facts) :=
  f.citizen = true ∧ f.bond.conduct = .doAct ∧ (∃ k, f.bond.object = .money k) ∧
    ((r.scope = .direct ∧ f.purpose.support = true) ∨
      (r.scope = .broad ∧ (f.purpose.support = true ∨ f.purpose.special = true ∨
        f.purpose.kind = .loan ∨ f.purpose.kind = .sequestration)))

theorem subject_iff (r : Reading) (f : Facts) : subject r f = true ↔ Subject r f := by
  cases r with
  | mk a b => cases a <;> simp [Subject,subject,chosen,directed,Foreign.money_iff,and_assoc,or_assoc]

def scale (f : Facts) : Scale := ⟨f.newIndex,f.oldIndex⟩

inductive Answer where
  | outside | specialLaw | factsMissing | noIncrease | noAct | precision | increased (newSum : Nat)
  deriving Repr, DecidableEq

def calculate (r : Reading) (f : Facts) : Answer :=
  if !subject r f then .outside
  else if f.differentLaw == .yes then .specialLaw
  else if f.differentLaw != .no || f.legallyEstablished != .yes ||
      f.oldIndex == 0 || f.newIndex == 0 || f.bond.units == 0 ||
      f.bond.debtor == f.bond.creditor then .factsMissing
  else if f.newIndex ≤ f.oldIndex then .noIncrease
  else if !initiated r f then .noAct
  else match (scale f).exact f.bond.units with
  | some x => .increased x
  | none => .precision

def Enhanced (r : Reading) (f : Facts) (x : Nat) :=
  Subject r f ∧ f.differentLaw = .no ∧ f.legallyEstablished = .yes ∧
  0 < f.oldIndex ∧ 0 < f.bond.units ∧ f.oldIndex < f.newIndex ∧
  (r.act = .creditor → f.creditorAct = true) ∧
  (r.act = .debtor → f.debtorAct = true) ∧
  f.bond.debtor ≠ f.bond.creditor ∧ x*f.oldIndex = f.bond.units*f.newIndex

theorem initiated_iff (r : Reading) (f : Facts) : initiated r f = true ↔
    (r.act = .creditor → f.creditorAct = true) ∧ (r.act = .debtor → f.debtorAct = true) := by
  unfold initiated
  cases r.act <;> simp

theorem increased_iff (r : Reading) (f : Facts) (x : Nat) :
    calculate r f = .increased x ↔ Enhanced r f x := by
  have val : (scale f).exact f.bond.units = some x ↔
      0 < f.oldIndex ∧ x*f.oldIndex = f.bond.units*f.newIndex := Scale.exact_iff _ _ _
  unfold calculate Enhanced
  constructor
  · intro h
    repeat' first | split at h | cases h
    all_goals simp only [Bool.not_eq_true',Bool.not_eq_false,beq_iff_eq,bne_iff_ne,
      Bool.or_eq_true,not_or] at *
    all_goals
      have hs : subject r f = true := by cases u : subject r f <;> simp_all
      have si : initiated r f = true := by cases u : initiated r f <;> simp_all
      obtain ⟨c,d⟩ := (initiated_iff _ _).mp si
      simp_all [subject_iff,Nat.pos_iff_ne_zero]
  · rintro ⟨a,b,c,d,e,g,h,i,different,j⟩
    have m := (initiated_iff _ _).mpr ⟨h,i⟩
    have t := (subject_iff _ _).mpr a
    simp [b,c,different,Nat.ne_of_gt (Nat.lt_trans d g),Nat.ne_of_gt d,Nat.ne_of_gt e,Nat.not_le_of_gt g,m,t,val.mpr ⟨d,j⟩]

theorem raises {r : Reading} {f : Facts} {x : Nat} (h : calculate r f = .increased x) :
    f.bond.units < x := by
  obtain ⟨_,_,_,_,e,g,_,_,_,j⟩ := (increased_iff _ _ _).mp h
  have t := Nat.mul_lt_mul_of_pos_left g e
  rw [← j] at t
  by_cases u : f.bond.units < x
  · exact u
  · exact False.elim (Nat.not_le_of_lt t (Nat.mul_le_mul_right _ (Nat.le_of_not_gt u)))

theorem irrelevant (f : Facts) (use : Nat) (waiver c d : Bool) :
    calculate {} {f with laterUse:=use,waiver:=waiver,creditorAct:=c,debtorAct:=d} =
      calculate {} f := by rfl

def adjusted (r : Reading) (f : Facts) :=
  match calculate r f with
  | .increased n => some {f.bond with units:=n}
  | _ => none

theorem same_parties (r : Reading) (f : Facts) (b : Bond)
    (h : adjusted r f = some b) :
    b.debtor = f.bond.debtor ∧ b.creditor = f.bond.creditor ∧ b.key = f.bond.key ∧
    b.object = f.bond.object ∧ b.answer.byWhom = f.bond.creditor ∧
      b.answer.against = f.bond.debtor := by
  unfold adjusted at h
  split at h
  · cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases h

def support (n m : Nat) : Facts :=
  ⟨⟨8,17,1,.injury,10,20,.doAct,.money 1,n⟩,true,⟨.injury,true,true⟩,
   0,100,m,.yes,.no,false,false,false⟩

def f := support 100 110
def targeted := {f with purpose:=⟨.loan,false,true⟩,bond:={f.bond with basis:=.agreement}}
def rent := {f with purpose:=⟨.rent,true,true⟩,bond:={f.bond with basis:=.agreement}}

theorem illustration :
    calculate {} f = .increased 110 ∧
    calculate {} {f with waiver:=true} = .increased 110 ∧
    calculate {act:=.creditor} f = .noAct ∧
    calculate {act:=.debtor} {f with creditorAct:=true} = .noAct ∧
    calculate {} {f with differentLaw:=.yes} = .specialLaw ∧
    calculate {} {f with differentLaw:=.unknown} = .factsMissing ∧
    calculate {} {f with legallyEstablished:=.no} = .factsMissing ∧
    calculate {} {f with oldIndex:=0} = .factsMissing ∧
    calculate {} {f with citizen:=false} = .outside ∧
    calculate {} {f with bond:={f.bond with object:=.thing 3}} = .outside ∧
    calculate {} (support 100 90) = .noIncrease ∧
    calculate {} (support 100 100) = .noIncrease ∧
    calculate {} (support 50 101) = .precision ∧
    calculate {} targeted = .outside ∧
    calculate {scope:=.broad} targeted = .increased 110 ∧
    calculate {} {targeted with purpose:=⟨.sequestration,false,true⟩} = .outside ∧
    calculate {} rent = .increased 110 ∧
    calculate {} {rent with purpose:=⟨.rent,false,true⟩} = .outside ∧
    calculate {} {f with purpose:=⟨.life,true,true⟩} = .increased 110 := by
  repeat' first | apply And.intro | rfl

end Dogma.Maintenance
