import Dogma.PledgeTerms





set_option autoImplicit false

namespace Dogma.Personal.Volume.PledgeTerms

open Bill (Findings)
open Dogma.Injury

structure Litigation where
  filed : Moment
  claimant : Person
  defendant : Person
  recipient : Person
  costKey : Key
  expenses : Nat
  due : Bool
  deriving DecidableEq, Repr




structure Facts where
  subject : Bond
  beneficiary : Person
  known : Moment
  creditKey : Key
  creditDue : Bool
  credit : Nat
  liable : Evidence
  law : Evidence
  pact : Evidence
  penaltyKey : Key
  penalty : Nat
  reduction : Nat
  extra : Option Selection.Source
  losses : List Value.Line
  avoidable : Nat
  removed : Nat
  suit : Option Litigation
  deriving DecidableEq

def resolved (v : Evidence) := v == .yes || v == .no



def select (b : Bond) : Option Selection.Source → Option Combination
  | none => some .offset
  | some z =>
    if z.deal==b.deal && z.affected==b.key && z.applies==.yes && z.form==.cumulative
    then some (.above z.basis) else none

def Authority (b : Bond) (src : Option Selection.Source) (k : Combination) : Prop :=
  match src with
  | none => k=.offset
  | some z => z.deal=b.deal ∧ z.affected=b.key ∧ z.applies=.yes ∧
              z.form=.cumulative ∧ k=.above z.basis

theorem selection (b z k) : select b z=some k ↔ Authority b z k := by
  cases z <;> simp [select,Authority,eq_comm (b:=k),and_assoc]

theorem exceptional (b z u) (h : select b z=some (.above u)) :
    Obligations.Damages.PenaltyRecovery.Kind.cumulative ∈ Selection.types b z := by
  cases z with
  | none => simp [select] at h
  | some x =>
    obtain ⟨d,m,v,g,_⟩ := (selection ..).mp h
    exact (Selection.effective _ _ _ (by decide)).mpr ⟨d,m,by rw [v];rfl,g⟩

def caseOK (b : Bond) (t : Moment) (x : Litigation) :=
  x.claimant==b.creditor && x.defendant==b.debtor && x.recipient==b.creditor &&
  x.filed.through t

def charges (x : Facts) := (x.suit.map fun y => if y.due then y.expenses else 0).getD 0

def reservedKeys (x : Facts) :=
  x.subject.key :: x.creditKey :: x.penaltyKey :: (x.suit.map (fun y => [y.costKey])).getD []

def admissible (b : Bond) (t : Moment) (x : Facts) (h : Nat) :=
  x.subject==b && x.beneficiary==b.creditor && x.known.through t &&
  resolved x.liable && resolved x.law && resolved x.pact &&
  x.suit.all (caseOK b x.known) &&
  Many.distinct (reservedKeys x ++ x.losses.map Value.Line.loss) &&
  decide (x.reduction≤x.penalty ∧ x.removed≤x.avoidable ∧ x.avoidable≤h)

def Established (b : Bond) (t : Moment) (x : Facts) (h : Nat) : Prop :=
  x.subject=b ∧ x.beneficiary=b.creditor ∧ x.known.through t=true ∧
  (x.liable=.yes ∨ x.liable=.no) ∧ (x.law=.yes ∨ x.law=.no) ∧
  (x.pact=.yes ∨ x.pact=.no) ∧
  (∀ y, x.suit=some y → y.claimant=b.creditor ∧ y.defendant=b.debtor ∧
    y.recipient=b.creditor ∧ y.filed.through x.known=true) ∧
  Many.Distinct (reservedKeys x ++ x.losses.map Value.Line.loss) ∧
  x.reduction≤x.penalty ∧ x.removed≤x.avoidable ∧ x.avoidable≤h

theorem established (b t x h) : admissible b t x h=true ↔ Established b t x h := by
  cases m : x.suit <;>
    simp [admissible,Established,m,resolved,caseOK,Option.all,Many.distinct_iff,and_assoc]





def findings (x : Facts) (h : Nat) : Findings :=
  ⟨x.creditDue,x.credit,x.law,x.pact,
   if x.liable==.yes then x.penalty-x.reduction else 0,
   decide (0<h),if x.liable==.yes then h-x.removed else 0,charges x⟩

def assess (b : Bond) (t : Moment) (x : Facts) := do
  let k ← select b x.extra
  let h ← Value.cost x.losses x.known
  if admissible b t x h then some (k,findings x h) else none

def BasisOf (b : Bond) (t : Moment) (x : Facts) (k : Combination) (f : Findings) : Prop :=
  Authority b x.extra k ∧
  ∃ h, Many.Distinct (x.losses.map Value.Line.loss) ∧
    (∀ l ∈ x.losses, l.known.through x.known=true) ∧ Value.Count x.losses h ∧
    Established b t x h ∧ f=findings x h

theorem assessed (b t x k f) : assess b t x=some (k,f) ↔ BasisOf b t x k f := by
  simp only [assess,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,Prod.mk.injEq,
    selection,Value.cost_iff,established,BasisOf]
  constructor
  · rintro ⟨_,u,n,⟨d,e,g⟩,h,rfl,rfl⟩
    exact ⟨u,n,d,e,g,h,rfl⟩
  rintro ⟨u,n,d,e,g,h,rfl⟩
  exact ⟨_,u,n,⟨d,e,g⟩,h,rfl,rfl⟩

theorem confirmed (v : Evidence) (u : Bool) (known : v=.yes ∨ v=.no) :
    v.allows u=true ↔ u=(v==.yes) := by
  rcases known with rfl|rfl <;> cases u <;> decide

theorem grounds (b t x k f i s n r)
    (h : assess b t x=some (k,f)) (a : r ∈ options k i s n f) :
    r.law=(x.law==.yes) ∧ r.pact=(x.pact==.yes) ∧
    (0<r.award.fine → x.liable=.yes ∧ (x.law=.yes ∨ x.pact=.yes) ∧
      r.award.fine+x.reduction=x.penalty) ∧
    (0<r.award.rest → x.liable=.yes) ∧
    r.award.rest+x.removed≤Value.total x.losses := by
  obtain ⟨_,u,_,_,count,e,rfl⟩ := (assessed ..).mp h
  obtain ⟨_,_,_,_,l,p,_,_,w,m,z⟩ := e
  have total := (Value.counted ..).mp count
  have le := (once _ _ _ _ _ _ a).1
  obtain ⟨law,pact,award,q⟩ := r
  obtain ⟨v,g,⟨_,_,fee,_⟩,_⟩ := (entries ..).mp a
  have v' := (confirmed _ law l).mp v
  have g' := (confirmed _ pact p).mp g
  refine ⟨v',g',?_,?_,?_⟩
  · simp only [fee,v',g',findings,Bool.or_eq_true,beq_iff_eq]
    split
    · rename_i j
      split
      · rename_i y
        exact fun _ => ⟨y,j,by omega⟩
      · simp
    · simp
  · by_cases c : x.liable=.yes
    · exact fun _ => c
    · simp [harm,findings,c] at le
      simp [le]
  · simp only [harm,findings] at le
    simp only
    repeat' first | (split at le) | omega

theorem different (b t x k f) (ok : assess b t x=some (k,f)) :
    Many.Distinct (x.losses.map Value.Line.loss) ∧
    ∀ y, x.suit=some y → y.costKey ∉ x.losses.map Value.Line.loss := by
  obtain ⟨_,_,d,_,_,⟨_,_,_,_,_,_,_,sep,_⟩,_⟩ := (assessed ..).mp ok
  refine ⟨d,?_⟩
  intro y h
  simp only [reservedKeys,h,Option.map,Option.getD,List.cons_append,List.nil_append] at sep
  cases sep with
  | cons _ a => cases a with
    | cons _ c => cases c with
      | cons _ e => cases e with
        | cons j _ => exact j

end Dogma.Personal.Volume.PledgeTerms
