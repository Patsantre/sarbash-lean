import Dogma.Mercy



set_option autoImplicit false
namespace Dogma.Mercy.Family

inductive Use where
  | automobile | other | undetermined
  deriving DecidableEq, Repr

structure Household where
  father : Person
  daughter : Person
  adult : Evidence
  loan : Bond
  purpose : Use
  reciprocalCondition : Evidence
  deriving DecidableEq, Repr


structure Story where
  b : Bond
  p : Pact
  who : Household
  directPurpose : Evidence
  permission : Evidence
  cut : Moment
  outsiders : List Interest
  deriving DecidableEq, Repr

def sameStory (f : Story) :=
  f.who.father==f.b.creditor && f.who.daughter==f.b.debtor &&
    f.b.creditor != f.b.debtor && f.who.adult==.yes && decide (f.who.loan=f.b) &&
    f.who.purpose==.automobile && f.who.reciprocalCondition==.no &&
    f.p.deal==f.b.deal && f.p.key==f.b.key && f.p.byCreditor==f.who.father &&
    f.p.toDebtor==f.who.daughter && f.p.creditorYes && f.p.remission==f.b.units &&
    decide (0<f.b.units)

def Example (f : Story) :=
  f.who.father=f.b.creditor ∧ f.who.daughter=f.b.debtor ∧
    f.b.creditor≠f.b.debtor ∧ f.who.adult=.yes ∧ f.who.loan=f.b ∧
    f.who.purpose=.automobile ∧ f.who.reciprocalCondition=.no ∧
    f.p.deal=f.b.deal ∧ f.p.key=f.b.key ∧ f.p.byCreditor=f.who.father ∧
    f.p.toDebtor=f.who.daughter ∧ f.p.creditorYes=true ∧ f.p.remission=f.b.units ∧
    0<f.b.units

theorem story (f) : sameStory f=true ↔ Example f := by
  simp [sameStory, Example, and_assoc]

inductive Mode where
  | asTold | testimony
  deriving DecidableEq, Repr

def motive (m : Mode) (f : Story) :=
  if m=.asTold ∧ sameStory f=true ∧ f.directPurpose=.unknown then Evidence.yes
  else f.directPurpose

def Supports (m : Mode) (f : Story) (x : Bool) :=
  f.directPurpose.allows x=true ∧
    ((m=.asTold ∧ Example f ∧ f.directPurpose=.unknown) → x=true)

theorem support (m f x) : (motive m f).allows x=true ↔ Supports m f x := by
  unfold motive Supports
  rw [←story]
  split
  · rename_i h
    simp [h.1,h.2.1,h.2.2,Evidence.allows]
  · rename_i h
    exact (and_iff_left (fun k => False.elim (h k))).symm

theorem differs (f) : motive .asTold f≠motive .testimony f ↔
    Example f ∧ f.directPurpose=.unknown := by
  simp only [motive,←story]
  split
  · rename_i h
    simp [h.2.1,h.2.2]
  · rename_i h
    simp at h
    simpa using h

theorem mixed (m f k) :
    motive m {f with p:={f.p with purpose:={f.p.purpose with expectsBenefit:=k}}}=
      motive m f := rfl
end Dogma.Mercy.Family
