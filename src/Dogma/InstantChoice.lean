import Dogma.InstantCopy
set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse.Instant
open Duration (Shift gain Advantage)
open Interest (Use)

def row (x : Input) (y : Shift) (strict k h : Bool) : Record :=
  let f := x.file
  let j := judge (SignatureUse.mode strict) f.c f.clause h
  let g := k && gain x y
  let p := g && f.clause.ambiguous && (!strict || h)
  let a : Answer := ⟨k,h,j true true,k,⟨g,j k g,p⟩⟩
  ⟨a,x.permitted,planned x,none,0,comment page17 x a⟩




def choices (x : Input) (u : Use) (y : Shift) (s k : Bool) :=
  if !k || u.ownAdvantage.allows (gain x y)
  then x.file.clause.intention.options.map (row x y s k)
  else []

def report (x : Input) (d : Copy) (u : Use) (y : Shift) (s : Bool) :=
  if valid x d u y then some (x.recognition.options.bind (choices x u y s))
  else none

def Listed (x : Input) (d : Copy) (u : Use) (y : Shift) (s : Bool) (r : Record) :=
  ∃ rs, report x d u y s=some rs ∧ r ∈ rs

theorem branches (x u y s k r) :
    r ∈ choices x u y s k ↔
    (k=true → u.ownAdvantage.allows (gain x y)=true) ∧
    ∃ h, x.file.clause.intention.allows h=true ∧ row x y s k h=r := by
  cases k <;> cases t : u.ownAdvantage.allows (gain x y) <;>
    simp [choices,t,List.mem_map,Evidence.option_iff]

theorem listed_iff (x d u y s r) : Listed x d u y s r ↔
    Matched x d u y ∧ ∃ k, x.recognition.allows k=true ∧
    (k=true → u.ownAdvantage.allows (gain x y)=true) ∧
    ∃ h, x.file.clause.intention.allows h=true ∧ row x y s k h=r := by
  simp only [Listed,report,←valid_iff]
  cases valid x d u y <;> simp [Joint.collect,Evidence.option_iff,branches]

theorem author (x d u y s r) (e : Listed x d u y s r) :
    (r.author.formalArgument=true ↔ r.choice.recognized=true ∧ x.file.clause.ambiguous=true) ∧
    (r.author.intendedLure=true ↔ x.file.clause.ambiguous=true ∧ r.choice.hidden=true ∧
      Aim.profitByReading ∈ x.aims) ∧
    (r.author.possibleReproach=true ↔ r.choice.recognized=true ∧ Advantage x y ∧
      x.file.clause.ambiguous=true ∧ (s=true → r.choice.hidden=true)) ∧
    r.permission=x.permitted ∧ r.received=none ∧ r.allocatedToWriter=0 := by
  obtain ⟨_,k,_,_,h,_,rfl⟩ := (listed_iff ..).mp e
  have all : intact page17=true := by simp [intact]
  cases s <;> simp [row,comment,judge,planned,all,Duration.gain_iff,and_assoc]

theorem same (x : Input) (d : Copy) (u : Use) (y : Shift) (s : Bool) :
    report {x with file:=plain x.file d} d u y s =
      report {x with file:=marked x.file d} d u y s := by
  have a : forms (plain x.file d) d=true := (form_iff ..).mpr (Or.inl rfl)
  have b : forms (marked x.file d) d=true := (form_iff ..).mpr (Or.inr rfl)
  simp only [report,valid,a,b]
  rfl

end Dogma.Faith.Negotiations.PriceUse.Instant
