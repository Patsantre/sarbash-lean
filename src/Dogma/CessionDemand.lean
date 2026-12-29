import Dogma.CessionMailTrials
import Dogma.CessionDates
set_option autoImplicit false
namespace Dogma.Cession.Mail.Demand




inductive Position where
  | mayAsk | excluded | alreadyShown
  deriving Repr, DecidableEq
structure Report where
  move : Move
  byAuthor : Position
  inQuoteMayWait : Bool
  deriving Repr, DecidableEq

def old (b : Box) (t : Moment) (m : Move) :=
  b.letters.any (fun x => effective b.view m t x && x.fromParty==m.old)

def decideAt (b : Box) (t : Moment) (m : Move) : Report :=
  ⟨m, if old b t m then .excluded else
      if b.evidence.any (adequate m t) then .alreadyShown else .mayAsk, wait b t m⟩

def inspectFile (r : Right) (b : Box) (t : Moment) (xs : List (Item Action))
    (complete : Bool) :=
  (review r b t xs).bind fun s =>
    (last b t s.history).bind fun m =>
      if complete ∧ 0 < s.current.b.units ∧ s.history.getLast?=some m ∧
          datesIn b t s.history=true then
        some (decideAt b t m)
      else none

def OldLetter (b : Box) (t : Moment) (m : Move) :=
  ∃ x ∈ b.letters, Effective b.view m t x ∧ x.fromParty=m.old
def Shown (b : Box) (t : Moment) (m : Move) :=
  ∃ p ∈ b.evidence, Proves m t p

theorem old_iff (b t m) : old b t m=true ↔ OldLetter b t m := by
  simp [old,OldLetter,List.any_eq_true,effective_iff]

theorem shown_iff (b : Box) (t m) : b.evidence.any (adequate m t)=true ↔ Shown b t m := by
  simp [Shown,List.any_eq_true,adequate_iff]

theorem positions (b t m) (seenNow : seen b t m=true) :
    ((decideAt b t m).byAuthor=.mayAsk ↔ ¬ OldLetter b t m ∧ ¬ Shown b t m) ∧
    ((decideAt b t m).byAuthor=.excluded ↔ OldLetter b t m) ∧
    ((decideAt b t m).byAuthor=.alreadyShown ↔ ¬ OldLetter b t m ∧ Shown b t m) ∧
    ((decideAt b t m).inQuoteMayWait=true ↔ (decideAt b t m).byAuthor=.mayAsk) := by
  have h : clear b t m = (old b t m || b.evidence.any (adequate m t)) := rfl
  rw [←old_iff,←shown_iff]
  cases a : old b t m <;> cases c : b.evidence.any (adequate m t) <;>
    simp [decideAt,a,c,wait,h,seenNow]

def FileAt (r : Right) (b : Box) (t : Moment) (xs : List (Item Action))
    (complete : Bool) (m : Move) :=
  ∃ s, review r b t xs=some s ∧ Final b t s.history m ∧
    complete=true ∧ 0 < s.current.b.units ∧ s.history.getLast?=some m ∧ datesIn b t s.history=true

theorem report_iff (r b t xs c y) :
    inspectFile r b t xs c=some y ↔ FileAt r b t xs c y.move ∧ y=decideAt b t y.move := by
  simp only [inspectFile,Option.bind_eq_some,FileAt,last_iff]
  constructor
  · rintro ⟨s,a,m,h,g⟩
    split at g
    · next u =>
        cases g
        exact ⟨⟨s,a,h,u⟩,rfl⟩
    · contradiction
  · rintro ⟨⟨s,a,h,u⟩,k⟩
    exact ⟨s,a,y.move,h,by rw [if_pos u,k.symm]⟩

theorem chronology {r b t xs c y} (answer : inspectFile r b t xs c=some y)
    {s} (ok : review r b t xs=some s) :
    ∀ m ∈ s.history, ConsistentDates b m t := by
  obtain ⟨⟨s',i,_,_,_,_,g⟩,_⟩ := (report_iff ..).mp answer
  have eq := Option.some.inj (i.symm.trans ok)
  subst s'
  exact (chainDates ..).mp g

theorem exclusion (r b t xs c m) :
    inspectFile r b t xs c=some ⟨m,.excluded,false⟩ ↔ FileAt r b t xs c m ∧ OldLetter b t m := by
  rw [report_iff]
  change (FileAt r b t xs c m ∧ _ = decideAt b t m) ↔ _
  apply and_congr_right
  rintro ⟨s,_,_,_⟩
  rw [←old_iff]
  have h : clear b t m = (old b t m || b.evidence.any (adequate m t)) := rfl
  cases a : old b t m <;> cases q : b.evidence.any (adequate m t) <;>
    simp [decideAt,a,q,wait,h]

theorem request_iff (r b t xs c m) :
    inspectFile r b t xs c=some ⟨m,.mayAsk,true⟩ ↔
    FileAt r b t xs c m ∧ ¬ OldLetter b t m ∧ ¬ Shown b t m := by
  rw [report_iff]
  change (FileAt r b t xs c m ∧ _ = decideAt b t m) ↔ _
  apply and_congr_right
  rintro ⟨s,_,f,_⟩
  rw [←old_iff,←shown_iff]
  have h : clear b t m = (old b t m || b.evidence.any (adequate m t)) := rfl
  cases a : old b t m <;> cases q : b.evidence.any (adequate m t) <;>
    simp [decideAt,a,q,wait,h,f.1]
end Dogma.Cession.Mail.Demand
