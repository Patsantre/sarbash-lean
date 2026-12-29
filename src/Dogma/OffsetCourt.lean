import Dogma.OffsetPrescription
import Dogma.OffsetLetter
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Offset.Hearing.Opinion.Limit.Court
open Obligations.ClaimTransfer (ExerciseTerms Enforceability)

structure Plea where
  docket : Key
  bond : Bond
  byParty : Person
  when : Moment
  deriving Repr, DecidableEq




structure Suit where
  docket : Key
  bond : Bond
  plaintiff : Person
  defendant : Person
  opened : Moment
  due : Moment
  last : Moment
  heard : Moment
  complete : Evidence
  replies : List Plea
  case_ : Record
  facts : Facts
  deriving Repr, DecidableEq

def agrees (s : Suit) (p : Plea) : Bool :=
  p.docket==s.docket && p.bond==s.bond && p.byParty==s.defendant && p.when.through s.heard

def Fitting (s : Suit) (p : Plea) :=
  p.docket=s.docket ∧ p.bond=s.bond ∧ p.byParty=s.defendant ∧ p.when.through s.heard=true

theorem agrees_iff (s p) : agrees s p=true ↔ Fitting s p := by
  simp [agrees,Fitting,and_assoc]

def dates (s : Suit) := (s.replies.filter (agrees s)).map Plea.when
def firstReply (s : Suit) := Cut.earliest (dates s)

theorem listed (s t) : t ∈ dates s ↔ ∃ p∈s.replies, Fitting s p ∧ p.when=t := by
  simp [dates,List.mem_map,List.mem_filter,agrees_iff,and_assoc]

theorem least (s t) : firstReply s=some t ↔ (∃ p∈s.replies, Fitting s p ∧ p.when=t) ∧
    ∀ p∈s.replies, Fitting s p → t.through p.when=true := by
  rw [firstReply,Cut.first,listed]
  apply and_congr_right; intro _
  constructor
  · exact fun h p m a => h _ ((listed ..).mpr ⟨p,m,a,rfl⟩)
  · intro h u h'
    obtain ⟨p,m,g,rfl⟩ := (listed ..).mp h'
    exact h p m g

def terms (s : Suit) : ExerciseTerms :=
  {maturity:=.fixed ⟨s.due.day,s.due.day,Nat.le_refl _⟩,
   firstDayTimeBarred:=some (s.last.day+1),pleadedOn:=(firstReply s).map Moment.day}

def WithPlea (s : Suit) := ∃ p∈s.replies,Fitting s p

theorem disputed (s : Suit) : Dispute (terms s) s.heard.day ↔ WithPlea s := by
  unfold Dispute terms
  dsimp
  cases h : firstReply s with
  | none =>
    have q := (Cut.empty _).mp h
    have no : ¬WithPlea s := by
      rintro ⟨p,m,fit⟩
      have he := (listed s p.when).mpr ⟨p,m,fit,rfl⟩
      rw [q] at he; cases he
    simp [no]
  | some t =>
    obtain ⟨⟨p,m,fit,rfl⟩,_⟩ := (least ..).mp h
    have k : WithPlea s := ⟨p,m,fit⟩
    have z := fit.2.2.2
    simp only [Moment.through_iff] at z
    simp [k];omega

def live (s : Suit) : Record :=
  {s.case_ with d:={s.case_.d with active:={s.case_.d.active with expiry:=none}}}




def accepted (s : Suit) : Bool :=
  let d := s.case_
  s.complete==.yes && s.bond==d.d.active.b &&
    s.plaintiff==s.bond.creditor && s.defendant==s.bond.debtor && s.plaintiff != s.defendant &&
    d.d.active.term==.on s.due && d.d.active.expiry==some s.last &&
    d.d.notice.what.received==some s.heard && d.bornActive.through s.due &&
    s.due.through s.last && s.due.through s.opened && s.opened.through s.heard &&
    decide (s.last.day<s.heard.day) &&
    (dates s).all (fun r => s.opened.through r && decide (s.last.day<r.day)) &&
    decide (0<debit (mode .author) (live s) s.facts s.heard)

def Admissible (s : Suit) :=
  s.complete=.yes ∧ s.bond=s.case_.d.active.b ∧ s.plaintiff=s.bond.creditor ∧
    s.defendant=s.bond.debtor ∧ s.plaintiff≠s.defendant ∧
    s.case_.d.active.term=.on s.due ∧ s.case_.d.active.expiry=some s.last ∧
    s.case_.d.notice.what.received=some s.heard ∧ s.case_.bornActive.through s.due=true ∧
    s.due.through s.last=true ∧ s.due.through s.opened=true ∧ s.opened.through s.heard=true ∧
    s.last.day<s.heard.day ∧
    (∀ p∈s.replies, Fitting s p → s.opened.through p.when=true ∧ s.last.day<p.when.day) ∧
    0<debit (mode .author) (live s) s.facts s.heard

theorem valid (s) : accepted s=true ↔ Admissible s := by
  simp [accepted,Admissible,dates,List.all_eq_true,List.mem_map,List.mem_filter,agrees_iff,and_assoc]
  intros
  exact ⟨fun h p m a => h _ p m a rfl,fun h _ p m a v => v ▸ h p m a⟩

theorem termsReady (s : Suit) (ok : Admissible s) : Ready (terms s) s.heard.day := by
  obtain ⟨_,_,_,_,_,_,_,_,_,k,_,_,w,_⟩ := ok
  refine ⟨rfl,_,rfl,?_⟩
  have e : (Obligations.PerformanceTerm.Calendar.mk []).lastDay s.due.day=s.due.day := by
    have p := (Obligations.PerformanceTerm.Calendar.mk []).firstOpenAtOrAfter s.due.day
    have he := p.1
    apply Classical.byContradiction; intro gt
    have w := p.2.2 _ (Nat.le_refl _) (Nat.lt_of_le_of_ne he (Ne.symm gt))
    cases w
  change (Obligations.PerformanceTerm.Calendar.mk []).lastDay s.due.day≤s.heard.day
  rw [e]
  simp only [Moment.through_iff] at k
  omega

def inspect (s : Suit) : Option (Enforceability × Nat × Nat) :=
  if accepted s then
    some ((terms s).onDay s.heard.day,
      debit (mode .author) s.case_ s.facts s.heard, debit (mode .both) s.case_ s.facts s.heard)
  else none

theorem conclude (s : Suit) (ok : Admissible s) :
    (∀ u,debit (mode u) s.case_ s.facts s.heard=0) ∧
    ((terms s).onDay s.heard.day=.timeBarred ↔ WithPlea s) ∧
    ((terms s).onDay s.heard.day=.enforceable ↔ ¬WithPlea s) := by
  have z := termsReady _ ok
  obtain ⟨_,_,_,_,_,_,expiry,received,_,_,_,_,later,_⟩ := ok
  rw [←disputed]
  exact comparison (terms s) s.case_ s.facts s.heard s.last.day s.heard.day s.last.pos
    s.heard.pos z rfl expiry received later

theorem compared (s) :
    (inspect s=none ↔ ¬Admissible s) ∧
    (inspect s=some (.timeBarred,0,0) ↔ Admissible s ∧ WithPlea s) ∧
    (inspect s=some (.enforceable,0,0) ↔ Admissible s ∧ ¬WithPlea s) := by
  by_cases h : Admissible s
  · obtain ⟨a,b,c⟩ := conclude s h
    simp [inspect,valid,h,a,b,c]
  · simp [inspect,valid,h]

theorem covered (s) :
    inspect s=none ∨ inspect s=some (.timeBarred,0,0) ∨ inspect s=some (.enforceable,0,0) := by
  rw [(compared s).1,(compared s).2.1,(compared s).2.2]
  by_cases a : Admissible s
  · exact .inr ((Classical.em (WithPlea s)).elim (fun b => .inl ⟨a,b⟩) (fun b => .inr ⟨a,b⟩))
  · exact .inl a

end Dogma.Offset.Hearing.Opinion.Limit.Court
