import Dogma.EndConsequences
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.EndConsequences.Reach
open EndScope



structure Scope where
  subject : Option Object := none
  origin : Option Ground := none
  deal : Option Deal := none
  first : Option Moment := none
  untilTime : Option Moment := none
  minimum : Nat := 0
  deriving Repr, DecidableEq

def selects (f : File) (s : Scope) : Bool :=
  let b := f.part.debt.bond
  s.subject.all (· == b.object) && s.origin.all (· == b.basis) &&
    s.deal.all (· == b.deal) && s.first.all (·.through f.pact.effective) &&
    s.untilTime.all (f.pact.effective.earlier ·) &&
    decide (s.minimum ≤ total (entries f))

def Applies (f : File) (s : Scope) :=
  let b := f.part.debt.bond
  (∀ o, s.subject=some o → o=b.object) ∧ (∀ k, s.origin=some k → k=b.basis) ∧
  (∀ d, s.deal=some d → d=b.deal) ∧
  (∀ t, s.first=some t → t.through f.pact.effective=true) ∧
  (∀ t, s.untilTime=some t → f.pact.effective.earlier t=true) ∧
  s.minimum ≤ total (entries f)

theorem allSome {α : Type} (x : Option α) (p : α → Bool) :
    x.all p=true ↔ ∀ v, x=some v → p v=true := by cases x <;> simp [Option.all]

theorem selects_iff (f s) : selects f s=true ↔ Applies f s := by
  simp only [selects,Applies,Bool.and_eq_true,allSome,beq_iff_eq,
    decide_eq_true_eq,and_assoc]




structure Library where
  laws : List (Scope × Rule)
  examined : List (Scope × Channel)
  wording : Bool
  lawBar : Option Bool
  natureBar : Option Bool
  deriving Repr, DecidableEq

def matchAll {α : Type} (f : File) (xs : List (Scope × α)) :=
  (xs.filter (fun x => selects f x.1)).map Prod.snd

theorem match_iff {α : Type} (f : File) (xs : List (Scope × α)) (v : α) :
    v ∈ matchAll f xs ↔ ∃ s, (s,v) ∈ xs ∧ Applies f s := by
  simp only [matchAll,List.mem_map,List.mem_filter,selects_iff]
  constructor
  · rintro ⟨⟨s,w⟩,⟨m,a⟩,rfl⟩; exact ⟨s,m,a⟩
  · rintro ⟨s,m,a⟩; exact ⟨(s,v),⟨m,a⟩,rfl⟩

def inquiry (f : File) (l : Library) : Inquiry :=
  ⟨matchAll f l.laws,matchAll f l.examined,l.wording,l.lawBar,l.natureBar⟩

def Present (f : File) (l : Library) (r : Rule) :=
  ∃ s, (s,r) ∈ l.laws ∧ Applies f s

def Checked (f : File) (l : Library) (k : Channel) :=
  ∃ s, (s,k) ∈ l.examined ∧ Applies f s

theorem rule_iff (f l r) : r ∈ (inquiry f l).rules ↔ Present f l r :=
  match_iff ..

theorem checked_iff (f l k) : k ∈ (inquiry f l).checked ↔ Checked f l k :=
  match_iff ..

def Why (f : File) (l : Library) (w : Option Bool) (x : Bool) : Source → Prop
  | .rule k n => Present f l ⟨k,n,x⟩
  | .agreement => w=some x ∧ l.lawBar=some false ∧ l.natureBar=some false

theorem reasons (f l w x t) :
    t ∈ (inspect (inquiry f l) w).reasons x ↔ Why f l w x t := by
  rw [reasons_iff]; cases t
  · exact rule_iff ..
  · rfl

theorem omitted (f l w k) :
    k ∈ (inspect (inquiry f l) w).absent ↔
    Checked f l k ∧ ∀ r, Present f l r → r.channel≠k := by
  change k ∈ absences (inquiry f l) ↔ _
  rw [absent_iff]
  simp only [Absent,checked_iff,rule_iff]

theorem incomplete (f l w k) :
    .coverage k ∈ (inspect (inquiry f l) w).ask ↔ ¬ Checked f l k := by
  change .coverage k ∈ questions (inquiry f l) w ↔ _
  rw [question_iff]; exact not_congr (checked_iff ..)

def Consistent (f : File) (l : Library) (w : Option Bool) (x : Bool) :=
  (∀ r, Present f l r → r.value=x) ∧
  (l.lawBar=some false → l.natureBar=some false → ∀ t, w=some t → t=x)

theorem agrees (f l w x) :
    x ∈ (inspect (inquiry f l) w).answers ↔ Consistent f l w x := by
  rw [answers_iff]
  simp only [Permitted,rule_iff]; rfl

end Dogma.EndConsequences.Reach
