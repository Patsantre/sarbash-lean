import Dogma.DefencePleadingTests
import Dogma.AllPayers




set_option autoImplicit false
namespace Dogma.Plural.Defence.PersonalTime

structure Proceeding where
  debt : Passive.Debt
  holder : Person
  requested : Nat
  deriving Repr, DecidableEq
abbrev Suit := Item Proceeding
structure Admission where
  file : File
  holder : Person
  byWhom : Person
  effective : Evidence
  extended : Moment
  deriving Repr, DecidableEq
abbrev Mark := Item Admission
structure Use where
  suit : Suit
  actor : Person
  forPerson : Person
  deriving Repr, DecidableEq
abbrev Filing := Item Use

def about (s : Suit) (p : Person) (m : Mark) :=
  m.deal==s.deal && m.what.file==s.what.debt.file &&
    m.what.holder==s.what.holder && m.what.byWhom==p

def boundary (s : Suit) (old : Moment) (p : Person) (a : Option Mark) : Option Moment :=
  match a with
  | none => some old
  | some m =>
    if !about s p m || s.time.earlier m.time || m.what.effective==.no then some old
    else if m.time==s.time || m.time==old then none
    else if old.earlier m.time then some old
    else if m.what.effective==.yes && old.earlier m.what.extended then some m.what.extended else none

theorem other (s d p m) (ne : m.what.byWhom≠p) :
    boundary s d p (some m)=some d := by simp [boundary,about,ne]

theorem changed (s d p m w) (ne : w≠d) :
    boundary s d p (some m)=some w ↔
    about s p m=true ∧ m.time.earlier s.time=true ∧ m.time.earlier d=true ∧
    m.what.effective=.yes ∧ d.earlier m.what.extended=true ∧ m.what.extended=w := by
  have opp (a b : Moment) : (a.earlier b=false ∧ a≠b) ↔ b.earlier a=true := by
    rw [←Bool.not_eq_true,Moment.before_iff,Moment.before_iff]
    cases a;cases b;simp;omega
  by_cases q : about s p m=true
  · by_cases i : s.time.earlier m.time=true
    · have r : m.time.earlier s.time≠true := by intro h;rw [Moment.before_iff] at i h;omega
      simp [boundary,q,i,r,Ne.symm ne]
    by_cases j : m.time=s.time
    · simp [boundary,q,j,Ne.symm ne,Moment.earlier]
    have a := (opp s.time m.time).mp ⟨by simpa using i,Ne.symm j⟩
    by_cases k : m.time=d
    · cases h : m.what.effective <;> simp [boundary,q,h,i,j,k,Moment.earlier,Ne.symm ne]
    by_cases l : d.earlier m.time=true
    · have r : m.time.earlier d≠true := by intro h;rw [Moment.before_iff] at l h;omega
      cases h : m.what.effective <;> simp [boundary,q,h,i,j,k,l,r,Ne.symm ne]
    have b := (opp d m.time).mp ⟨by simpa using l,Ne.symm k⟩
    cases h : m.what.effective <;> cases e : d.earlier m.what.extended <;>
      simp [boundary,q,h,i,j,k,l,a,b,e,Ne.symm ne]
  simp [boundary,q,Ne.symm ne]

def raises (s : Suit) (p : Person) (t : Moment) (e : Filing) :=
  e.deal==s.deal && e.what.suit==s && e.what.actor==p && e.what.forPerson==p &&
  s.time.earlier e.time && e.time.through t

theorem submitted (s p t) (es : List Filing) :
    es.any (raises s p t)=true ↔
    ∃ e∈es,e.deal=s.deal ∧ e.what.suit=s ∧ e.what.actor=p ∧ e.what.forPerson=p ∧
      s.time.earlier e.time=true ∧ e.time.through t=true := by
  simp [List.any_eq_true,raises,and_assoc]

structure State where
  limit : Moment
  own : Bool
  filed : Bool
  resisted : Bool
  withinAmount : Bool
  deriving Repr, DecidableEq

def calculate (s : Suit) (p : Person) (d t : Moment) (xs : List Filing) (room : Bool) :=
  let f := s.what.debt.file
  let l := d.through s.time
  let r : Reason := ⟨f.key,f.deal,s.what.holder,.parties [p],.timeBar l false⟩
  let u := owns f s.time p r
  let v := xs.any (raises s p t)
  State.mk d u v (u && v) room

theorem bar (s p d t xs room) (h : Frame s.what.debt.file)
    (k : external s.what.debt.file p s.what.holder=true) :
    (calculate s p d t xs room).resisted=true ↔ d.through s.time=true ∧
      ∃ e∈xs,e.deal=s.deal ∧ e.what.suit=s ∧ e.what.actor=p ∧ e.what.forPerson=p ∧
      s.time.earlier e.time=true ∧ e.time.through t=true := by
  rw [←submitted]
  simp [calculate,owns,frame_iff,h,k,participant,ground,valid]
end Dogma.Plural.Defence.PersonalTime
