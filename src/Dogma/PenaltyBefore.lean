import Dogma.ForfeitSource
import Dogma.ForfeitReply




set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Advance
open Obligations.Penalty (Selected)
open Source (Basis issue Due key)
structure Edition (α : Type) where
  content : α
  first : Moment
  stop : Option Moment
  coin : Key
  deriving DecidableEq

def printed {α : Type} (p : Page) (a : α) : Edition α :=
  ⟨a,p.papers.active,p.papers.untilDay,p.papers.coin⟩
structure Signature where
  party : Person
  time : Moment
  original : Edition Writing.Offer
  signed : Evidence
inductive Founding where
  | statute (text : Edition Statute) (made : Moment)
  | consent (byDebtor byCreditor : Signature)
  | missing (which : Basis)
inductive View where
  | madeBefore
  | inForceBefore
  deriving DecidableEq
def event (p : Page) := p.incident.file.breach.event
def basis : Founding → Basis
  | .statute .. => .law
  | .consent .. => .agreement
  | .missing b => b

def recognition (p : Page) (d c : Signature) :=
  d.signed==.yes && c.signed==.yes && d.party==(key p).debtor &&
  c.party==(key p).creditor && d.original==c.original &&
  p.papers.draft.any (fun a => d.original==printed p a)
def recorded (p : Page) : Founding → Bool
  | .statute d _ => p.papers.law.any (fun a => d==printed p a)
  | .consent d c => recognition p d c
  | .missing _ => false
def prior (t : Moment) : Founding → Bool
  | .statute _ m => m.earlier t
  | .consent d c => d.time.earlier t && c.time.earlier t
  | .missing _ => false
def history (v : View) (p : Page) (w : Founding) :=
  recorded p w && prior (event p) w &&
    (v==View.madeBefore || p.papers.active.earlier (event p))

def established (p : Page) : Founding → Prop
  | .statute d t => (∃ a, p.papers.law=some a ∧ d=printed p a) ∧ t.earlier (event p)=true
  | .consent d c => (∃ a, p.papers.draft=some a ∧ d.original=printed p a ∧ c.original=printed p a) ∧
    d.signed=.yes ∧ c.signed=.yes ∧ d.party=(key p).debtor ∧ c.party=(key p).creditor ∧
    d.time.earlier (event p)=true ∧ c.time.earlier (event p)=true
  | .missing _ => False

theorem both (p d c) : recognition p d c=true ↔
    (∃ a, p.papers.draft=some a ∧ d.original=printed p a ∧ c.original=printed p a) ∧
    d.signed=.yes ∧ c.signed=.yes ∧ d.party=(key p).debtor ∧ c.party=(key p).creditor := by
  cases h : p.papers.draft <;> simp [recognition,h,Option.any,and_assoc]
  constructor
  · rintro ⟨a,b,i,j,k,l⟩
    exact ⟨l,k.symm.trans l,a,b,i,j⟩
  · rintro ⟨u,v,a,b,i,j⟩
    exact ⟨a,b,i,j,u.trans v.symm,u⟩

theorem history_iff (v p w) : history v p w=true ↔
    established p w ∧ (v=.madeBefore ∨ p.papers.active.earlier (event p)=true) := by
  cases w with
  | statute d t =>
    cases h : p.papers.law <;> simp [history,recorded,prior,established,Option.any,h,and_assoc]
  | consent d c => simp [history,recorded,prior,both,established,and_assoc]
  | missing b => simp [history,recorded,established]

def select (v : View) (p : Page) (w : Founding) :=
  if history v p w then issue p (basis w) else none

theorem choice (v p w z) : select v p w=some z ↔
    established p w ∧ (v=.madeBefore ∨ p.papers.active.earlier (event p)=true) ∧
    Due p (basis w) z := by
  unfold select
  split <;> rename_i h
  · simp only [Source.canClaim]; exact ⟨fun u => ⟨((history_iff ..).mp h).1,
      ((history_iff ..).mp h).2,u⟩,fun u => u.2.2⟩
  · exact ⟨(fun a => by cases a), fun a => False.elim (h ((history_iff ..).mpr ⟨a.1,a.2.1⟩))⟩

theorem distinction (p w z) :
    (select .madeBefore p w=some z ∧ select .inForceBefore p w=none) ↔
    established p w ∧ Due p (basis w) z ∧ p.papers.active=event p := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨e,_,d⟩ := (choice ..).mp u
    have h : p.papers.active.earlier (event p)≠true :=
      fun h => by have n := (choice .inForceBefore p w z).mpr ⟨e,.inr h,d⟩; rw [v] at n; cases n
    refine ⟨e,d,?_⟩
    obtain ⟨g,_,_,_,f,_⟩ := d
    have le : p.papers.active.through (event p)=true := ((Bool.and_eq_true ..).mp f.2.1).1
    simp only [ne_eq,Moment.before_iff,Moment.through_iff] at h le
    have eq (a b : Moment) (u : a.day=b.day) (v : a.pos=b.pos) : a=b := by
      cases a; cases b; simp only [Moment.mk.injEq]; exact ⟨u,v⟩
    apply eq <;> omega
  · rintro ⟨e,d,h⟩
    refine ⟨(choice ..).mpr ⟨e,.inl rfl,d⟩,?_⟩
    have u : history .inForceBefore p w≠true := by
      simp [history_iff,h,Moment.before_iff]
    simp [select,u]
end Dogma.Forfeit.Law.File.Advance
