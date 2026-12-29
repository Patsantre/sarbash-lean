import Dogma.TeamShare
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Personal.Team.Act

structure Terms where
  debt : Bond
  members : List Person
  clause : Key
  deriving DecidableEq, Repr

abbrev Word := Item (Person × Terms)

def agreed (u : Terms) (xs : List Word) (t : Moment) (p : Person) :=
  xs.any fun x => x.time.through t && x.deal == u.debt.deal && x.what == (p,u)
def Consent (u : Terms) (xs : List Word) (t : Moment) (p : Person) :=
  ∃ x ∈ xs, x.time.through t=true ∧ x.deal=u.debt.deal ∧ x.what=(p,u)

def common (u : Terms) (xs : List Word) (t : Moment) :=
  Trace.ordered (xs.filter fun x => x.time.through t) &&
  EventKeys.distinct (u.debt.debtor::u.debt.creditor::u.members) &&
  decide (2 ≤ u.members.length) &&
  (u.debt.creditor::u.members).all (agreed u xs t)

def Given (u : Terms) (xs : List Word) (t : Moment) :=
  Trace.Admissible (xs.filter fun x => x.time.through t) ∧
  EventKeys.Unique (u.debt.debtor::u.debt.creditor::u.members) ∧ 2 ≤ u.members.length ∧
  Consent u xs t u.debt.creditor ∧ ∀ p ∈ u.members, Consent u xs t p

theorem common_iff (u xs t) : common u xs t=true ↔ Given u xs t := by
  have h (p) : agreed u xs t p=true ↔ Consent u xs t p := by
    simp [agreed,Consent,List.any_eq_true,and_assoc]
  simp [common,Given,Trace.ordered_iff,EventKeys.distinct_iff,List.all_eq_true,h,and_assoc]



def evidence (u : Terms) (xs : List Word) (t : Moment) (complete : Evidence) :=
  if complete == .conflict || !Trace.ordered (xs.filter fun x => x.time.through t)
  then Evidence.conflict
  else if common u xs t then .yes else if complete == .yes then .no else .unknown

theorem positive (u xs t e) :
    evidence u xs t e=.yes ↔ e≠.conflict ∧ Given u xs t := by
  unfold evidence
  by_cases g : Given u xs t
  · simp [g,(common_iff ..).mpr g,(Trace.ordered_iff ..).mpr g.1]
  rw [←common_iff] at g
  simp [←common_iff,g]
  split <;> first | decide | split <;> decide




def divide (u : Terms) (xs : List Word) (t : Moment) (e : Evidence) (i j : Person) (debt x y a b p q : Nat) :=
  weighted (evidence u xs t e == .yes && u.members == [i,j] &&
    x+y+debt == u.debt.units && decide (0<a) && decide (0<b)) debt x y a b p q

theorem halves (u xs t e i j d x y a b p q z) :
    divide u xs t e i j d x y a b p q=some z ↔
    (e≠.conflict ∧ Given u xs t) ∧ u.members=[i,j] ∧ x+y+d=u.debt.units ∧ 0<a ∧ 0<b ∧ d=0 ∧
    ∃ k, k ∈ quota x y a b ∧ z.toFirst+p=x-k ∧ z.toSecond+q=k-x := by
  simp [divide,weighted_iff,positive,and_assoc]

def clause : Terms := ⟨old.debt,[2,3],71⟩
def word (p : Person) (v := clause) : Word := ⟨p,11,⟨1,p⟩,(p,v)⟩
def joined := [word 1,word 2,word 3]
def apart :=
  [word 1 {clause with members:=[2]},word 2 {clause with members:=[2]},
   ⟨5,11,⟨1,3⟩,(1,{clause with members:=[3]})⟩,
   ⟨6,11,⟨1,4⟩,(3,{clause with members:=[3]})⟩]

theorem tests :
    evidence clause joined ⟨1,3⟩ .yes=.yes ∧
    evidence clause joined ⟨1,2⟩ .yes=.no ∧
    evidence clause joined ⟨1,2⟩ .unknown=.unknown ∧
    evidence clause apart ⟨2,0⟩ .yes=.no ∧
    evidence clause [word 1,word 2,word 3 {clause with clause:=72}] ⟨2,0⟩ .yes=.no ∧
    evidence clause [word 1,word 2,word 3 {clause with debt:={old.debt with source:=99}}]
      ⟨2,0⟩ .yes=.no ∧
    evidence clause [word 1,word 2,word 2] ⟨2,0⟩ .yes=.conflict ∧
    divide clause joined ⟨2,0⟩ .yes 2 3 0 70 0 1 1 0 0=some ⟨35,0⟩ ∧
    divide clause apart ⟨2,0⟩ .yes 2 3 0 70 0 1 1 0 0=none ∧
    divide clause joined ⟨2,0⟩ .yes 2 4 0 70 0 1 1 0 0=none := by
  repeat' first | apply And.intro | rfl

theorem allOfIt (u xs t e i j d x y a b p q z)
    (h : divide u xs t e i j d x y a b p q=some z) : x+y=u.debt.units ∧ d=0 := by
  obtain ⟨_,_,w,_,_,rfl,_⟩ := (halves ..).mp h
  exact ⟨w,rfl⟩

theorem checkAmount :
    divide clause joined ⟨2,0⟩ .yes 2 3 0 70 0 0 1 0 0=none ∧
    divide clause joined ⟨2,0⟩ .yes 2 3 0 70 0 1 0 0 0=none ∧
    divide clause joined ⟨2,0⟩ .yes 2 3 0 72 0 1 1 0 0=none ∧
    divide clause joined ⟨2,0⟩ .yes 2 3 0 68 0 1 1 0 0=none ∧
    divide clause joined ⟨2,0⟩ .yes 2 3 2 68 0 1 1 0 0=none ∧
    divide clause joined ⟨2,0⟩ .yes 2 3 0 70 0 1 1 0 0=some ⟨35,0⟩ ∧
    divide clause joined ⟨2,0⟩ .yes 2 3 0 68 2 1 1 0 0=some ⟨33,0⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.Act
