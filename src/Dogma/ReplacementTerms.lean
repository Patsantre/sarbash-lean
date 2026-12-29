import Dogma.ReplacementCosts




set_option autoImplicit false
namespace Dogma.Redress.Replacement

def First : Subject → Prop
  | .give _ r i _ => i=true ∧ (r=.owner ∨ r=.rent)
  | _ => False

def Second (broad : Bool) : Subject → Prop
  | .give _ r _ m => m=true ∨ (broad=true ∧ (r=.rent ∨ r=.loan))
  | .task _ | .service _ => True
  | _ => False

theorem first_iff (x) : firstGroup x=true ↔ First x := by
  cases x <;> simp [firstGroup,First]

theorem second_iff (b x) : secondGroup b x=true ↔ Second b x := by
  cases x with
  | give k r i m => cases r <;> simp [secondGroup,Second,real]
  | _ => simp [secondGroup,Second]

theorem text397 (x) : under397 x=true ↔ Second true x := by
  rw [← second_iff]
  cases x <;> rfl

theorem text398 (x) : under398 x=true ↔
    First x ∨ ∃ n r m, x=.give n r true m ∧ (r=.economic ∨ r=.operational) := by
  cases x with
  | give n r i m =>
    cases r <;> cases i <;> simp [First,under398,real]
    · exact ⟨n,_,⟨rfl,rfl⟩,Or.inl rfl⟩
    · exact ⟨n,_,⟨rfl,rfl⟩,Or.inr rfl⟩
  | _ => simp [First,under398]

structure Promise where
  debt : Bond
  agreed : Subject
  due : Moment
  limits : List Ground

def attached (q : Promise) (i : Incident) (p : Proposal) :=
  i.debt==q.debt && q.debt.debtor != q.debt.creditor && decide (0<q.debt.units) &&
    p.subject==q.agreed && p.banned==q.limits && q.due.through i.event
def available (v : Term) (q : Promise) (i : Incident) (p : Proposal) (t : Moment) :=
  attached q i p && permit v i p t

theorem controls (v q i p t) : available v q i p t=true ↔
    i.debt=q.debt ∧ q.debt.debtor≠q.debt.creditor ∧ 0<q.debt.units ∧
    p.subject=q.agreed ∧ p.banned=q.limits ∧ q.due.through i.event=true ∧ Can v i p t := by
  simp [available,attached,permit_iff,and_assoc]

theorem originalSubject (v q i p t) (h : available v q i p t=true) :
    target q.agreed=some q.debt.object ∧ Second true q.agreed ∧ q.limits=[] := by
  obtain ⟨a,_,_,b,d,_,_,_,_,_,_,obj,law,_,_,empty,_⟩ := (controls ..).mp h
  rw [← b,← a,← d]
  exact ⟨obj,(text397 ..).mp law,empty⟩

def recovery (v : Term) (q : Promise) (i : Incident) (p : Proposal) (t : Moment)
    (x : Outlay) (c : Key) (l : Loss) (b : Bool) (e : Item Delivery) (g : Link) :=
  if available v q i p t then settlement v i t p x c l b e g else []

theorem charged (v q i p t x c l b e g n) : n ∈ recovery v q i p t x c l b e g ↔
    available v q i p t=true ∧ n ∈ settlement v i t p x c l b e g := by
  cases h : available v q i p t <;> simp [recovery,h]

namespace TermsTests
open Redress.Cases (incident part t loss payment)
open Trials (hire fee i job)
def owned := Subject.give 1 .owner true false
def leased := Subject.give 1 .rent true false
def made := Subject.give 1 .owner true true
def deal (s : Subject) : Promise := ⟨part,s,⟨5,1⟩,[]⟩
def perform (s u : Subject) :=
  available .both (deal s) incident {hire with subject:=u} t
def bill (s u : Subject) :=
  recovery .both (deal s) incident {hire with subject:=u} t fee 1 loss true (payment 9 7) .unknown

theorem actual :
    perform owned owned=false ∧ perform owned leased=false ∧ perform owned made=false ∧
    perform leased leased=true ∧ perform made made=true ∧ perform leased owned=false ∧
    bill owned leased=[] ∧ bill made made=[6,7] ∧ bill leased leased=[6,7] ∧
    available .both {deal made with limits:=[.contract]} incident {hire with subject:=made} t=false ∧
    available .both {deal made with due:=⟨5,2⟩} incident {hire with subject:=made} t=false ∧
    available .both (deal made) incident {hire with subject:=made,reasonablePrice:=false} t=false ∧
    available .both (deal made) incident {hire with subject:=made,way:=.hire 3} t=false ∧
    available .both ⟨i.debt,.task 1,⟨5,1⟩,[]⟩ i job t=false ∧
    available .hiredOnly ⟨i.debt,.task 1,⟨5,1⟩,[]⟩ i job t=true := by
  repeat' first | apply And.intro | rfl
end TermsTests
end Dogma.Redress.Replacement
