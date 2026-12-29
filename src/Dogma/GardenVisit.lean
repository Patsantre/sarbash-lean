import Dogma.BenefitCertificate


set_option autoImplicit false
namespace Dogma.Foreign.Visit
open Actor

structure Support where
  debt : Bond
  offer : Item Delivery
  facts : Assistance
  deriving Repr, DecidableEq

def link (t : Tender) (a : Support) :=
  a.debt==t.frame.principal && a.offer==t.frame.proposal &&
  t.frame.principal.debtor != t.frame.principal.creditor &&
  t.frame.intact && !t.frame.assigned && t.assistance==[a.facts] &&
  neighbour t.frame a.facts && usable t

theorem result (t a) (h : link t a=true) :
    a.debt=t.frame.principal ∧ a.offer=t.frame.proposal ∧
    Gesture t.frame a.facts ∧ must .examples t=true ∧
    (must .listed t=true ↔ Arrears t ∨ ∃ k∈t.threats, Danger t.frame k) := by
  simp only [link,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',and_assoc,
    gesture_iff,usable_iff] at h
  obtain ⟨d,e,_,_,outside,list,g,p⟩ := h
  have no : ¬Commissioned t.frame := by simp [←assigned_iff,outside]
  refine ⟨d,e,g,(required_iff ..).mpr ⟨p,.management,no,rfl,a.facts,by simp [list],g⟩,?_⟩
  rw [required_iff]
  constructor
  · rintro ⟨_,r,c⟩
    cases r with
    | order => exact False.elim (no c)
    | overdue => exact .inl c.2
    | loss => exact .inr c.2
    | management => cases c.2.1
  · rintro (x|x)
    · exact ⟨p,.overdue,no,x⟩
    · exact ⟨p,.loss,no,x⟩

open Replacement
open Replacement.Benefit
def story : Support := ⟨(garden false false).frame.principal,
  (garden false false).frame.proposal,localHelp⟩
def invoice : DebtCredit := ⟨dueToTenant 100,100,story.offer.uid⟩
def present : Generosity := ⟨30,10,7,true,true⟩
def original := help .unknown 0
def account (f : Facts) :=
  (link f.t story, must .examples f.t, f.paid,linked .someValue .explanation f)

theorem variants :
    account original=(true,true,100,some (.entitled 100)) ∧
    account {original with gift:=some present}=(true,true,100,some .noTransfer) ∧
    account {original with gift:=some {present with assented:=false}}=
      (true,true,100,some .unreconciled) ∧
    account {original with own:=some invoice}=(true,true,100,some .noTransfer) ∧
    account {original with otherCompensation:=100}=(true,true,100,some .noTransfer) ∧
    account {original with otherCompensation:=40}=(true,true,100,some .notDetermined) ∧
    account {original with received:=false}=(true,true,0,some .noPerformance) ∧
    account {original with gift:=some present,own:=some invoice}=(true,true,100,some .unreconciled) ∧
    link original.t {story with debt:={story.debt with source:=99}}=false ∧
    link original.t {story with offer:={story.offer with uid:=9}}=false := by
  repeat' first | apply And.intro | rfl

theorem noInference :
    ¬∃ f : Tender → View, ∀ x : Facts, link x.t story=true → x.paid=100 →
      linked .someValue .explanation x=some (f x.t) := by
  rintro ⟨f,h⟩
  have u : View.entitled 100=f original.t := Option.some.inj (h original rfl rfl)
  have v : View.noTransfer=f original.t :=
    Option.some.inj (h {original with gift:=some present} rfl rfl)
  cases u.trans v.symm
end Dogma.Foreign.Visit
