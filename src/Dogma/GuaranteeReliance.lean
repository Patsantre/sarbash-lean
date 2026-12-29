import Dogma.GuaranteeAllKinds
import Dogma.GuaranteeDuration


set_option autoImplicit false
namespace Dogma.Guarantee.Reliance
open Certificate (Paper Attestation)
structure Delivery where
  sent : Intake.Dispatch
  laterDay : Option Nat
  signed : List Attestation
def copy (x : Delivery) : Paper :=
  let d := Intake.original x.sent
  let v := match x.laterDay with
    | none => d.validity
    | some k => some {start:=.dated k,expiry:=.dated x.sent.text.last}
  ⟨{d with validity:=v},x.sent.since⟩

structure Context where
  advance : Option Paper
  issuePact : Option Paper
  approved : Evidence
  interest : Evidence
  laterDraft : Option Paper

def prepare (x : Delivery) (a : Context) :=
  (a.advance==some (copy x),a.issuePact==some (copy x),Issuance.interest a.interest)

def readable (x : Delivery) (t : Moment) :=
  Intake.left x.sent t && Issuance.attested (copy x) x.sent.text.parties.guarantor x.signed .yes &&
  !Intake.Duration.backwards (copy x).text

def sealed (x : Delivery) (t : Moment) :=
  if readable x t then some (copy x) else none

def result (x : Delivery) (t : Moment) (f : Feed) :=
  (sealed x t).map (fun d => Intake.inspect d.text (Intake.chronology x.sent f t) t)

def report (x : Delivery) (t : Moment) (f : Feed) (a : Context) :=
  (prepare x a,a.approved,a.laterDraft==some (copy x),sealed x t,result x t f)

theorem issued (x t d) : sealed x t=some d ↔
    d=copy x ∧ Intake.Left x.sent t ∧
    Certificate.Verified (copy x) x.sent.text.parties.guarantor x.signed .yes ∧
    Issuance.Complete (copy x).text ∧ Intake.Duration.backwards (copy x).text=false := by
  have k : (copy x).text.issuerKind=.bank := rfl
  have m := Issuance.content (copy x) x.sent.text.parties.guarantor x.signed .yes
  simp only [k,true_or,true_and] at m
  unfold sealed
  by_cases h : readable x t=true
  · rw [if_pos h]
    simp [readable,m,Intake.left_iff,and_assoc] at h
    simp [h,eq_comm]
  · rw [if_neg h]
    simp [readable,m,Intake.left_iff,and_assoc] at h
    simp
    exact fun _ => h

theorem same (x t u a b) (l : sealed x t=some a) (r : sealed x u=some b) :
    a=b := ((issued ..).mp l).1.trans ((issued ..).mp r).1.symm

theorem depends (x t f n) : result x t f=some (.nominal n) ↔
    readable x t=true ∧
    ∃ z, (copy x).text.review=.ok (.independent z) ∧
      ∃ w, (Intake.chronology x.sent f t).windowAt z (.atMoment ⟨t.day,t.pos⟩)=.ok (some w) ∧
        w.first≤t.day ∧ t.day≤w.last ∧ z.issued≤t.day ∧
        Settlement.Calculates f t.day z.quantity n := by
  unfold result sealed
  split <;> simp_all [Intake.documented,Intake.chronology]

theorem unilateral (x t f a b) :
    (report x t f a).2.2.2=(report x t f b).2.2.2 := rfl

theorem rationale (x a) : (prepare x a).2.2=some true ↔
    a.interest=.yes ∨ a.interest=.unknown := by cases h : a.interest <;> simp [prepare,h,Issuance.interest]
end Dogma.Guarantee.Reliance
