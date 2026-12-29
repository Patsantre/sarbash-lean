import Dogma.GuaranteePacket
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement
open Guarantee.Call Guarantee.Review Guarantee.Ledger
open Obligations.IndependentGuarantee (Quantity)

inductive Reason where
  | notRecorded | notEstablished | dates | otherSubject | adapt | noCalculation | rejected
  deriving DecidableEq, Repr

abbrev Figures := Nat × Nat × Nat




def run (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (m : Aspect → Bool) : Except Reason Figures :=
  if transfer p f e t then
    if !issuedFor p f then .error .notEstablished else
    if p.original.issued.day ≤ p.original.last then
      if f.subject=p.original.object then
        if ordinary p f m && Unified.monetary p.original.object then
          match resolve data e.time.day p.original.quantity with
          | none => .error .noCalculation
          | some n =>
            match Unified.withInspection (view p n) f e t with
            | none => .error .rejected
            | some z => .ok z
        else .error .adapt
      else .error .otherSubject
    else .error .dates
  else .error .notRecorded

def Logged (p : File) (f : Request) (e : Item Payment) (t : Moment)
    (data : Feed) (m : Aspect → Bool) (z : Figures) :=
  transfer p f e t=true ∧ issuedFor p f=true ∧ p.original.issued.day ≤ p.original.last ∧
  f.subject=p.original.object ∧ (ordinary p f m && Unified.monetary p.original.object)=true ∧
  ∃ n, resolve data e.time.day p.original.quantity=some n ∧
    Unified.withInspection (view p n) f e t=some z

theorem run_iff (p f e t data m z) :
    run p f e t data m=.ok z ↔ Logged p f e t data m z := by
  unfold run Logged
  cases issued : issuedFor p f
  · simp [issued]; split <;> simp
  simp only [Bool.not_true,Bool.false_eq_true,if_false,eq_self_iff_true,true_and]
  split
  · next a =>
    split
    · next b =>
      split
      · next c =>
        split
        · next g =>
          simp only [a,b,c,g,true_and]
          cases resolve data e.time.day p.original.quantity with
          | none => simp
          | some k =>
            cases k' : Unified.withInspection (view p k) f e t <;> simp [k']
        · next g => simp [g]
      · next g => simp [g]
    · next g => simp [g]
  · next g => simp [g]

def report (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (m : Aspect → Bool) :=
  (if transfer p f e t then some e else none,run p f e t data m)

theorem receipt (p f e t data m) :
    (report p f e t data m).1=some e ↔ transfer p f e t=true := by
  cases h : transfer p f e t <;> simp [report,h]

theorem onDate {p f e t data m z} (h : run p f e t data m=.ok z) :
    (report p f e t data m).1=some e ∧
    (∀ a ∈ relevant, applies p.original.object f.subject a m=.ordinary) ∧
    ∃ n, Determined data e.time.day p.original.quantity n ∧
      0<e.what.units ∧ e.what.units≤f.requested ∧ f.requested≤n ∧
      z.1 + e.what.units=n ∧ z.2.1 + e.what.units=f.requested ∧ z.2.2=e.what.units ∧
      paperwork p.original p.terms f=true ∧ submitted p.original p.terms f p.filed=true ∧
      p.linked=p.original.secured ∧
      ∃ u, arrived f=some u ∧ (point u).earlier e.time=true := by
  obtain ⟨a,_,_,_,w,n,k,v⟩ := (run_iff ..).mp h
  obtain ⟨_,c,rfl⟩ := (Unified.inspection_iff ..).mp v
  obtain ⟨_,_,b,l,_,cap,_,_,_,_,_,_,_,_,_,_,_,pos,paid,y,rest⟩ := c.1
  change f.requested≤n at cap
  have w := (Bool.and_eq_true ..).mp w |>.1
  simp only [ordinary,List.all_eq_true,beq_iff_eq] at w
  refine ⟨(receipt ..).mpr a,w,n,sound k,pos,paid,cap,?_,?_,rfl,b,y,l,rest⟩
  · change n-e.what.units+e.what.units=n
    omega
  change f.requested-e.what.units+e.what.units=f.requested
  omega



theorem sameDocument {p f e t data m z} (h : run p f e t data m=.ok z) :
    ∃ d, p.dispatched=some d ∧ d.since=p.since ∧ d.text=p.original ∧ d.filing=p.terms ∧
      Intake.Left d (point f.main.sent) ∧
      ∃ n, Determined data e.time.day d.text.quantity n ∧ z.1+e.what.units=n ∧
        submitted d.text d.filing f p.filed=true := by
  obtain ⟨d,j,u,b,g,r,_⟩ := (issued_iff ..).mp ((run_iff ..).mp h).2.1
  obtain ⟨_,_,n,k,_,_,_,c,_,_,_,s,_⟩ := onDate h
  exact ⟨d,j,u,b,g,r,n,by rw [b];exact k,c,by rw [b,g];exact s⟩

end Dogma.Guarantee.Settlement
