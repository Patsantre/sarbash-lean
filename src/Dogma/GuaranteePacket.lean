import Dogma.GuaranteeArithmetic
import Dogma.GuaranteeAll
import Dogma.GuaranteeOriginal
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement
open Guarantee.Call Guarantee.Review Guarantee.Ledger
open Obligations.IndependentGuarantee (Quantity)




structure File where
  original : Undertaking
  terms : Rule
  linked : Key
  stamps : List Appearance
  exhibits : List Key
  since : Option Nat
  limit : Nat
  filed : Time
  dispatched : Option Intake.Dispatch

def collect (x : Inquiry) : File :=
  ⟨x.base,x.terms,x.linked,x.stamps,x.exhibits,x.since,x.limit,x.filed,none⟩
def view (p : File) (n : Nat) : Inquiry :=
  ⟨{p.original with quantity:=.fixed n},p.terms,p.linked,n,p.stamps,p.exhibits,p.since,p.limit,p.filed⟩

theorem literal (x : Inquiry) (h : x.base.quantity=.fixed x.payable) :
    view (collect x) x.payable=x := by
  cases x with
  | mk g =>
    cases g
    simp only at h
    rw [h]
    rfl

theorem intact (p n f e t) :
    paperwork (view p n).base p.terms f=paperwork p.original p.terms f ∧
    submitted (view p n).base p.terms f p.filed=submitted p.original p.terms f p.filed ∧
    Recourse.linked (view p n).base p.terms f e t=Recourse.linked p.original p.terms f e t ∧
    (view p n).base.object=p.original.object ∧
    (view p n).base.parties=p.original.parties ∧ (view p n).base.id=p.original.id := by
  repeat' first | apply And.intro | rfl

def issuedFor (p : File) (f : Request) :=
  p.dispatched.any fun d => d.since==p.since && Intake.applicable d p.original p.terms (point f.main.sent)

theorem issued_iff (p f) : issuedFor p f=true ↔
    ∃ d, p.dispatched=some d ∧ d.since=p.since ∧ d.text=p.original ∧ d.filing=p.terms ∧
      Intake.Left d (point f.main.sent) ∧
      Intake.openWindow (some (Intake.inspect (Intake.original d)
        (Intake.chronology d silent (point f.main.sent)) (point f.main.sent)))=true := by
  cases h : p.dispatched <;> simp [issuedFor,h,Option.any,Intake.effective,and_assoc]

def relevant : List Aspect := [.writing,.notification,.supply]
def ordinary (p : File) (f : Request) (m : Aspect → Bool) :=
  relevant.all fun a => applies p.original.object f.subject a m == .ordinary

theorem ordinary_iff (p f m) : ordinary p f m=true ↔
    f.subject=p.original.object ∧ ((∃ k, p.original.object=.money k) ∨
      (m .writing=true ∧ m .notification=true ∧ m .supply=true)) := by
  simp only [ordinary,List.all_eq_true,beq_iff_eq,compatible_iff]
  constructor
  · intro h
    obtain ⟨j,k⟩ := h .writing (by decide)
    refine ⟨j,?_⟩
    rcases k with g|c
    · exact Or.inl g
    by_cases z : ∃ k, p.original.object=.money k
    · exact Or.inl z
    exact Or.inr ⟨c,(h .notification (by decide)).2.resolve_left z,
      (h .supply (by decide)).2.resolve_left z⟩
  rintro ⟨h,k⟩ a ha
  refine ⟨h,?_⟩
  rcases k with z|⟨x,y,w⟩
  · exact Or.inl z
  right
  simp [relevant] at ha
  rcases ha with rfl|rfl|rfl <;> assumption

def transfer (p : File) (f : Request) (e : Item Payment) (t : Moment) :=
  applyTo p.original f.main.demand t e && decide (0<e.what.units)

theorem transfer_iff (p f e t) : transfer p f e t=true ↔
    e.deal=p.original.id ∧ e.what.guarantor=p.original.parties.guarantor ∧
    e.what.beneficiary=p.original.parties.named ∧ e.what.asset=p.original.object ∧
    e.what.received=true ∧ p.original.issued.through e.time=true ∧
    e.time.through t=true ∧ e.what.call=f.main.demand ∧ 0<e.what.units := by
  simp only [transfer,Bool.and_eq_true,post_iff,decide_eq_true_eq,and_assoc,and_self]

end Dogma.Guarantee.Settlement
