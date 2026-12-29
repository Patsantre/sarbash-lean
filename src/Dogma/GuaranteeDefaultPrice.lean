import Dogma.GuaranteeEnforcement
import Dogma.InterestDamage



set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Delay
open Review (Parcel.linked Parcel.before Dates Span)
open Obligations.IndependentGuarantee (LiabilityLimit)
def subject : Asset → Object
  | .money k => .money k
  | .bonds k | .shares k => .right k
  | .genericGoods k => .thing k
def debt (x : Delay.Case) : Bond :=
  let g := x.d.text
  ⟨x.request.main.demand,g.id,g.secured,.guarantee,g.parties.guarantor,
    g.parties.named,.doAct,subject g.object,x.request.requested⟩
def convert (e : Item Ledger.Payment) : Item Dogma.Delivery :=
  ⟨e.uid,e.deal,e.time,⟨e.what.call,e.what.guarantor,e.what.beneficiary,subject e.what.asset,e.what.units⟩⟩
def payments (x : Delay.Case) (t : Moment) :=
  ((Review.Parcel.before t x.paid).filter (Review.Parcel.linked (record x) t)).map convert
theorem samePayment (x t a) : a ∈ payments x t ↔
    ∃ e ∈ x.paid, e.time.through t=true ∧ Ledger.applyTo x.d.text x.request.main.demand t e=true ∧
      convert e=a := by
  simp [payments,Review.Parcel.before,Review.Parcel.linked,record,List.mem_map,List.mem_filter,and_assoc]

structure Data where
  finding : Key
  evidence : Key
  liability : Nat → Evidence
  rates : Overdue.PublicationFile.Papers
  year : Nat → Nat
  scale : Nat
  proof : Option Overdue.Period.Damage.Proof
  noPenalty : Evidence



def episode (x : Delay.Case) (w : Dates) (t : Moment) (d : Data) : Overdue.Period.Case :=
  let s := Moment.mk (w.last+1) 0
  let b := debt x
  ⟨⟨⟨b,.other b.key,some s.day,.yes,0,0,0⟩,payments x t,t.day,none⟩,
    ⟨b,d.finding,t,some s.day,⟨d.evidence,b.deal,s,.named b.key .yes⟩,none⟩,s,t.day,t⟩

def base (x : Delay.Case) (w : Dates) (t : Moment) (d : Data) :=
  d.noPenalty==Evidence.yes && d.finding != x.request.main.demand && d.evidence != x.request.main.demand &&
    (payments x t).all (fun e => e.time != Moment.mk (w.last+1) 0)

def raw (x : Delay.Case) (w : Dates) (t : Moment) (d : Data) :=
  Overdue.Period.Damage.recover .offset (episode x w t d) d.liability d.rates d.scale d.year d.proof

def ceiling (x : Delay.Case) (r : Reach) (b : Blame) (n : Nat) :=
  match (paper x).text.liabilityLimit with
  | .ordinary => some n
  | .additional k => award r .undertaking b (some k) n
  | .includingPrincipal k => award r .undertaking b (some (k-x.request.requested)) n
  | .interpretationRequired => none

def account (x : Delay.Case) (w : Dates) (t : Moment) (d : Data) (r : Reach) (b : Blame) :=
  if base x w t d then
    (raw x w t d).map fun z =>
      (z.interest,z.supplement,ceiling x r b (z.interest+z.supplement.getD 0))
  else none

def figure (x : Delay.Case) (t : Moment) (v : Span) (d : Data) (r : Reach) (b : Blame) := do
  let (w,_,some n,a,s) ← report x t v .common | none
  match s with
  | .delay => some (n-a,account x w t d r b)
  | .paidInTime => some (n-a,some (0,none,some 0))
  | _ => some (n-a,none)

theorem net (x w t d r b i k n) :
    account x w t d r b=some (i,some k,n) ↔
      base x w t d=true ∧
      Overdue.Period.bill .quotation (episode x w t d) d.liability d.rates d.scale d.year=some i ∧
      (∃ p, d.proof=some p ∧ Overdue.Period.Damage.proved (episode x w t d) p=true ∧ p.loss.units-i=k) ∧
      ceiling x r b (i+k)=n := by
  cases h : base x w t d
  · simp [account,h]
  have z := Overdue.Period.Damage.accounted (episode x w t d) d.liability d.rates d.scale d.year d.proof i k
  simp only [true_and,eq_self]
  rw [←and_assoc,←z]
  simp only [account,h,if_true,raw,Option.map_eq_some',true_and]
  constructor
  · rintro ⟨⟨u,s⟩,y,k'⟩
    simp only [Prod.mk.injEq] at k'
    obtain ⟨rfl,rfl,k'⟩ := k'
    exact ⟨y,k'⟩
  · rintro ⟨y,k'⟩
    exact ⟨⟨i,some k⟩,y,by simp [k']⟩

theorem timely (x t v d r b w m n a)
    (h : report x t v .common=some (w,m,some n,a,.paidInTime)) :
    figure x t v d r b=some (n-a,some (0,none,some 0)) := by simp [figure,h]
end Dogma.Guarantee.Ceiling.Delay
