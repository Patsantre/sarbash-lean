import Dogma.SuretyDocuments
import Dogma.SuretyTotal
set_option autoImplicit false
namespace Dogma.Personal.Papers
open Transfer Exceptions
open Obligations.Surety (Component)

theorem bound_iff (f x p) : bound f x p=true ↔
    Pecuniary f.primary.b ∧ f.paid.delivery.what.object=f.primary.b.object ∧
    f.primary.b.units=x.price+x.interest+max x.clause x.provenLoss+x.suitCosts ∧
    p.total=f.paid.attributed ∧ p.price ≤ Volume.slice x f.i.covers .principal ∧
    p.previous ≤ Volume.slice x f.i.covers .interest ∧
    p.penalty ≤ Volume.slice x f.i.covers .penalty ∧
    p.loss ≤ Volume.slice x f.i.covers .damages ∧
    p.costs ≤ Volume.slice x f.i.covers .courtCosts := by
  simp only [bound,monetary_iff,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,(Volume.whole x).1,and_assoc]

theorem held (f x p) (ok : bound f x p=true) :
    f.paid.attributed ≤ Volume.value x f.i.covers ∧
      p.breakdown.capital+p.breakdown.previousInterest+p.breakdown.other=f.paid.attributed := by
  obtain ⟨_,_,_,a,b,c,d,e,k⟩ := (bound_iff ..).mp ok
  simp only [Parts.total] at a
  simp only [Volume.value,Parts.breakdown]
  omega

def convey (r : Exceptions.Reading) (f : Fund) (x : Volume.Claim)
    (p : Parts) (xs : List Clause) (t : Moment) :=
  if bound f x p && retains r f.i .title xs==some true then result f t else none

theorem convey_iff (r f x p xs t z) : convey r f x p xs t=some z ↔
    bound f x p=true ∧ retains r f.i .title xs=some true ∧ Law f t ∧ made f=z := by
  rw [←title]
  unfold convey
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq] at h
  · simp only [h,true_and]
  · exact iff_of_false (by intro k;cases k) (fun k => h ⟨k.1,k.2.1⟩)

theorem sameTitle (r f x p xs t z) (h : convey r f x p xs t=some z) :
    {f.secured with units:=f.primary.b.units}=f.primary.b ∧
    z.successor={f.secured with creditor:=f.i.surety,units:=f.paid.attributed} := by
  exact fixedInstrument _ _ _ ((title ..).mpr ((convey_iff ..).mp h).2.2)

def topic : What → Issue
  | .endorsement => .security
  | _ => .documents




def deliver (r : Exceptions.Reading) (v : Reading) (f : Fund)
    (x : Volume.Claim) (p : Parts) (xs : List Clause) (t : Moment) (q : What) (a : Act) :=
  if bound f x p && retains r f.i .title xs==some true then
    (retains r f.i (topic q) xs).bind fun g => respond v f t q a g
  else none

theorem deliver_iff (r v f x p xs t q a n d) :
    deliver r v f x p xs t q a=some (n,d) ↔
    bound f x p=true ∧ retains r f.i .title xs=some true ∧
    ∃ g, retains r f.i (topic q) xs=some g ∧ respond v f t q a g=some (n,d) := by
  unfold deliver
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq] at h
  · simp only [h,true_and,Option.bind_eq_some]
  · exact iff_of_false (by intro k; cases k) (fun k => h ⟨k.1,k.2.1⟩)

theorem noUncovered (r v f x p xs t q a n d)
    (ok : deliver r v f x p xs t q a=some (n,d)) :
    n=f.paid.attributed ∧ n ≤ Volume.value x f.i.covers ∧ d≤n ∧
    a.quantity≤n ∧ (a.category=.endorsement → f.primary.terms.security=some a.key) := by
  obtain ⟨b,_,g,_,u⟩ := (deliver_iff ..).mp ok
  obtain ⟨eq,l,m⟩ := attributed _ _ _ _ _ _ _ _ u
  obtain ⟨z,h,_,j,_⟩ := (respond_iff ..).mp u
  rw [((extent _ _ _ h).2.2.2.2.1)] at j
  exact ⟨eq,eq.symm ▸ (held f x p b).1,m,l,j⟩

theorem remainder (r v f x p xs t q a n d)
    (ok : deliver r v f x p xs t q a=some (n,d)) :
    ∃ z g, convey r f x p xs t=some z ∧ retains r f.i (topic q) xs=some g ∧
      n=z.successor.units ∧
      (if g && wanted v q && applicable z q then d+amount z f.i q t a=n else d=0) := by
  obtain ⟨h,k,g,l,w⟩ := (deliver_iff ..).mp ok
  obtain ⟨z,e,cap,_,rfl,rfl⟩ := (respond_iff ..).mp w
  refine ⟨z,g,by simp [convey,h,k,e],l,rfl,?_⟩
  unfold outstanding
  split
  · apply Nat.sub_add_cancel
    unfold amount
    repeat' split
    all_goals omega
  · rfl

namespace EvidenceTest
def cost : Volume.Claim := ⟨60,0,40,0,0⟩
def debt : Parts := ⟨40,0,0,0,0⟩
def fine : Parts := ⟨0,0,40,0,0⟩
def fines : Fund := {credit 40 with i:={bank with covers:=Volume.sanction}}
def bare : Fund :=
  let f := credit 40
  {f with primary:={f.primary with terms:={f.primary.terms with security:=none}}}
def z : Act := {send .endorsement 40 with key:=9}
def ask (f : Fund) (p : Parts) (q : What) (a : Act) (xs := ([] : List Clause))
    (r := Exceptions.Reading.literal) :=
  deliver r .forDebtor f cost p xs ⟨3,1⟩ q a
def lost := [{pd .security with effective:=.unknown}]
theorem changes :
    ask fines debt .underlying (send .underlying 40)=none ∧
    ask (altered fines (.work 5) .doAct) fine .underlying (send .underlying 40)=none ∧
    ask (altered fines (.thing 9) .doAct) fine .underlying (send .underlying 40)=none ∧
    ask (altered (credit 40) (.money 1) .abstain) debt .underlying (send .underlying 40)=none ∧
    ask {fines with paid:={fines.paid with delivery:={fines.paid.delivery with
         what:={fines.paid.delivery.what with object:=.money 2}}}} fine .underlying (send .underlying 40)=none ∧
    ask fines fine .underlying {send .underlying 40 with toParty:=7}=some (40,40) ∧
    ask fines fine .underlying (send .underlying 40)=some (40,0) ∧
    ask fines fine .underlying (send .underlying 41)=none ∧
    ask fines fine .underlying (send .receipt 40)=some (40,40) ∧
    ask fines fine .underlying (send .underlying 25) lost=some (40,15) ∧
    ask fines fine .endorsement z lost=none ∧
    ask fines fine .endorsement z=some (40,0) ∧
    ask fines fine .endorsement {z with key:=8}=none ∧
    ask bare debt .endorsement z=none ∧
    ask bare debt .endorsement (send .receipt 40)=some (40,0) ∧
    ask fines fine .endorsement (send .receipt 40) [pd .security]=some (40,0) ∧
    ask fines fine .endorsement (send .receipt 40) [pd .security] .exposition=some (40,40) ∧
    ask fines fine .endorsement (send .receipt 40) [kp .security] .exposition=some (40,0) := by
  repeat' first | apply And.intro | rfl
def revised (deal currency : Nat) :=
  let f := altered (credit 40) (.money currency) .doAct
  {f with
    primary:={f.primary with b:={f.primary.b with deal:=deal}}
    move:={f.move with deal:=deal},paid:={f.paid with delivery:={f.paid.delivery with deal:=deal}}}
def shift (f : Fund) :=
  (convey .literal f cost debt [] ⟨3,1⟩).map fun z => z.successor.units

theorem boundTwice :
    let changed := revised 12 2
    let f := credit 40
    shift f=some 40 ∧ shift (revised 11 2)=none ∧ shift (revised 12 1)=none ∧
    shift changed=none ∧ shift {changed with secured:=changed.primary.b}=some 40 ∧
    shift {f with secured:={f.secured with units:=120}}=some 40 ∧
    shift {f with secured:={f.secured with source:=28}}=none ∧
    shift {f with secured:={f.secured with basis:=.injury}}=none ∧
    ask changed debt .underlying (send .underlying 40)=none := by
  dsimp only; repeat' first | apply And.intro | rfl

end EvidenceTest
end Dogma.Personal.Papers
