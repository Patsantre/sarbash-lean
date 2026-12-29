import Dogma.GuaranteeCertificate
import Dogma.GuaranteeNewText
import Dogma.GuaranteeInside
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Guarantee.Revision.Relay
open Certificate Redraft
abbrev MediumOfWriting := Obligations.IndependentGuarantee.Medium

structure Leg where
  author : Person
  recipient : Person
  atTime : Moment
  copy : Paper



structure File where
  d : Intake.Dispatch
  mode : MediumOfWriting
  signature : Option Person
  copy : Paper
  certify : List Attestation
  inventory : Evidence
  onward : Option Leg

def reserved : Obligations.IndependentGuarantee.ReservedPower Key :=
  {scope:=.changeAmount,withAssent:=true,condition:=some 9}
def right : Authority := ⟨[.amount],some 9,none,true⟩
def original (d : Intake.Dispatch) (m : MediumOfWriting) : Paper :=
  let page := Intake.original d
  ⟨{page with writing:={page.writing with medium:=m},reservedPowers:=[reserved]},d.since⟩
def path (x : File) : Delivery :=
  if x.d.step.recipient=x.d.text.parties.principal then .viaPrincipal else .directly
def legs (x : File) (cut : Moment) :=
  let p := x.d.text.parties
  let first := Review.point x.d.step.atTime
  match path x,x.onward with
  | .directly,none => x.d.step.recipient==p.named && first.earlier cut
  | .viaPrincipal,some u =>
      u.author==p.principal && u.recipient==p.named && u.copy==x.copy &&
      first.earlier u.atTime && u.atTime.earlier cut
  | _,_ => false
def delivered (x : File) (cut : Moment) :=
  three x.d.text.parties && Intake.left x.d cut && x.d.step.action==.handedOver &&
    x.copy==original x.d x.mode &&
    (x.mode != .paper || x.signature==some x.d.text.parties.guarantor) &&
    examine x.copy x.d.text.parties.guarantor x.certify x.inventory==.accepted && legs x cut

theorem delivered_iff (x cut) :
    delivered x cut=true ↔ three x.d.text.parties=true ∧ Intake.Left x.d cut ∧
    x.d.step.action=.handedOver ∧ x.copy=original x.d x.mode ∧
    (x.mode≠.paper ∨ x.signature=some x.d.text.parties.guarantor) ∧
    Verified x.copy x.d.text.parties.guarantor x.certify x.inventory ∧ legs x cut=true := by
  simp [delivered,Intake.left_iff,verified_iff,and_assoc]

theorem onwardCopy (x cut) (h : delivered x cut=true) (p : path x=.viaPrincipal) :
    x.d.step.recipient=x.d.text.parties.principal ∧
    ∃ u, x.onward=some u ∧ u.author=x.d.text.parties.principal ∧
      u.recipient=x.d.text.parties.named ∧ u.copy=original x.d x.mode ∧
      (Review.point x.d.step.atTime).earlier u.atTime=true ∧ u.atTime.earlier cut=true := by
  obtain ⟨_,_,_,c,_,_,h⟩ := (delivered_iff ..).mp h
  have who : x.d.step.recipient=x.d.text.parties.principal := by
    unfold path at p; split at p <;> simp_all
  cases u : x.onward <;> simp [legs,p,u,c,who,and_assoc] at h ⊢
  exact h

def edition (x : File) : Edition := ⟨x.d.text.id,x.d.text,right⟩



structure ConsentOfPrincipal where
  document : Amendment
  assent : Approval

def change (x : File) (w : Amendment) (old : Nat) (facts : List Key) (b : Endorsement)
    (t : Moment) (v : Reach) (a : Option ConsentOfPrincipal) :=
  if delivered x w.offer.delivered && (replacement (edition x) w old facts [b] t .receipt).isSome &&
      a.all (fun e => e.document==w) then
    pairAt x.d.text silent w.offer right facts b.notice .receipt t t v (path x)
      (a.map ConsentOfPrincipal.assent)
  else none

theorem attested (x w old facts b t v a z) :
    change x w old facts b t v a=some z ↔ delivered x w.offer.delivered=true ∧
      (∃ n, Ready (edition x) w old n facts [b] t .receipt) ∧
      (∀ u, a=some u → u.document=w) ∧
      pairAt x.d.text silent w.offer right facts b.notice .receipt t t v (path x)
        (a.map ConsentOfPrincipal.assent)=some z := by
  have yes : (replacement (edition x) w old facts [b] t .receipt).isSome=true ↔
      ∃ n, Ready (edition x) w old n facts [b] t .receipt := by
    rw [Option.isSome_iff_exists]
    simp only [replace_iff]
    exact ⟨fun ⟨_,n,j,_⟩ => ⟨n,j⟩,fun ⟨n,j⟩ => ⟨_,n,j,rfl⟩⟩
  rw [← yes]
  unfold change
  split <;> cases a <;> simp_all [Option.all,and_assoc]
  rename_i u h
  intro d n r e
  exact False.elim (h d n r e)
end Dogma.Guarantee.Revision.Relay
