import Dogma.GuaranteeEnd
import Dogma.GuaranteePrincipalFile



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord
open Obligations.IndependentGuarantee.Release
open Guarantee.Review (point)

structure Deal where
  wording : Agreement Key Person
  received : Call.Time

def isWord (g : Undertaking) (x : Letter) (p q : Person) :=
  x.guarantee==g.id && x.sender==p && x.toParty==q && x.authorized && x.operative
def Speaks (g : Undertaking) (x : Letter) (p q : Person) :=
  x.guarantee=g.id ∧ x.sender=p ∧ x.toParty=q ∧ x.authorized=true ∧ x.operative=true

theorem words (g x p q) : isWord g x p q=true ↔ Speaks g x p q := by
  simp [isWord,Speaks,and_assoc]

def formed (g : Undertaking) (opened cut : Moment) (d : Deal) :=
  let a := d.wording
  let i := g.parties.guarantor
  let b := g.parties.named
  opened.through (point a.offer.made) &&
  (point a.offer.made).through (point a.offerReceived) &&
  (point a.offerReceived).through (point a.acceptance.made) &&
  (point a.acceptance.made).through (point d.received) &&
  (point d.received).through cut && a.offer.text==a.acceptance.text &&
  ((isWord g a.offer i b && isWord g a.acceptance b i) ||
    (isWord g a.offer b i && isWord g a.acceptance i b))

def Mutual (g : Undertaking) (opened cut : Moment) (d : Deal) :=
  let a := d.wording
  let i := g.parties.guarantor
  let b := g.parties.named
  opened.through (point a.offer.made)=true ∧
  (point a.offer.made).through (point a.offerReceived)=true ∧
  (point a.offerReceived).through (point a.acceptance.made)=true ∧
  (point a.acceptance.made).through (point d.received)=true ∧
  (point d.received).through cut=true ∧ a.offer.text=a.acceptance.text ∧
  ((Speaks g a.offer i b ∧ Speaks g a.acceptance b i) ∨
    (Speaks g a.offer b i ∧ Speaks g a.acceptance i b))

theorem formed_iff (g opened cut d) : formed g opened cut d=true ↔ Mutual g opened cut d := by
  simp only [Mutual,formed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,words,and_assoc]

structure Delivery where
  item : Return Key Person
  time : Moment

def restored (g : Undertaking) (opened cut : Moment) (x : Delivery) :=
  x.item.guarantee==g.id && x.item.recipient==g.parties.guarantor &&
  x.item.forHolder==g.parties.named && x.item.item != .copyOnly &&
  opened.through x.time && x.time.through cut

theorem restore_iff (g a t x) : restored g a t x=true ↔
    x.item.guarantee=g.id ∧ x.item.recipient=g.parties.guarantor ∧
    x.item.forHolder=g.parties.named ∧ x.item.item≠.copyOnly ∧
    a.through x.time=true ∧ x.time.through t=true := by
  simp [restored,and_assoc]



def register (g : Undertaking) (d : Deal) (need : Bool) :=
  let r : Register := {}
  r.apply g.id g.parties.guarantor (fun _ => g.parties.named) need d.received
    (.agreement d.wording {} none)

def expected (g : Undertaking) (d : Deal) (need : Bool) : Register :=
  if need then {pending:=[⟨.agreement,d.received,g.parties.named,{}⟩]}
  else {ends:=[⟨d.received,.agreement,{}⟩]}

theorem before (a b : Call.Time) (h : (point a).through (point b)=true) :
    b.before a=false := by
  simp [point,Moment.through_iff] at h
  simp [Obligations.Surety.Moment.before];omega

def fromParty (l : Letter) (id sender recipient : Key) :=
  l.guarantee=id && l.sender=sender && l.toParty=recipient && l.authorized && l.operative



def diff {α : Type} [DecidableEq α] (a b : α) := a != b
theorem diff_key (a b : Nat) : diff a b = (a != b) := by
  apply Bool.eq_iff_iff.mpr
  simp [diff]

def agree (g : Undertaking) (d : Deal) : Except Issue Bool := do
  let first := d.wording.offer
  let last := d.wording.acceptance
  let holder := g.parties.named
  let bank := g.parties.guarantor
  if diff first.guarantee g.id || diff last.guarantee g.id then return false
  if d.received.before last.made || last.made.before d.wording.offerReceived ||
      d.wording.offerReceived.before first.made then throw .chronology
  if diff first.text last.text then return false
  let direct := fromParty first g.id bank holder && fromParty last g.id holder bank
  let reverse := fromParty first g.id holder bank && fromParty last g.id bank holder
  if !direct && !reverse then return false
  if diff holder holder || diff holder holder then throw .holderInTransit
  return true

def carry (g : Undertaking) (d : Deal) (need : Bool) : Except Issue Register := do
  if !(← agree g d) then return {}
  return expected g d need

theorem sameStep (g d need) : register g d need=carry g d need := by
  cases need <;> rfl

theorem prior (g a t d need) (ok : Mutual g a t d) :
    register g d need=.ok (expected g d need) := by
  obtain ⟨_,u,w,v,_,word,direct⟩ := ok
  have h₁ := before _ _ u
  have h₂ := before _ _ w
  have h₃ := before _ _ v
  have auth (p q) (l : Letter) (h : Speaks g l p q) : fromParty l g.id p q=true := by
    obtain ⟨i,j,k,m,n⟩ := h
    simp [fromParty,i,j,k,m,n]
  have ok : agree g d=.ok true := by
    rcases direct with ⟨l,r⟩|⟨l,r⟩ <;>
      simp [agree,diff_key,l.1,r.1,h₁,h₂,h₃,word,auth _ _ _ l,auth _ _ _ r,
        bind,Except.bind,pure,Except.pure]
  rw [sameStep,carry,ok]
  rfl

end Dogma.Guarantee.End.Accord
