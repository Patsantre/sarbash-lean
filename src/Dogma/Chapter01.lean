import Dogma.Foundations
import Dogma.Subsidiary
import Dogma.Bilateral
import Dogma.Third



set_option autoImplicit false
namespace Dogma.One
open Priority

inductive Origin where
  | loss (e : Item Gain.Damage)
  | windfall (e : Item Gain.Transfer)
  | returned (e : Item Delivery) (invalid : Bool)
  | corporate (e : Item Compact)
  deriving Repr, DecidableEq

def disclosed : Origin → Option Bond
  | .loss e => Gain.indemnity e
  | .windfall e => Gain.recover e
  | .returned e v => (Gain.restitute e.deal v [e]).head?
  | .corporate e => undertaken e

def subject : Origin → Subject
  | .loss _ => .harm
  | .windfall _ => .gain
  | .returned .. => .restitution
  | .corporate _ => .corporate

structure Question where
  fact : Origin
  issue : Issue
  evidence : Inquiry
  deriving Repr, DecidableEq

def review (a : Question) :=
  (disclosed a.fact).map fun b => (b,consideration (subject a.fact) a.issue a.evidence)

theorem consult_iff (a : Question) (b : Bond) :
    review a = some (b,.consider (.reached .obligation (.resolved (standard a.issue)))) ↔
      disclosed a.fact = some b ∧ Subsidiary (subject a.fact) a.evidence := by
  rw [←accesses_iff (i := a.issue)]
  cases h : disclosed a.fact <;> simp [review,h,accesses]

def fromGain (e : Item Gain.Transfer) (q : Inquiry) (offer : Nat) (x : Exceptions) :=
  (Gain.recover e).map fun b => (b,gainRefusal q b.units offer x)

theorem within_gain (e : Item Gain.Transfer) (q : Inquiry) (n : Nat) (x : Exceptions) (b : Bond) :
    fromGain e q n x = some (b,true) ↔
      Gain.Unjust e b ∧ Subsidiary .gain q ∧ 0 < n ∧ n < b.units ∧ NoException x := by
  rw [←Gain.recover_iff,←refusal_iff]
  cases h : Gain.recover e <;> simp [fromGain,h]
  rintro rfl; rfl

def alternative (x : Item Delivery) (q : Inquiry) (a : Accord) (got : Option (Item Delivery)) :=
  let op := Origin.returned x true
  (disclosed op).map fun b => substitute b q a got

theorem substitution (x : Item Delivery) (q : Inquiry) (a : Accord)
    (got : Option (Item Delivery)) (proper : x.what.giver ≠ x.what.recipient)
    (n : x.what.units > 0) :
    alternative x q a got = some 0 ↔ Replaced (Gain.restore x) q a got := by
  have hi : disclosed (.returned x true) = some (Gain.restore x) := by
    simp [disclosed,Gain.restitute,proper,n]
  simp only [alternative,hi,Option.map,Option.some.injEq]
  exact replacement_iff _ _ _ _ n

theorem no_new_liability (c : Third.Arrangement) (gs : List (Item Third.Grant)) (p q : Person)
    (h : Third.towards c gs p q = true) (xs : List Bilateral.Link)
    (partyOnly : ∀ x ∈ xs, x.duty.deal = c.key →
      x.duty.debtor = c.left ∨ x.duty.debtor = c.right) (d : Person) :
    Bilateral.existsLink c.key p d .allDuties xs = false := by
  obtain ⟨l,r,_⟩ := Third.never_party _ _ _ _ h
  rw [←Bool.not_eq_true,Bilateral.direction_iff]
  rintro ⟨x,hx,eq,hp,_⟩
  exact (partyOnly x hx eq).elim (fun e => l (hp.symm.trans e)) (fun e => r (hp.symm.trans e))

def harm : Item Gain.Damage := ⟨1,7,⟨1,1⟩,⟨22,20,10,true,true,100⟩⟩
def openClaim : Bond := ⟨4,7,4,.enrichment,20,10,.doAct,.money 1,100⟩

theorem same_deal :
    (review ⟨.loss harm,.place,gap⟩).map Prod.snd =
      some (.consider (.reached .obligation (.resolved ⟨316,0⟩))) ∧
    (review ⟨.corporate obligation,.penalty,gap⟩).map Prod.snd =
      some (.consider (.reached .obligation (.resolved ⟨23,2⟩))) ∧
    review ⟨.corporate {obligation with what := {obligation.what with undertakes := false}},
      .penalty,gap⟩ = none ∧
    fromGain (Gain.payment 100 0) gap 40 {} = some (openClaim,true) ∧
    fromGain (Gain.payment 100 0) gap 40 {usage := true} = some (openClaim,false) ∧
    fromGain (Gain.payment 100 60) gap 40 {} = some ({openClaim with units := 40},false) ∧
    fromGain (Gain.payment 100 100) gap 40 {} = none ∧
    alternative Gain.right gap agreement (some inLieu) = some 0 ∧
    alternative Gain.right gap agreement none = some 6 := by decide
end Dogma.One
