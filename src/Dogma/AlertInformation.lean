import Dogma.AlertOmission
import Dogma.AlertDemand
import Dogma.PledgeReview




set_option autoImplicit false
namespace Dogma.Personal.Alert.Information
open Secondary.Warning (Process DeliveryRecord Proper)
open Transfer.Collateral (Case)

inductive Step where | inform | bringIn
  deriving Repr, DecidableEq

def can (p : Process) (t : Moment) : Step → Bool
  | .inform => p.called.earlier t
  | .bringIn => p.suit.any fun u => p.called.through u.2 && u.2.earlier t

theorem possible (p t) :
    (can p t .inform=true ↔ p.called.earlier t=true) ∧
    (can p t .bringIn=true ↔ ∃ i u, p.suit=some (i,u) ∧
      p.called.through u=true ∧ u.earlier t=true) := by
  cases k : p.suit with
  | none => simp [can,k,Option.any]
  | some z => cases z;simp [can,k,Option.any,and_assoc]

theorem actual (p : Process) (t : Moment) (es)
    (ok : ∀ i u, p.suit=some (i,u) → p.called.through u=true)
    (h : summoned p t es=true) :
    ∃ e∈es, can p e.time .bringIn=true ∧ e.time.earlier t=true := by
  obtain ⟨i,u,g,e,m,a⟩ := (summoned_iff ..).mp h
  exact ⟨e,m,(possible ..).2.mpr ⟨_,_,g,ok _ _ g,a.2.2.2.2.1⟩,a.2.2.2.2.2⟩

def toldBefore (f : File) (d : Defect) :=
  returned (atPayment f) d.available d.id f.told
def warned (f : File) :=
  notice .claim (atPayment f).p f.stop f.letters f.joined ||
    f.issues.any (toldBefore f) ||
    f.proof.any fun g => returned (atPayment f) g.available g.id f.sent

theorem common (f) : warned f=true ↔
    notice .claim (atPayment f).p f.stop f.letters f.joined=true ∨
    (∃ d∈f.issues, toldBefore f d=true) ∨
    ∃ g∈f.proof, returned (atPayment f) g.available g.id f.sent=true := by
  simp [warned,List.any_eq_true,or_assoc]

def informed (e : Evidence) (delivered : Bool) :=
  e.meet (if delivered then .yes else .unknown)

def possibilities (f : File) (d : Defect) (debtor surety : Evidence) :=
  [(false,false),(false,true),(true,false),(true,true)].filter fun p =>
    (informed debtor (warned f || toldBefore f d)).allows p.1 &&
    (informed surety (toldBefore f d)).allows p.2

theorem informed_iff (e sent k) : k ∈ (informed e sent).options ↔
    e.allows k=true ∧ (sent=true → k=true) := by
  rw [Evidence.option_iff,informed,Evidence.meet_iff]
  cases sent <;> simp [Evidence.allows]

theorem versions (f d x y a b) :
    (a,b)∈possibilities f d x y ↔
    x.allows a=true ∧ y.allows b=true ∧
      (warned f=true → a=true) ∧ (toldBefore f d=true → a=true ∧ b=true) := by
  have all : (a,b)∈[(false,false),(false,true),(true,false),(true,true)] := by
    cases a <;> cases b <;> decide
  simp only [possibilities,List.mem_filter,all,true_and,Bool.and_eq_true,
    ←Evidence.option_iff,informed_iff]
  cases warned f <;> cases toldBefore f d <;> simp [and_assoc,and_left_comm,and_comm,Evidence.option_iff]

theorem informedOnce (f d e x y a b) (i : e∈f.issues)
    (t : toldBefore f e=true) :
    (a,b)∈possibilities f d x y ↔
      x.allows a=true ∧ y.allows b=true ∧ a=true ∧ (toldBefore f d=true → b=true) := by
  have k := (common f).mpr (.inr (.inl ⟨e,i,t⟩))
  cases a <;> cases b <;> simp [versions,k]

def risks (v : Subject) (w : Basis) (r : Consequence) (b : Case)
    (f : File) (d : Defect) (claim : Bond) (a s : Evidence) :=
  match oppose v w r f d b.payment b.claim b.paid b.reading b.clauses claim b.cut with
  | some false =>
    decide (d∈f.issues) && d.available.earlier f.stop &&
      decide ((false,false)∈possibilities f d a s)
  | _ => false

theorem bothUnaware (v w r b f d claim a s) :
    risks v w r b f d claim a s=true ↔
    oppose v w r f d b.payment b.claim b.paid b.reading b.clauses claim b.cut=some false ∧
    d∈f.issues ∧ d.available.earlier f.stop=true ∧
    a.allows false=true ∧ s.allows false=true ∧ warned f=false ∧ toldBefore f d=false := by
  cases h : oppose v w r f d b.payment b.claim b.paid b.reading b.clauses claim b.cut with
  | none => simp [risks,h]
  | some x => cases x <;> simp [risks,h,versions,and_assoc]

theorem transferred (v w r b f d claim a s) (h : risks v w r b f d claim a s=true) :
    f.stop.through b.cut=true ∧ claim.creditor=f.p.obligation.additional ∧
    claim.debtor=f.p.obligation.debt.debtor ∧ claim.units=b.payment.paid.attributed :=
  afterPayment _ _ _ _ _ _ _ _ _ _ _ _ _ ((bothUnaware ..).mp h).1
end Dogma.Personal.Alert.Information
