import Dogma.ForfeitFile
import Obligations.PenaltyJudgment


set_option autoImplicit false
namespace Dogma.Forfeit.Court
open Obligations.Penalty (Origin)
open Redress.Fault (Finding visible)

structure Matter where
  docket : Key
  penalty : Key
  debtor : Person
  creditor : Person
  source : Origin
  businessPerson : Bool
  enterprise : Bool
  amount : Nat
  deriving DecidableEq

structure Motion where
  docket : Key
  penalty : Key
  sender : Person
  seeksReduction : Bool
  filed : Moment
  deriving DecidableEq, Repr

structure Context where
  docket : Key
  penalty : Key
  debtor : Person
  creditor : Person
  deriving DecidableEq

structure Proofs where
  about : Context
  heard : Moment
  requests : List Motion
  obvious : Finding
  extraordinary : Finding
  danger : Finding
  alreadyReceived : Bool
  deriving DecidableEq

structure Reading where
  byActivity : Bool
  exceptionalForStatute : Bool
  increaseAsContract : Bool
  demandRealGain : Bool
  allowWitness : Bool
  deriving DecidableEq
def text : Reading := ⟨false,false,false,false,false⟩

def contract (v : Reading) (o : Origin) :=
  o==Origin.contract || (o==Origin.increasedStatute && v.increaseAsContract)
def trader (v : Reading) (m : Matter) :=
  if v.byActivity then m.enterprise else m.businessPerson
def addresses (m : Matter) (t : Moment) (x : Motion) :=
  x.docket==m.docket && x.penalty==m.penalty && x.seeksReduction && x.filed.through t

def asked (v : Reading) (m : Matter) (e : Proofs) :=
  e.requests.any fun x => addresses m e.heard x && (x.sender==m.debtor || v.allowWitness)

def Filed (v : Reading) (m : Matter) (e : Proofs) :=
  ∃ x ∈ e.requests, x.docket=m.docket ∧ x.penalty=m.penalty ∧ x.seeksReduction=true ∧
    x.filed.through e.heard=true ∧ (x.sender=m.debtor ∨ v.allowWitness=true)

theorem asked_iff (v m e) : asked v m e=true ↔ Filed v m e := by
  simp [asked,addresses,List.any_eq_true,Filed,and_assoc]

def sameMatter (m : Matter) (e : Proofs) :=
  e.about == Context.mk m.docket m.penalty m.debtor m.creditor && m.debtor != m.creditor

theorem sameMatter_iff (m e) : sameMatter m e = true ↔
    e.about.docket = m.docket ∧ e.about.penalty = m.penalty ∧
    e.about.debtor = m.debtor ∧ e.about.creditor = m.creditor ∧ m.debtor ≠ m.creditor := by
  cases e with
  | mk a _ _ _ _ _ _ =>
    cases a
    simp [sameMatter,and_assoc]

def power (v : Reading) (m : Matter) (e : Proofs) :=
  let k := contract v m.source
  sameMatter m e && visible e.obvious e.heard==Evidence.yes &&
    (!trader v m || (asked v m e &&
      (!(k || v.exceptionalForStatute) || visible e.extraordinary e.heard==Evidence.yes) &&
      (!k || (visible e.danger e.heard==Evidence.yes && (!v.demandRealGain || e.alreadyReceived)))))

def Can (v : Reading) (m : Matter) (e : Proofs) :=
  sameMatter m e=true ∧ visible e.obvious e.heard=.yes ∧ (trader v m=true →
    Filed v m e ∧
    ((contract v m.source=true ∨ v.exceptionalForStatute=true) → visible e.extraordinary e.heard=.yes) ∧
    (contract v m.source=true → visible e.danger e.heard=.yes ∧
      (v.demandRealGain=true → e.alreadyReceived=true)))

theorem power_iff (v m e) : power v m e=true ↔ Can v m e := by
  unfold Can
  rw [← asked_iff]
  cases a : trader v m <;> cases b : contract v m.source <;>
    cases c : v.exceptionalForStatute <;> cases d : v.demandRealGain <;>
    simp [power,a,b,c,d,and_assoc]

theorem personal (m e) (a : m.businessPerson=false) :
    power text m e=true ↔ sameMatter m e=true ∧ visible e.obvious e.heard=.yes := by
  simp [power_iff,Can,text,trader,a]
theorem special (m e) (a : m.businessPerson=true) (b : m.source=.contract) :
    power text m e=true ↔ sameMatter m e=true ∧ visible e.obvious e.heard=.yes ∧ Filed text m e ∧
      visible e.extraordinary e.heard=.yes ∧ visible e.danger e.heard=.yes := by
  simp [power_iff,Can,trader,text,contract,a,b]
theorem statutory (m e) (a : m.businessPerson=true) (b : m.source=.statute) :
    power text m e=true ↔ sameMatter m e=true ∧ visible e.obvious e.heard=.yes ∧ Filed text m e := by
  simp [power_iff,Can,trader,text,contract,a,b]

inductive Minimum where | preserve | allowZero deriving Repr, DecidableEq
def lowers (u : Minimum) (m : Matter) (n : Nat) :=
  decide (n<m.amount) && (u==Minimum.allowZero || decide (0<n))
def accepted (v : Reading) (u : Minimum) (m : Matter) (e : Proofs) (n : Nat) :=
  n==m.amount || (power v m e && lowers u m n)

theorem result (v u m e n) : accepted v u m e n=true ↔
    n=m.amount ∨ (Can v m e ∧ n<m.amount ∧ (u=.allowZero ∨ 0<n)) := by
  simp [accepted,lowers,power_iff,and_assoc]

def orders (v u) (m : Matter) (e : Proofs) := (throughZero m.amount).filter (accepted v u m e)
theorem orders_iff (v u m e n) : n ∈ orders v u m e ↔
    n=m.amount ∨ (Can v m e ∧ n<m.amount ∧ (u=.allowZero ∨ 0<n)) := by
  rw [← result]
  simp only [orders,List.mem_filter,throughZero_iff]
  exact ⟨And.right,fun h => ⟨by rcases (result ..).mp h with rfl|⟨_,p,_⟩ <;> omega,h⟩⟩

theorem keep (v u) (m : Matter) (e : Proofs) : m.amount ∈ orders v u m e :=
  (orders_iff ..).mpr (Or.inl rfl)
theorem smaller (v m e) :
    (∃ n ∈ orders v .preserve m e, n<m.amount) ↔ Can v m e ∧ 1<m.amount := by
  constructor
  · rintro ⟨n,z,h⟩
    rcases (orders_iff ..).mp z with rfl|⟨c,_,a|p⟩
    · omega
    · contradiction
    exact ⟨c,by omega⟩
  rintro ⟨c,p⟩
  exact ⟨1,(orders_iff ..).mpr (.inr ⟨c,p,.inr (by decide)⟩),p⟩
end Dogma.Forfeit.Court
