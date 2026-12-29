import Dogma.CessionAuthorityTests
import Dogma.CessionFiction



set_option autoImplicit false
namespace Dogma.Cession.Priority.Later
open Exchange (File)

structure Payment where
  receipt : Item Delivery
  relied : Move
  agent : Bool
  deriving Repr, DecidableEq

def paid (p : Payment) : Paid :=
  let x := p.receipt
  ⟨x.uid,x.what.forKey,x.what.giver,x.what.recipient,p.agent,x.what.units,x.time,p.relied⟩

def accepted (a b : File) (p : Payment) (seen : Moment) :=
  let x := p.receipt
  Power.money a seen [] && Power.money b seen [] && onMoney a.right.b &&
    x.deal==a.right.b.deal && x.what.object==a.right.b.object &&
    decide (x.what.units≤a.right.b.units) && b.m.date.earlier x.time &&
    x.time.through seen && x.uid != a.m.id && x.uid != b.m.id && wrong a.m b.m (paid p)

theorem entered (a b p seen) :
    accepted a b p seen=true ↔
    let x := p.receipt
    Power.money a seen []=true ∧ Power.money b seen []=true ∧ onMoney a.right.b=true ∧
    x.deal=a.right.b.deal ∧ x.what.object=a.right.b.object ∧ x.what.units≤a.right.b.units ∧
    b.m.date.earlier x.time=true ∧ x.time.through seen=true ∧
    x.uid≠a.m.id ∧ x.uid≠b.m.id ∧ sameSource a.m b.m=true ∧
    a.m.date.earlier b.m.date=true ∧ b.m.date.through x.time=true ∧
    p.relied=b.m ∧ x.what.forKey=a.m.key ∧ x.what.giver=a.m.debtor ∧
    x.what.recipient=b.m.next ∧ p.agent=false ∧ 0<x.what.units := by
  simp [accepted,trace,paid,and_assoc]

inductive Debtor where | uninformed | informed | tie | badTime
  deriving Repr, DecidableEq

def debtor (a : Move) (p : Payment) (b : Mail.Box) :=
  let t := p.receipt.time
  if !Mail.sequenceOK b a t then Debtor.badTime
  else if Mail.Fiction.priorLetter b t a then .informed
  else if Mail.seen b t a then .tie else .uninformed

theorem unaware (a p b) :
    debtor a p b=.uninformed ↔
    Mail.ConsistentDates b a p.receipt.time ∧
    ∀ l ∈ b.letters, ¬Mail.Effective b.view a p.receipt.time l := by
  have eq : (∀ l ∈ b.letters, ¬Mail.Effective b.view a p.receipt.time l) ↔
      Mail.seen b p.receipt.time a=false := by
    rw [←Bool.not_eq_true,Mail.notified]
    simp
  rw [eq,←Mail.sequence_iff]
  have g := @Mail.Fiction.noticed b p.receipt.time a
  cases h : Mail.sequenceOK b a p.receipt.time <;> cases k : Mail.Fiction.priorLetter b p.receipt.time a <;>
    cases j : Mail.seen b p.receipt.time a <;> simp [debtor,h,k,j] at g ⊢

inductive Context where | described | quoted
  deriving Repr, DecidableEq
inductive TestTime where | second | payment
  deriving Repr, DecidableEq
inductive Attribution where | documented | personal
  deriving Repr, DecidableEq

structure Reading where
  voice : Voice
  context : Context
  instant : TestTime
  awareness : Attribution
  deriving Repr, DecidableEq

def letters (v : Attribution) (a : Move) (ns : List Notice) :=
  if v=.personal then ⟨a.key,a.id,a,a.old,.actual,a.date,a.date⟩::ns else ns

def decideAt (v : TestTime) (p : Payment) :=
  match v with | .second => p.relied.date | .payment => p.receipt.time

def applies (v : Context) (d : Debtor) := v=.quoted ∨ d=.uninformed
instance (v d) : Decidable (applies v d) := by unfold applies;infer_instance

structure Answer where
  to : Person
  seller : Person
  receiver : Person
  amount : Nat
  notice : Debtor
  former : Evidence
  later : Evidence
  options : Allocation
  deriving Repr, DecidableEq

def assess (v : Reading) (a b : File) (p : Payment) (box : Mail.Box) (seen : Moment)
    (ns : List Notice) (complete : Bool) :=
  let d := debtor a.m p box
  let h := letters v.awareness a.m ns
  let t := decideAt v.instant p
  let x := knows a.m a.m.old t seen h complete
  let y := knows a.m b.m.next t seen h complete
  Answer.mk a.m.next a.m.old b.m.next p.receipt.what.units d x y
    (if applies v.context d then bearers v.voice x y else [])

def review (v : Reading) (x y : File) (p : Payment) (box : Mail.Box) (seen : Moment)
    (ns : List Notice) (complete : Bool) := do
  let (a,b) ← Power.choose x y seen
  guard (accepted a b p seen)
  return assess v a b p box seen ns complete

theorem result (v x y p box seen ns complete z) :
    review v x y p box seen ns complete=some z ↔
    ∃ a b, Power.choose x y seen=some (a,b) ∧ accepted a b p seen=true ∧
      assess v a b p box seen ns complete=z := by
  cases h : Power.choose x y seen with
  | none => simp [review,h]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [review,h,guard]
    constructor
    · exact fun ⟨g,r⟩ => ⟨a,b,⟨rfl,rfl⟩,g,r⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,g,r⟩
      exact ⟨g,r⟩

theorem participants {v x y p box seen ns complete z}
    (ok : review v x y p box seen ns complete=some z) :
    z.to≠z.receiver ∧ z.receiver=p.receipt.what.recipient ∧ z.seller=p.relied.old ∧
    z.amount=p.receipt.what.units ∧ z.options=
      (if applies v.context z.notice then bearers v.voice z.former z.later else []) := by
  obtain ⟨a,b,h,g,rfl⟩ := (result ..).mp ok
  obtain ⟨_,_,_,diff⟩ := Power.reason h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,w,_,_,i,_,_,r,_⟩ := (entered ..).mp g
  exact ⟨diff,r.symm,by rw [i];exact ((common ..).mp w).2.2.2.1,rfl,rfl⟩

theorem transferRisk {a b p box seen ns complete z v}
    (ok : accepted a b p seen=true)
    (eq : assess ⟨v,.quoted,.payment,.documented⟩ a b p box seen ns complete=z) :
    risk v a.m b.m (paid p) seen ns complete=some z.options := by
  subst z
  have w := (Bool.and_eq_true .. ▸ ok).2
  rw [risk,if_pos w]
  rfl
end Dogma.Cession.Priority.Later
