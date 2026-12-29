import Dogma.WindupGoods
set_option autoImplicit false
namespace Dogma.Windup

inductive Source where | statute | legalAct | agreement
  deriving Repr, DecidableEq

structure Mandate where
  basis : Source
  validFrom : Moment
  registry : Key
  original : Person
  successor : Person
  beneficiary : Person
  deal : Deal
  debt : Key
  operative : Bool
  deriving Repr, DecidableEq

def legal (q : Book) (m : Mandate) :=
  m.basis != .agreement && m.validFrom.through q.entry.when && m.registry==q.entry.id &&
    m.original==q.entry.entity && m.original==q.obligation.debtor &&
    m.successor != m.original && m.successor != q.obligation.creditor &&
    m.beneficiary==q.obligation.creditor && m.deal==q.obligation.deal &&
    m.debt==q.obligation.key && m.operative

def Legal (q : Book) (m : Mandate) :=
  (m.basis=.statute ∨ m.basis=.legalAct) ∧ m.validFrom.through q.entry.when=true ∧
    m.registry=q.entry.id ∧ m.original=q.entry.entity ∧ m.original=q.obligation.debtor ∧
    m.successor≠m.original ∧ m.successor≠q.obligation.creditor ∧ m.beneficiary=q.obligation.creditor ∧
    m.deal=q.obligation.deal ∧ m.debt=q.obligation.key ∧ m.operative=true

theorem founded (q m) : legal q m=true ↔ Legal q m := by
  cases k : m.basis <;> simp [legal,Legal,k,and_assoc]

inductive Data where
  | noException (role : Cession.Side) (confirmed : Evidence)
  | transferred (r : Cession.Right) (e : Cession.Event) (permitted : Bool)
  | reassigned (m : Mandate)
  deriving Repr, DecidableEq
inductive Reason where | settled | transferred | ceased | reassigned
  deriving Repr, DecidableEq
structure Result where
  status : Reason
  active : Option Bond
  ended : Nat
  deriving Repr, DecidableEq

def vacant (n : Nat) : Result :=
  if n=0 then ⟨.settled,none,0⟩ else ⟨.ceased,none,n⟩

def assigned (q : Book) (m : Mandate) : Result :=
  if (rest q).units=0 then vacant 0
  else ⟨.reassigned,some (Cession.replace (rest q) .debtor m.successor),0⟩



def decideCase (q : Book) (c s : Moment) : Data → Option Result
  | .noException u h => (writeOff q u c s h).map vacant
  | .transferred r e ok =>
    (assign q r e c s ok).map fun z => ⟨.transferred,some z.acquired.b,z.prior.b.units⟩
  | .reassigned m =>
    if valid q && status q.entry c s== .ended && legal q m then some (assigned q m) else none

theorem ordinaryCase (q c s u h z) :
    decideCase q c s (.noException u h)=some z ↔
    ∃ n, writeOff q u c s h=some n ∧ vacant n=z := by
  simp only [decideCase,Option.map_eq_some']

theorem previous (q c s r e ok z) :
    decideCase q c s (.transferred r e ok)=some z ↔
    ∃ a, assign q r e c s ok=some a ∧
      Result.mk .transferred (some a.acquired.b) a.prior.b.units=z := by
  simp only [decideCase,Option.map_eq_some']

theorem statutory (q c s m z) :
    decideCase q c s (.reassigned m)=some z ↔
    Record q ∧ Closed q.entry c s ∧ Legal q m ∧ assigned q m=z := by
  simp [decideCase,records,completed,founded,and_assoc]

def continuing (z : Result) := (z.active.map Bond.units).getD 0

theorem total (q c s v z) (h : decideCase q c s v=some z) :
    (atClose q).credited+continuing z+z.ended=q.obligation.units := by
  cases v with
  | noException u f =>
    obtain ⟨n,g,rfl⟩ := (ordinaryCase ..).mp h
    have m := conservation _ _ _ _ _ _ g
    cases n <;> simpa [continuing,vacant] using m
  | transferred r e ok =>
    obtain ⟨a,g,rfl⟩ := (previous ..).mp h
    exact (survivor _ _ _ _ _ _ _ g).1
  | reassigned m =>
    obtain ⟨_,_,_,rfl⟩ := (statutory ..).mp h
    have t : (atClose q).credited+(rest q).units=q.obligation.units :=
      (settle_iff _ _ _ |>.mp rfl).1
    by_cases k : (rest q).units=0 <;>
      simpa [continuing,assigned,k,Cession.replace,vacant] using t

theorem destination (q c s m b n)
    (h : decideCase q c s (.reassigned m)=some ⟨.reassigned,some b,n⟩) :
    b.debtor=m.successor ∧ b.creditor=q.obligation.creditor ∧
    b.units=(rest q).units ∧ b.key=q.obligation.key ∧ n=0 ∧ Legal q m := by
  obtain ⟨_,_,v,r⟩ := (statutory ..).mp h
  unfold assigned at r
  split at r
  · simp [vacant] at r
  · cases r
    exact ⟨rfl,rfl,rfl,rfl,rfl,v⟩
end Dogma.Windup
