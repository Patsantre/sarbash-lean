import Dogma.ForfeitLawTrials
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace Dogma.Forfeit.Law.Pressure
open Obligations.Penalty (Tariff)
open Writing (Offer Valid)

inductive Reading where | printed | inferred
  deriving DecidableEq, Repr

def direction (v : Reading) (b : Bond) : Person × Person :=
  match v with
  | .printed => (b.creditor,b.debtor)
  | .inferred => (b.debtor,b.creditor)



inductive Act where | induce | propose
  deriving DecidableEq, Repr

structure Message where
  act : Act
  fromParty : Person
  toParty : Person
  debt : Key
  episode : Key
  clause : Key
  rate : Nat
  deriving DecidableEq, Repr

structure Situation where
  b : Bond
  episode : Key
  clause : Key
  original : Nat
  cut : Moment
  deriving DecidableEq, Repr

def visible (s : Situation) (m : Item Message) :=
  m.deal==s.b.deal && m.what.debt==s.b.key && m.what.episode==s.episode &&
  m.what.clause==s.clause && m.time.through s.cut

def OnRecord (s : Situation) (m : Item Message) :=
  m.deal=s.b.deal ∧ m.what.debt=s.b.key ∧ m.what.episode=s.episode ∧
  m.what.clause=s.clause ∧ m.time.through s.cut=true

def asUrged (v : Reading) (s : Situation) (m : Item Message) :=
  visible s m && m.what.act==.induce &&
  (m.what.fromParty,m.what.toParty)==direction v s.b &&
  decide (s.b.debtor≠s.b.creditor ∧ m.what.rate<s.original)

def asProposed (s : Situation) (m : Item Message) :=
  visible s m && m.what.act==.propose &&
  m.what.fromParty==s.b.debtor && m.what.toParty==s.b.creditor &&
  decide (s.b.debtor≠s.b.creditor ∧ m.what.rate<s.original)

theorem urge_iff (v s m) :
    asUrged v s m=true ↔
    OnRecord s m ∧ m.what.act=.induce ∧
    (m.what.fromParty,m.what.toParty)=direction v s.b ∧
    s.b.debtor≠s.b.creditor ∧ m.what.rate<s.original := by
  simp [asUrged,visible,OnRecord,and_assoc]

theorem proposal_iff (s m) :
    asProposed s m=true ↔ OnRecord s m ∧ m.what.act=.propose ∧
      m.what.fromParty=s.b.debtor ∧ m.what.toParty=s.b.creditor ∧
      s.b.debtor≠s.b.creditor ∧ m.what.rate<s.original := by
  simp [asProposed,visible,OnRecord,and_assoc]

theorem changes (b : Bond) :
    direction .printed b≠direction .inferred b ↔ b.debtor≠b.creditor := by
  simp [direction,eq_comm]

theorem neverBoth (s m) (h : asUrged .printed s m=true) :
    asUrged .inferred s m=false ∧ asProposed s m=false := by
  obtain ⟨_,a,g,j,_⟩ := (urge_iff ..).mp h
  constructor
  · apply Bool.eq_false_iff.mpr;intro k
    exact (changes s.b).mpr j (g.symm.trans ((urge_iff ..).mp k).2.2.1)
  · simp [asProposed,a]


def chain (v : Reading) (s : Situation) (xs : List (Item Message)) :=
  Trace.ordered xs && xs.any fun a => asUrged v s a &&
    xs.any fun b => asProposed s b && a.time.earlier b.time && a.what.rate==b.what.rate

theorem chain_iff (v s xs) :
    chain v s xs=true ↔ Trace.Admissible xs ∧
      ∃ a ∈ xs, asUrged v s a=true ∧ ∃ b ∈ xs, asProposed s b=true ∧
      a.time.earlier b.time=true ∧ a.what.rate=b.what.rate := by
  simp only [chain,Trace.ordered_iff,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc]

def say (s : Situation) (k : Act) (p q n : Nat) : Message :=
  ⟨k,p,q,s.b.key,s.episode,s.clause,n⟩

def exchange (v : Reading) (s : Situation) (n : Nat) (t : Moment) :=
  [Item.mk 1 s.b.deal t (say s .induce (direction v s.b).1 (direction v s.b).2 n),
   Item.mk 2 s.b.deal s.cut (say s .propose s.b.debtor s.b.creditor n)]

theorem witness (v u : Reading) (s : Situation) (n : Nat) (t : Moment)
    (a : s.b.debtor≠s.b.creditor) (z : n<s.original) (early : t.earlier s.cut=true) :
    chain v s (exchange u s n t)=true ↔ v=u := by
  have e : t.through s.cut=true := by simp [Moment.through,early]
  have cut : s.cut.through s.cut=true := by simp [Moment.through]
  cases v <;> cases u <;>
    simp [chain,exchange,Trace.ordered,asUrged,asProposed,visible,say,direction,
      a,Ne.symm a,z,early,e,cut]
end Dogma.Forfeit.Law.Pressure
