import Dogma.PublicReply
import Dogma.OffsetConditions
set_option autoImplicit false



namespace Dogma.Secondary.Means

def could (a : Relation) (v : Offset.Reading) (pair : Offset.Pair) (t : Moment) :=
  pair.active.b == a.debt && pair.passive.b.key != a.debt.key &&
  a.debt.conduct == .doAct && pair.passive.b.conduct == .doAct &&
  Offset.reciprocal a.debt pair.passive.b &&
  Offset.sameKind pair.active pair.passive && Offset.available v pair t

def SetOff (a : Relation) (v : Offset.Reading) (pair : Offset.Pair) (t : Moment) :=
  pair.active.b = a.debt ∧ pair.passive.b.key ≠ a.debt.key ∧
  a.debt.conduct = .doAct ∧ pair.passive.b.conduct = .doAct ∧
  a.debt.debtor = pair.passive.b.creditor ∧ a.debt.creditor = pair.passive.b.debtor ∧
  pair.active.b.object = pair.passive.b.object ∧
  ((∃ c, pair.active.b.object = .money c) ∨ (∃ g, pair.active.b.object=.thing g) ∧ pair.active.fungible = true ∧ pair.passive.fungible = true) ∧
  Offset.Clear v pair t

theorem could_iff (a : Relation) (v : Offset.Reading) (pair : Offset.Pair) (t : Moment) :
    could a v pair t = true ↔ SetOff a v pair t := by
  simp [could,SetOff,Offset.reciprocal,Offset.kind_iff,Offset.available_iff,and_assoc]

structure Account where
  owner : Person
  holder : Person
  debtKey : Key
  deal : Deal
  currency : Key
  asOf : Moment
  permitted : Bool
  available : Nat
  deriving DecidableEq, Repr

def withdraw (a : Relation) (b : Account) :=
  if a.debt.debtor = b.owner ∧ a.debt.creditor = b.holder ∧
     a.debt.key = b.debtKey ∧ a.debt.deal=b.deal ∧ a.debt.conduct=.doAct ∧
     a.debt.object=.money b.currency ∧ b.permitted = true then b.available else 0

theorem funds (a : Relation) (b : Account) (n : Nat) (pos : 0 < n) :
    n ≤ withdraw a b ↔ a.debt.debtor = b.owner ∧ a.debt.creditor = b.holder ∧
      a.debt.key = b.debtKey ∧ a.debt.deal=b.deal ∧ a.debt.conduct=.doAct ∧
      a.debt.object=.money b.currency ∧ b.permitted = true ∧ n ≤ b.available := by
  unfold withdraw; split
  · simp_all
  · simp [Nat.ne_of_gt pos,←and_assoc];simp_all [and_assoc]

inductive Reading where | uncovered | exhaust | complete
  deriving DecidableEq, Repr

structure Means where
  setoff : Nat
  direct : Nat
  shared : Nat
  deriving DecidableEq, Repr

def availableAt (a : Relation) (b : Account) (t : Moment) :=
  if b.asOf=t then withdraw a b else 0

theorem availableAt_iff (a b t n) (pos : 0<n) :
    n ≤ availableAt a b t ↔ b.asOf=t ∧ a.debt.debtor=b.owner ∧ a.debt.creditor=b.holder ∧
    a.debt.key=b.debtKey ∧ a.debt.deal=b.deal ∧ a.debt.conduct=.doAct ∧
    a.debt.object=.money b.currency ∧ b.permitted=true ∧ n≤b.available := by
  by_cases h : b.asOf=t <;> simp [availableAt,h,funds a b n pos,Nat.ne_of_gt pos]

private def supportedAmounts (a : Relation) (v : Offset.Reading) (p : Offset.Pair) (bank : Account) (t : Moment)
    (common : Nat) : Means :=
  ⟨if could a v p t then min a.debt.units p.passive.b.units else 0,availableAt a bank t,common⟩

def union (q : Means) := q.setoff + q.direct - q.shared
def admissible (q : Means) := decide (q.shared ≤ q.setoff ∧ q.shared ≤ q.direct)

theorem range (q : Means) (n : Nat) : admissible q = true ∧ union q = n ↔
    q.setoff ≤ n ∧ q.direct ≤ n ∧ n ≤ q.setoff+q.direct ∧ q.shared+n=q.setoff+q.direct := by
  simp [admissible,union];omega

theorem all_unions (p q n : Nat) :
    (∃ k, admissible ⟨p,q,k⟩ = true ∧ union ⟨p,q,k⟩ = n) ↔
    max p q ≤ n ∧ n ≤ p+q := by
  simp only [range]
  constructor
  · rintro ⟨_,h⟩;omega
  · intro h; exact ⟨p+q-n,by omega⟩

def access (v : Reading) (due available : Nat) :=
  match v with
  | .uncovered => due - available
  | .exhaust => if available = 0 then due else 0
  | .complete => if due ≤ available then 0 else due

theorem size (v : Reading) (m n z : Nat) (pos : 0 < z) :
    z ≤ access v m n ↔ z ≤ m ∧
      ((v = .uncovered ∧ z+n ≤ m) ∨ (v = .exhaust ∧ n = 0) ∨ (v = .complete ∧ n < m)) := by
  cases v <;> simp [access]
  · omega
  · split <;> omega
  · split <;> omega

theorem endpoints (v : Reading) (m n : Nat) :
    access v m 0 = m ∧ (m ≤ n → access v m n = 0) ∧
    access .exhaust m n ≤ access v m n ∧ access v m n ≤ access .complete m n := by
  cases v <;> simp only [access,if_true,true_and] <;> repeat' first | omega | split

structure Snapshot where
  requestId : Key
  asOf : Moment
  balance : Nat
  amounts : Means
  deriving DecidableEq, Repr



def quote (a : Relation) (v : Offset.Reading) (p : Offset.Pair) (bank : Account) (t : Moment)
    (common request balance : Nat) : Option Snapshot :=
  if bank.asOf=t then some ⟨request,t,balance,supportedAmounts a v p bank t common⟩ else none

theorem quote_iff (a v p bank t common request balance s) :
    quote a v p bank t common request balance=some s ↔
      bank.asOf=t ∧ s=⟨request,t,balance,⟨if could a v p t then min a.debt.units p.passive.b.units
        else 0,withdraw a bank,common⟩⟩ := by
  by_cases h : bank.asOf=t <;> simp [quote,h,supportedAmounts,availableAt,eq_comm (a:=s)]

def current (id original paid : Nat) (cut : Moment) (s : Snapshot) :=
  s.requestId == id && s.asOf == cut && s.balance + paid == original && admissible s.amounts

structure Assessment where
  debt : Nat
  eligible : Nat
  accessible : Nat
  maySeek : Nat
  deriving Repr, DecidableEq

def review (v : Reading) (id original paid eligible bound : Nat) (cut : Moment)
    (e : Option Snapshot) : Option Assessment := do
  let s ← e
  if current id original paid cut s && decide (eligible ≤ s.balance) then
    some ⟨s.balance,eligible,min eligible (union s.amounts),min bound (access v eligible (union s.amounts))⟩
  else none

theorem review_iff (v : Reading) (id o p d b : Nat) (t : Moment)
    (e : Option Snapshot) (z : Assessment) :
    review v id o p d b t e = some z ↔
      ∃ s, e = some s ∧ s.requestId = id ∧ s.asOf = t ∧ s.balance+p = o ∧
        admissible s.amounts = true ∧ d ≤ s.balance ∧ z.debt = s.balance ∧
        z.eligible = d ∧ z.accessible = min d (union s.amounts) ∧
        z.maySeek = min b (access v d (union s.amounts)) := by
  cases e <;> cases z <;> simp [review,bind,Option.bind,current,and_assoc]
  intro _ _ _ _ _
  constructor <;> rintro ⟨e,f,g,h⟩ <;> exact ⟨e.symm,f.symm,g.symm,h.symm⟩

theorem intact (v : Reading) (id o p d b : Nat) (t : Moment)
    (e : Option Snapshot) (z : Assessment) (h : review v id o p d b t e = some z) :
    z.debt+p = o ∧ z.maySeek ≤ d ∧ z.maySeek ≤ b ∧ d ≤ z.debt := by
  obtain ⟨s,_,_,_,k,_,hd,hz,_,_,w⟩ := (review_iff ..).mp h
  have le := (endpoints v d (union s.amounts)).2.2.2
  have maxLe : access .complete d (union s.amounts) ≤ d := by
    simp only [access];split <;> omega
  omega
end Dogma.Secondary.Means
