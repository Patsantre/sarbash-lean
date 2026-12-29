import Dogma.CessionPublic
import Dogma.TransferExtent
set_option autoImplicit false




namespace Dogma.Cession

inductive Side where | creditor | debtor
  deriving DecidableEq, Repr

def replace (b : Bond) (side : Side) (person : Person) :=
  match side with
  | .creditor => {b with creditor:=person}
  | .debtor => {b with debtor:=person}

def Content (a b : Bond) :=
  b.key = a.key ∧ b.deal = a.deal ∧ b.source = a.source ∧ b.basis = a.basis ∧
    b.conduct = a.conduct ∧ b.object = a.object ∧ b.units = a.units

theorem replace_iff (b a : Bond) (s : Side) (p : Person) :
    replace b s p = a ↔ Content b a ∧
      ((s = .creditor ∧ a.debtor = b.debtor ∧ a.creditor = p) ∨
       (s = .debtor ∧ a.creditor = b.creditor ∧ a.debtor = p)) := by
  constructor
  · rintro rfl;cases s <;> simp [replace,Content]
  · cases a;cases s <;> simp [Content,replace] <;> intros <;> simp_all

def address (a b : Bond) :=
  b.key==a.key && b.deal==a.deal && b.creditor==a.creditor && b.debtor==a.debtor



def portfolio (xs : List Bond) (a : Bond) (s : Side) (p : Person) :=
  let n := replace a s p
  if a.debtor≠a.creditor ∧ p≠a.debtor ∧ p≠a.creditor ∧ a.units>0 ∧
    xs.filter (address a)=[a] ∧ xs.filter (address n)=[] then
    some (xs.map fun b => if b=a then n else b)
  else none

theorem portfolio_iff (xs a s p ys) :
    portfolio xs a s p=some ys ↔
      a.debtor≠a.creditor ∧ p≠a.debtor ∧ p≠a.creditor ∧ a.units>0 ∧
      xs.filter (address a)=[a] ∧ xs.filter (address (replace a s p))=[] ∧
      (xs.map fun b => if b=a then replace a s p else b)=ys := by
  simp only [portfolio]
  split
  · next h =>
      obtain ⟨e,d,c,u,m,k⟩ := h
      exact ⟨fun t => ⟨e,d,c,u,m,k,Option.some.inj t⟩,fun t => congrArg some t.2.2.2.2.2.2⟩
  · next h =>
      constructor
      · intro f; cases f
      · rintro ⟨e,d,c,u,m,k,_⟩; exact False.elim (h ⟨e,d,c,u,m,k⟩)

theorem untouched (xs : List Bond) (a : Bond) (s : Side) (p : Person) (b : Bond) (ys)
    (h : portfolio xs a s p=some ys) (old : b≠a) (new : b≠replace a s p) :
    b ∈ ys ↔ b ∈ xs := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := (portfolio_iff ..).mp h
  rw [List.mem_map]
  constructor
  · rintro ⟨d,m,g⟩
    split at g
    · exact False.elim (new g.symm)
    · exact g ▸ m
  · exact fun k => ⟨b,k,if_neg old⟩

theorem acquired (xs a s p ys) (h : portfolio xs a s p=some ys) :
    a ∈ xs ∧ replace a s p ∈ ys ∧ Content a (replace a s p) := by
  obtain ⟨_,_,_,_,w,_,rfl⟩ := (portfolio_iff ..).mp h
  have k : a ∈ xs.filter (address a) := by rw [w]; simp
  have m := (List.mem_filter.mp k).1
  exact ⟨m,List.mem_map.mpr ⟨a,m,if_pos rfl⟩,((replace_iff ..).mp rfl).1⟩

inductive Kind where | ordinary | maintenance | bodily | otherInseparable
  deriving DecidableEq, Repr

structure Right where
  b : Bond
  char : Kind
  terms : Replacement.Attributes
  deriving Repr, DecidableEq

structure Move where
  id : Key
  deal : Deal
  key : Key
  debtor : Person
  old : Person
  next : Person
  date : Moment
  deriving Repr, DecidableEq

def sameRight (r : Right) (m : Move) :=
  r.b.deal == m.deal && r.b.key == m.key && r.b.debtor == m.debtor &&
    r.b.creditor == m.old && m.old != m.next && m.debtor != m.next && m.old != m.debtor

def Matches (r : Right) (m : Move) :=
  r.b.deal = m.deal ∧ r.b.key = m.key ∧ r.b.debtor = m.debtor ∧ r.b.creditor = m.old ∧
    m.old ≠ m.next ∧ m.debtor ≠ m.next ∧ m.old ≠ m.debtor

theorem matches_iff (r : Right) (m : Move) : sameRight r m = true ↔ Matches r m := by
  simp [sameRight,Matches,and_assoc]

inductive Gate where | early | mismatch | noDebt | personal | pass
  deriving DecidableEq, Repr

def inspect (r : Right) (m : Move) (t : Moment) : Gate :=
  if !m.date.through t then .early
  else if !sameRight r m then .mismatch
  else if r.b.units = 0 then .noDebt
  else if r.char != .ordinary then .personal
  else .pass

theorem pass_iff (r : Right) (m : Move) (t : Moment) :
    inspect r m t = .pass ↔ m.date.through t = true ∧ Matches r m ∧
      0 < r.b.units ∧ r.char = .ordinary := by
  simp only [←matches_iff]
  cases w : m.date.through t <;> cases e : sameRight r m <;> by_cases u : r.b.units = 0 <;>
    by_cases k : r.char = .ordinary <;> simp [inspect,w,e,k,u,Nat.pos_iff_ne_zero]

theorem reason (r : Right) (m : Move) (t : Moment) :
    (inspect r m t = .early ↔ m.date.through t = false) ∧
    (inspect r m t = .mismatch ↔ m.date.through t = true ∧ ¬Matches r m) ∧
    (inspect r m t = .noDebt ↔ m.date.through t = true ∧ Matches r m ∧ r.b.units = 0) ∧
    (inspect r m t = .personal ↔ m.date.through t = true ∧ Matches r m ∧
      0 < r.b.units ∧ r.char ≠ .ordinary) := by
  simp only [←matches_iff]
  cases w : m.date.through t <;> cases e : sameRight r m <;> by_cases u : r.b.units = 0 <;>
    by_cases k : r.char = .ordinary <;> simp [inspect,w,e,k,u,Nat.pos_iff_ne_zero]

structure Share where
  prior : Right
  acquired : Right
  source : Key
  atDate : Moment
  deriving Repr, DecidableEq

def splitAt (r : Right) (m : Move) (n : Nat) : Share :=
  ⟨{r with b:={r.b with units:=r.b.units-n}},
   {r with b:={r.b with creditor:=m.next,units:=n}},m.id,m.date⟩

def Split (r : Right) (m : Move) (n : Nat) (s : Share) :=
  s.prior = {r with b:={r.b with units:=r.b.units-n}} ∧
  s.acquired = {r with b:={r.b with creditor:=m.next,units:=n}} ∧
  s.source = m.id ∧ s.atDate = m.date

theorem split_iff (r : Right) (m : Move) (n : Nat) (s : Share) :
    splitAt r m n = s ↔ Split r m n s := by
  constructor
  · rintro rfl;exact ⟨rfl,rfl,rfl,rfl⟩
  · cases s;simp only [Split];rintro ⟨rfl,rfl,rfl,rfl⟩;rfl

theorem remains (r : Right) (m : Move) (n : Nat) (s : Share) (w : Split r m n s)
    (le : n ≤ r.b.units) :
    s.acquired.b.units+s.prior.b.units = r.b.units ∧ s.acquired.b.debtor = r.b.debtor ∧
      s.acquired.b.key = r.b.key ∧ s.acquired.b.creditor = m.next ∧
      s.acquired.terms = r.terms ∧ s.prior.b.creditor = r.b.creditor ∧
      (n = r.b.units → s.acquired.b = replace r.b .creditor m.next) := by
  obtain rfl := (split_iff ..).mpr w
  simp [splitAt,replace];omega

end Dogma.Cession
