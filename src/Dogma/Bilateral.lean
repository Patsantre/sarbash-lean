import Dogma.Sale
import Dogma.Parties



set_option autoImplicit false
namespace Dogma.Bilateral

inductive FunctionOfAct where | main | supporting
  deriving Repr, DecidableEq
inductive Reading where | performances | allDuties
  deriving Repr, DecidableEq

structure Link where
  duty : Bond
  role : FunctionOfAct
  deriving Repr, DecidableEq

def Direction (d : Deal) (fromPerson toPerson : Person) (r : Reading)
    (xs : List Link) : Prop :=
  ∃ x ∈ xs, x.duty.deal = d ∧ x.duty.debtor = fromPerson ∧ x.duty.creditor = toPerson ∧
    (x.role = .main ∨ r = .allDuties)

def existsLink (d : Deal) (p q : Person) (r : Reading) (xs : List Link) :=
  xs.any (fun x => x.duty.deal == d && x.duty.debtor == p && x.duty.creditor == q &&
    (x.role == .main || r == .allDuties))

def twoSided (d : Deal) (p q : Person) (r : Reading) (xs : List Link) :=
  p != q && existsLink d p q r xs && existsLink d q p r xs

theorem direction_iff (d : Deal) (p q : Person) (r : Reading) (xs : List Link) :
    existsLink d p q r xs = true ↔ Direction d p q r xs := by
  simp [existsLink,List.any_eq_true,Direction,and_assoc]

theorem both_iff (d : Deal) (p q : Person) (r : Reading) (xs : List Link) :
    twoSided d p q r xs = true ↔ p ≠ q ∧ Direction d p q r xs ∧ Direction d q p r xs := by
  simp [twoSided,direction_iff,and_assoc]

def exchange (d : Deal) (p q : Person) (xs : List Link) (givenForEachOther : Bool) :=
  twoSided d p q .performances xs && givenForEachOther

theorem exchange_iff (d : Deal) (p q : Person) (xs : List Link) (purpose : Bool) :
    exchange d p q xs purpose = true ↔
      p ≠ q ∧ Direction d p q .performances xs ∧ Direction d q p .performances xs ∧
      purpose = true := by
  simp [exchange,both_iff,and_assoc]

def sale (s : Sale.Terms) : List Link :=
  [⟨Sale.transfer s,.main⟩,⟨Sale.fee s,.main⟩]

theorem two_links (s : Sale.Terms) (distinct : s.seller ≠ s.buyer) :
    twoSided s.deal s.seller s.buyer .performances (sale s) = true ∧
    (sale s).length = 2 ∧ (sale s).map (fun x => x.duty.answer) =
    [⟨s.buyer,s.seller,.doAct,.thing s.thing,1⟩,⟨s.seller,s.buyer,.doAct,.money s.currency,s.price⟩] := by
  simp [sale,twoSided,existsLink,Sale.transfer,Sale.fee,distinct,Ne.symm distinct,Bond.answer]



def useOf (s : Sale.Terms) : List Link :=
  [⟨Sale.transfer s,.main⟩,
   ⟨{Sale.fee s with object := .thing s.thing,units := 1},.main⟩]
def gifts (s : Sale.Terms) : List Link :=
  [⟨Sale.transfer s,.main⟩,⟨{Sale.fee s with deal := s.deal + 1},.main⟩]

def movements (xs : List Link) :=
  xs.map fun x => (x.duty.debtor,x.duty.creditor,x.duty.object,x.duty.units)

theorem only_movements (s : Sale.Terms) :
    movements (sale s) = movements (gifts s) := rfl

theorem same_thing (s : Sale.Terms) (h : s.seller ≠ s.buyer) :
    twoSided s.deal s.seller s.buyer .performances (useOf s) = true ∧
    exchange s.deal s.seller s.buyer (useOf s) false = false ∧
    (useOf s).map (fun x => x.duty.object) = [.thing s.thing,.thing s.thing] := by
  simp [useOf,twoSided,existsLink,Sale.transfer,Sale.fee,h,Ne.symm h,exchange]

theorem relationships :
    exchange 7 10 20 (sale Sale.terms) true = true ∧
    exchange 7 10 20 (sale Sale.terms) false = false ∧
    twoSided 7 10 20 .performances (gifts Sale.terms) = false ∧
    twoSided 8 10 20 .performances (gifts Sale.terms) = false ∧
    twoSided 7 10 20 .performances (useOf Sale.terms) = true ∧
    exchange 7 10 20 (useOf Sale.terms) false = false := by decide



def loan (e : Item Delivery) (currency : Nat) : Option Bond :=
  let d := e.what
  if d.object == Object.money currency && d.giver != d.recipient && decide (0 < d.units) then
    some ⟨d.forKey,e.deal,e.uid,.agreement,d.recipient,d.giver,.doAct,d.object,d.units⟩
  else none

theorem loan_iff (e : Item Delivery) (currency : Nat) (b : Bond) :
    loan e currency = some b ↔
      e.what.object = .money currency ∧ e.what.giver ≠ e.what.recipient ∧
      0 < e.what.units ∧ b = ⟨e.what.forKey,e.deal,e.uid,.agreement,e.what.recipient,
        e.what.giver,.doAct,e.what.object,e.what.units⟩ := by
  simp [loan,and_assoc,eq_comm (a:=b)]



def document (b : Bond) (x : Item Delivery) (asked : Bool) : Option Link :=
  if b.direct x && asked then
    some ⟨⟨b.key + x.uid + 1,b.deal,x.uid,.statute,b.creditor,b.debtor,.doAct,.information x.uid,1⟩,
       .supporting⟩
  else none

theorem receipt_iff (b : Bond) (x : Item Delivery) (asked : Bool) :
    (document b x asked).isSome = true ↔ Qualifies b x ∧ asked = true := by
  unfold document; split <;> simp_all [direct_iff]

theorem newKey (b x q z) (h : document b x q = some z) :
    z.duty.key = b.key + x.uid + 1 ∧ z.duty.key ≠ b.key := by
  unfold document at h
  split at h
  · cases h
    change _ = _ ∧ b.key + x.uid + 1 ≠ b.key
    exact ⟨rfl, Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩
  · contradiction

theorem separateKeys (b x q z y r w) (h : document b x q = some z)
    (g : document b y r = some w) :
    z.duty.key = w.duty.key ↔ x.uid = y.uid := by
  rw [(newKey b x q z h).1, (newKey b y r w g).1]
  exact ⟨fun hn => Nat.add_left_cancel (Nat.succ.inj hn), fun hn => by rw [hn]⟩

def recorded (receipt annotation returned : Bool) := receipt || (annotation && returned)

theorem proof_form (receipt annotation returned : Bool) :
    recorded receipt annotation returned = true ↔ receipt = true ∨
      (returned = true ∧ annotation = true) := by
  simp [recorded,and_comm]

def primary : Bond := ⟨8,7,1,.agreement,10,20,.doAct,.money 1,80⟩
def issued : Item Delivery := ⟨1,7,⟨1,1⟩,⟨8,20,10,.money 1,80⟩⟩
def repaid : Item Delivery := ⟨2,7,⟨2,1⟩,⟨8,10,20,.money 1,40⟩⟩
def roles (asked : Bool) : List Link :=
  ⟨primary,.main⟩ :: (document primary repaid asked).toList

theorem ancillary :
    loan issued 1 = some primary ∧
    loan {issued with what := {issued.what with units := 0}} 1 = none ∧
    twoSided 7 10 20 .performances (roles true) = false ∧
    twoSided 7 10 20 .allDuties (roles true) = true ∧
    twoSided 7 10 20 .allDuties (roles false) = false ∧
    recorded false true true = true ∧ recorded false true false = false ∧
    balance primary ⟨2,1⟩ [repaid] = ⟨40,40,0⟩ := by decide

structure LoanTerms where
  lender : Person
  borrower : Person
  currency : Nat
  authorized : Nat
  deriving Repr, DecidableEq



def realLoan (t : Option (Item LoanTerms)) (e : Item Delivery) : Option Bond := do
  let c ← t
  if c.deal == e.deal && c.what.lender == e.what.giver &&
    c.what.borrower == e.what.recipient && c.what.authorized == e.what.units &&
    c.time.through e.time && c.uid != e.uid then loan e c.what.currency else none

theorem real_iff (t : Option (Item LoanTerms)) (e : Item Delivery) (b : Bond) :
    realLoan t e = some b ↔ ∃ c, t = some c ∧ c.deal = e.deal ∧
      c.what.lender = e.what.giver ∧ c.what.borrower = e.what.recipient ∧
      c.what.authorized = e.what.units ∧ c.time.through e.time = true ∧ c.uid ≠ e.uid ∧
      loan e c.what.currency = some b := by
  cases t <;> simp [realLoan,and_assoc]
  split <;> simp_all [and_assoc]

def stated : Item LoanTerms := ⟨8,7,⟨1,0⟩,⟨20,10,1,80⟩⟩
theorem origin_required :
    realLoan none issued = none ∧ realLoan (some stated) issued = some primary ∧
    realLoan (some {stated with deal := 77}) issued = none ∧
    realLoan (some {stated with time := ⟨1,2⟩}) issued = none := by decide

end Dogma.Bilateral
