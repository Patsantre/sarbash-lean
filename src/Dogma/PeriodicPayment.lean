import Dogma.Maintenance
import Dogma.BankVenue
import Dogma.Carry




set_option autoImplicit false
namespace Dogma.Maintenance.Periods
open Components Venue Venue.Bank

inductive Point where | bankEntry | clientEntry
  deriving Repr, DecidableEq

structure Wire where
  book : Posting
  bankTime : Moment
  clientTime : Moment
  clientAccount : Key
  deriving Repr, DecidableEq

def chosenTime (v : Point) (w : Wire) :=
  match v with | .bankEntry => w.bankTime | .clientEntry => w.clientTime

def visible (v : Point) (c : Venue.Case) (b : Service) (w : Wire) (cut : Moment) :=
  if byChoice c b w.book == some c.claim.creditor && c.born.through w.bankTime &&
    w.bankTime.through w.clientTime && w.clientAccount==b.clientAccount then
    some (if (chosenTime v w).through cut then w.book.amount else 0)
  else none

theorem visible_iff (v : Point) (c : Venue.Case) (b : Service) (w : Wire) (cut : Moment)
    (q : Nat) :
    visible v c b w cut = some q ↔ Match c b ∧ InBook c b w.book ∧
      b.chosenBy = c.claim.creditor ∧ b.chosenBy ≠ c.claim.debtor ∧
      w.clientAccount=b.clientAccount ∧ c.born.through w.bankTime = true ∧ w.bankTime.through w.clientTime = true ∧
      ((chosenTime v w).through cut = true ∧ q = w.book.amount ∨
        (chosenTime v w).through cut = false ∧ q = 0) := by
  have u : byChoice c b w.book = some c.claim.creditor ↔ Match c b ∧ InBook c b w.book ∧
      b.chosenBy = c.claim.creditor ∧ b.chosenBy ≠ c.claim.debtor := by
    simp [choice_iff]
  unfold visible
  by_cases g : byChoice c b w.book = some c.claim.creditor
  · obtain ⟨a,z,n,k⟩ := u.mp g
    rw [n] at k
    by_cases ac : w.clientAccount=b.clientAccount <;> cases c.born.through w.bankTime <;>
      cases w.bankTime.through w.clientTime <;> cases (chosenTime v w).through cut <;>
      simp [g,a,z,n,k,ac] <;> exact eq_comm
  · simp [g]
    exact fun a z b y => False.elim (g (u.mpr ⟨a,z,b,y⟩))

structure Periods where
  first : Parts
  second : Parts
  deriving Repr, DecidableEq

def Periods.total (s : Periods) := s.first.total+s.second.total

structure Change where
  next : Periods
  firstPaid : Nat
  secondPaid : Nat
  pending : Nat
  deriving Repr, DecidableEq

def change (s : Periods) (p : Nat) (secondOnly recycle : Bool) :=
  let a := if secondOnly then (if recycle then min (p-s.second.total) s.first.total else 0)
           else min p s.first.total
  let b := if secondOnly then min p s.second.total else min (p-a) s.second.total
  Change.mk ⟨Amount.remains {} s.first a,Amount.remains {} s.second b⟩ a b (p-a-b)

def Paid (s : Periods) (p : Nat) (d r : Bool) (z : Change) :=
  z.firstPaid ≤ s.first.total ∧ z.secondPaid ≤ s.second.total ∧
  z.firstPaid+z.secondPaid+z.pending = p ∧
  (d = false → (0 < z.secondPaid → z.firstPaid = s.first.total)) ∧
  (d = true → (0 < z.firstPaid → r = true ∧ z.secondPaid = s.second.total)) ∧
  (0 < z.pending → z.secondPaid = s.second.total ∧
     (d = false ∨ r = true → z.firstPaid = s.first.total)) ∧
  z.next.first = Amount.remains {} s.first z.firstPaid ∧
  z.next.second = Amount.remains {} s.second z.secondPaid

theorem change_iff (s : Periods) (p : Nat) (d r : Bool) (z : Change) :
    change s p d r = z ↔ Paid s p d r z := by
  have a : let y := change s p d r
           y.firstPaid ≤ s.first.total ∧ y.secondPaid ≤ s.second.total ∧
           y.firstPaid+y.secondPaid+y.pending = p ∧
           (d = false → (0 < y.secondPaid → y.firstPaid = s.first.total)) ∧
           (d = true → (0 < y.firstPaid → r = true ∧ y.secondPaid = s.second.total)) ∧
           (0 < y.pending → y.secondPaid = s.second.total ∧
             (d = false ∨ r = true → y.firstPaid = s.first.total)) := by
    cases d <;> cases r <;> simp [change] <;> omega
  constructor
  · rintro rfl
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2,rfl,rfl⟩
  · rcases z with ⟨⟨one,two⟩,x,y,w⟩
    simp only [Paid]
    rintro ⟨i,j,k,l,m,n,rfl,rfl⟩
    have num : x = (change s p d r).firstPaid ∧ y = (change s p d r).secondPaid ∧
        w = (change s p d r).pending := by
      cases d <;> cases r <;> simp [change] at * <;> omega
    rw [num.1,num.2.1,num.2.2]
    rfl

theorem balance (s : Periods) (p : Nat) (d r : Bool) :
    let z := change s p d r
    z.next.total + z.firstPaid + z.secondPaid = s.total ∧
      z.firstPaid + z.secondPaid + z.pending = p ∧
      (d = false ∨ r = true → z.pending = p-s.total) := by
  dsimp only
  have g := (change_iff s p d r _).mp rfl
  obtain ⟨a,b,c,_,_,j,h,k⟩ := g
  unfold Periods.total
  rw [h,k,Amount.balance,Amount.balance]
  refine ⟨by omega,c,fun t => ?_⟩
  by_cases u : 0 < (change s p d r).pending
  · have p1 := (j u).1
    have p2 := (j u).2 t
    omega
  · omega

def service := bank 100 33
def bankCase := {via [service] with creditorHomeAtBirth:=Link.individual 21, claim:={(support 100 100).bond with key:=7}}
def sent (n : Nat) : Wire := ⟨⟨7,10,20,100,110,n⟩,⟨12,0⟩,⟨13,0⟩,120⟩

def accounts (base cost : Nat) : Periods := ⟨⟨0,0,100,0⟩,⟨cost,0,base,0⟩⟩


def mapped (z : Facts) (c : Venue.Case) :=
  z.bond.key==8 && c.claim.key==7 && z.bond.units==100 &&
    c.claim=={z.bond with key:=7}
theorem mapped_iff (z c) : mapped z c=true ↔ z.bond.key=8 ∧ c.claim.key=7 ∧
    z.bond.units=100 ∧ c.claim.deal=z.bond.deal ∧ c.claim.source=z.bond.source ∧
    c.claim.basis=z.bond.basis ∧ c.claim.debtor=z.bond.debtor ∧
    c.claim.creditor=z.bond.creditor ∧ c.claim.object=z.bond.object ∧
    c.claim.conduct=z.bond.conduct ∧ c.claim.units=z.bond.units := by
  cases c with | mk b t d a p k =>
    cases b
    simp [mapped,and_assoc,and_left_comm,and_comm]

def projected (z : Facts) (c : Venue.Case) (cost : Nat) : Option Periods :=
  if mapped z c then match calculate {} z with
    | .increased n => some (accounts n cost)
    | .noIncrease => some (accounts 100 cost)
    | _ => none
  else none

theorem projected_iff (z c cost s) : projected z c cost=some s ↔
    mapped z c=true ∧ ((∃ n, Enhanced {} z n ∧ accounts n cost=s) ∨
        calculate {} z=.noIncrease ∧ accounts 100 cost=s) := by
  rw [show (∃ n, Enhanced {} z n ∧ accounts n cost=s) ↔
        (∃ n, calculate {} z=.increased n ∧ accounts n cost=s) by simp only [increased_iff]]
  cases h : mapped z c <;> cases b : calculate {} z <;> simp [projected,h,b]

def income (growth : Nat) := support 100 (if growth == 1 then 110 else 100)
def initial (growth cost : Nat) : Option Periods := projected (income growth) bankCase cost

def cut (v : Point) (day growth directed n cost : Nat) (recycle := false) :=
  do
    let p ← visible v bankCase service (sent n) ⟨day,0⟩
    let s ← initial growth cost
    some (change s p (directed == 1) recycle)

theorem cut_iff (v : Point) (d g i n k : Nat) (r : Bool) (z : Change) :
    cut v d g i n k r = some z ↔
      ∃ p s, visible v bankCase service (sent n) ⟨d,0⟩ = some p ∧ initial g k = some s ∧
        Paid s p (i == 1) r z := by
  simp only [cut,bind,Option.bind_eq_some,Option.some.injEq,← change_iff]
  exact ⟨fun ⟨p,a,s,b,c⟩ => ⟨p,s,a,b,c⟩,fun ⟨p,s,a,b,c⟩ => ⟨p,a,s,b,c⟩⟩

def retained (day growth direction n cost : Nat) :=
  (cut .bankEntry day growth direction n cost).map Change.pending

end Dogma.Maintenance.Periods
