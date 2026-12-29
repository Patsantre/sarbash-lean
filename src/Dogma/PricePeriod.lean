import Dogma.InterestLedger



set_option autoImplicit false
namespace Dogma.Interest.PricePeriod


def scan (p : Nat → Bool) : Nat → Nat → Option Nat
  | d,0 => if p d then some d else none
  | d,n+1 => if p d then some d else scan p (d+1) n

theorem first_iff (p : Nat → Bool) (d n k : Nat) :
    scan p d n = some k ↔ d ≤ k ∧ k ≤ d+n ∧ p k=true ∧
      ∀ i, d≤i → i<k → p i=false := by
  induction n generalizing d with
  | zero =>
    rw [scan]
    constructor
    · split
      · next yes => intro h;cases h; exact ⟨by omega,by omega,yes,by intros;omega⟩
      simp
    rintro ⟨a,b,c,_⟩
    obtain rfl : k=d := by omega
    simp [c]
  | succ n ih =>
    rw [scan]
    cases h : p d with
    | true =>
      simp only [if_true,Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega,by omega,h,by intros;omega⟩
      rintro ⟨a,_,_,z⟩
      by_cases e : d=k
      · exact e
      have no := z d (by omega) (by omega)
      simp [h] at no
    | false =>
      rw [if_neg (by decide), ih]
      constructor
      · rintro ⟨a,b,c,z⟩
        refine ⟨by omega,by omega,c,?_⟩
        intro i l m
        by_cases e : i=d
        · exact e.symm ▸ h
        exact z i (by omega) m
      rintro ⟨a,b,c,z⟩
      have e : d≠k := by rintro rfl; simp [h] at c
      exact ⟨by omega,by omega,c,fun i l => z i (by omega)⟩

def complete (f : File) (d : Nat) :=
  decide (f.c.bond.units ≤ volume f.c.bond ⟨d,position f.events⟩ f.events)

def finish (f : File) (x : Item Delivery) (cut : Nat) :=
  if x.time.day≤cut then scan (complete f) x.time.day (cut-x.time.day) else none

theorem finished (f x cut k) :
    finish f x cut = some k ↔ x.time.day≤k ∧ k≤cut ∧
      (∃ paid, Received f.c.bond ⟨k,position f.events⟩ f.events paid ∧ f.c.bond.units≤paid) ∧
      ∀ i, x.time.day≤i → i<k → volume f.c.bond ⟨i,position f.events⟩ f.events < f.c.bond.units := by
  simp only [finish,← received_iff]
  split
  · next h => rw [first_iff]; simp [complete,Nat.add_sub_of_le h]
  · simp
    omega

def ready (f : File) (b : Bond) (x : Item Delivery) :=
  let price := f.c.bond
  f.split == Amount.Debt.mk 0 0 price.units 0 0 0 &&
    f.c.purpose==Setting.price && monetary f.c && price.debtor != price.creditor &&
    decide (0<price.units) && price.deal==b.deal && price.key != b.key &&
    price.debtor==b.creditor && price.creditor==b.debtor && b.direct x &&
    x.what.units==b.units && Trace.ordered f.events &&
    f.events.all (fun e => e.uid != x.uid && (!price.direct e || x.time.earlier e.time))

def Exchange (f : File) (b : Bond) (x : Item Delivery) :=
  let price := f.c.bond
  f.split = Amount.Debt.mk 0 0 price.units 0 0 0 ∧
    f.c.purpose=.price ∧ monetary f.c=true ∧ price.debtor≠price.creditor ∧
    0<price.units ∧ price.deal=b.deal ∧ price.key≠b.key ∧
    price.debtor=b.creditor ∧ price.creditor=b.debtor ∧ Qualifies b x ∧
    x.what.units=b.units ∧ Trace.Admissible f.events ∧
    ∀ e ∈ f.events, e.uid≠x.uid ∧ (Qualifies price e → x.time.earlier e.time=true)

theorem connection (f b x) : ready f b x=true ↔ Exchange f b x := by
  have cond (p q : Bool) : (!p || q)=true ↔ (p=true → q=true) := by
    cases p <;> cases q <;> decide
  simp only [ready,Exchange,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc,
    cond,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq]

def principal (f : File) : Schedule :=
  outstanding .fixedLast f

def finalFee (f : File) (b : Bond) (x : Item Delivery) (cut : Nat) (prices : Schedule) :=
  if ready f b x then
    (finish f x cut).bind fun k =>
      (accrue (principal f) prices x.time.day (k-x.time.day)).map (fun z => (k,z))
  else none

theorem interval (f b x cut prices k z) :
    finalFee f b x cut prices = some (k,z) ↔ Exchange f b x ∧ finish f x cut = some k ∧
      InterestDue (principal f) prices x.time.day (k-x.time.day) z := by
  rw [← connection,← accrue_iff]
  unfold finalFee
  cases ready f b x <;> cases finish f x cut <;> simp
  next i =>
    cases a : accrue (principal f) prices x.time.day (i-x.time.day) <;> simp <;>
      by_cases h : i=k <;> simp_all

inductive Status where
  | incomplete | notYet | openBalance | missingRate (toDay : Nat) | final (toDay numerator : Nat)
  deriving Repr, DecidableEq

def report (f : File) (b : Bond) (x : Item Delivery) (cut : Nat) (prices : Schedule) :=
  if cut < x.time.day then Status.notYet else if !ready f b x then .incomplete else
    match finish f x cut with
    | none => .openBalance
    | some k => match finalFee f b x cut prices with
      | none => .missingRate k
      | some (q,z) => .final q z

theorem public_iff (f b x cut prices k z) :
    report f b x cut prices = .final k z ↔
      Exchange f b x ∧ finish f x cut=some k ∧
      InterestDue (principal f) prices x.time.day (k-x.time.day) z := by
  rw [← interval]
  unfold report
  by_cases h : cut < x.time.day
  · have no : finish f x cut=none := by simp [finish, Nat.not_le.mpr h]
    simp [h,finalFee,no]
  cases ok : ready f b x with
  | false => simp [h,finalFee,ok]
  | true =>
    cases a : finish f x cut with
    | none => simp [h,finalFee,ok,a]
    | some u =>
      cases finalFee f b x cut prices with
      | none => simp [h]
      | some p => cases p; simp [h]

theorem unpaid (p : Nat → Bool) (d n : Nat) :
    scan p d n=none ↔ ∀ k, d≤k → k≤d+n → p k=false := by
  induction n generalizing d with
  | zero =>
    rw [scan]
    cases h : p d
    · simp
      intro k l u
      obtain rfl : k=d := by omega
      exact h
    simp
    exact ⟨d,by omega,by omega,h⟩
  | succ n ih =>
    rw [scan]
    cases h : p d
    · rw [if_neg (by decide),ih]
      constructor
      · intro all k l u
        by_cases a : k=d
        · exact a.symm ▸ h
        exact all k (by omega) (by omega)
      exact fun all k l u => all k (by omega) (by omega)
    simp
    exact ⟨d,by omega,by omega,h⟩

theorem stillOpen (f b x cut prices) :
    report f b x cut prices=.openBalance ↔
    x.time.day≤cut ∧ Exchange f b x ∧
      ∀ k, x.time.day≤k → k≤cut →
        volume f.c.bond ⟨k,position f.events⟩ f.events < f.c.bond.units := by
  have gate : report f b x cut prices=.openBalance ↔
      x.time.day≤cut ∧ Exchange f b x ∧ finish f x cut=none := by
    rw [← connection]
    cases readyProof : ready f b x <;> cases h : finish f x cut <;>
      cases finalFee f b x cut prices <;> simp [report,readyProof,h] <;>
      repeat' first | split | simp_all | omega
  rw [gate]
  apply and_congr_right
  intro h
  simp [finish,h,unpaid,complete,Nat.add_sub_of_le h]
namespace Trial
def counter : Bond := ⟨19,17,1,.agreement,1,2,.doAct,.thing 10,1⟩
def goods : Item Delivery := ⟨1,17,⟨1,0⟩,⟨19,1,2,.thing 10,1⟩⟩
def full := story deal 100
def trial (f : File) (n := 8) :=
  report f counter goods n line
def cash (k : Key) := {full with events:=[⟨4,17,⟨8,1⟩,⟨k,2,1,.money 1,100⟩⟩]}
set_option maxHeartbeats 2400000

theorem days :
    trial full 0=.notYet ∧ trial full 4=.openBalance ∧ trial full 7=.openBalance ∧
    trial full 8=.final 8 1000 ∧ trial full 11=.final 8 1000 ∧
    trial {full with events:=[]}=.openBalance ∧ trial (cash 18)=.openBalance ∧
    trial paidPart 6=.openBalance ∧ trial paidPart=.final 8 760 ∧
    report full counter goods 8 (fun _ => none)=.missingRate 8 ∧
    report full {counter with creditor:=4} goods 8 line=.incomplete ∧
    report full counter {goods with time:=⟨8,2⟩} 8 line=.incomplete ∧
    trial {full with split:=Amount.Debt.mk 0 10 90 0 0 0}=.incomplete := by
  repeat' first | apply And.intro | rfl
end Trial

end Dogma.Interest.PricePeriod
