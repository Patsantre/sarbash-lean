import Dogma.RankDirectProofs





set_option autoImplicit false
namespace Dogma.Rank.Tranche
open Direct (Row sumBy sum_append)

inductive Side where
  | high | low
  deriving DecidableEq, Repr

def other : Side → Side
  | .high => .low
  | .low => .high

@[simp] theorem twice (s) : other (other s) = s := by cases s <;> rfl

def loan (c : Pact) : Side → Bond
  | .high => c.senior
  | .low => c.junior


def bank (c : Pact) (s : Side) :=
  Series.bank {c with junior := loan c (other s), senior := loan c s} c.serial

theorem debtor {c} (h : Local.BankPair c) (s) : (loan c s).debtor = c.junior.debtor := by
  cases s
  · exact h.2.1.symm
  · rfl

theorem different {c} (h : Local.BankPair c) (s) :
    (loan c (other s)).creditor ≠ (loan c s).creditor ∧
    ((loan c (other s)).deal,(loan c (other s)).key) ≠ ((loan c s).deal,(loan c s).key) := by
  cases s
  · exact ⟨h.2.2.1,h.1⟩
  · exact ⟨Ne.symm h.2.2.1,Ne.symm h.1⟩



abbrev Marks := List (Nat × Person × Order.Text)

def signatures (k : Nat) (ms : Marks) : Order.Acts :=
  (ms.filter fun a => a.1 == k).map Prod.snd

def consent (c : Pact) (k : Nat) (ms : Marks) := Local.approve c (signatures k ms)

def Signed (c : Pact) (k : Nat) (ms : Marks) :=
  Local.BankPair c ∧ (k,c.senior.creditor,Order.version c) ∈ ms ∧
    (k,c.junior.creditor,Order.version c) ∈ ms

theorem signature_iff (k ms p d) : (p,d) ∈ signatures k ms ↔ (k,p,d) ∈ ms := by
  simp only [signatures,List.mem_map,List.mem_filter,beq_iff_eq]
  exact ⟨fun ⟨⟨i,u⟩,⟨m,e⟩,g⟩ => by dsimp at e g; subst i u; exact m,
    fun m => ⟨(k,p,d),⟨m,rfl⟩,rfl⟩⟩

theorem consent_iff (c k ms) : consent c k ms = true ↔ Signed c k ms := by
  simp only [consent,Local.approve_iff,Local.Signed,signature_iff,Signed]

def marks (c : Pact) (k : Nat) : Marks :=
  (Order.marks c (Order.version c)).map (fun a => (k,a))

theorem fixedVersion {c d k l} (h : consent c k (marks d l) = true) :
    k = l ∧ c.serial = d.serial ∧ c.senior = d.senior ∧ c.junior = d.junior ∧ c.terms = d.terms := by
  have u := ((consent_iff ..).mp h).2.1
  simp [marks,Order.marks,Order.version] at u
  rcases u with ⟨e,_,v⟩|⟨e,_,v⟩ <;> exact ⟨e,v⟩

def firstPart (r : Split) (k t : Nat) := min k t + r.owed (t-k)

def target (r : Split) (k t : Nat) : Side → Nat
  | .high => firstPart r k t
  | .low => t - firstPart r k t


def Rest (r : Split) (p x : Nat) : Prop :=
  match r with
  | .fraction a b => x*b ≤ p*a ∧ p*a < (x+1)*b
  | .priority n => x ≤ n ∧ x ≤ p ∧ (x=p ∨ x=n)

theorem rest_iff {r} (law : Split.legal r = true) (p x) : r.owed p = x ↔ Rest r p x := by
  cases r with
  | priority n => exact Rank.priority_iff n p x
  | fraction a b => exact Rank.fraction_iff a b p x (of_decide_eq_true law).1

def Division (r : Split) (k t hi lo : Nat) :=
  hi + lo = t ∧ ∃ u v, u ≤ k ∧ u ≤ t ∧ (u=t ∨ u=k) ∧
    Rest r (t-u) v ∧ hi = u + v

theorem bound {r} (law : Split.legal r = true) (k t) : firstPart r k t ≤ t := by
  have := Series.bound r law (t-k)
  unfold firstPart
  omega

theorem division_iff {r} (law : Split.legal r = true) (k t hi lo) :
    (target r k t .high = hi ∧ target r k t .low = lo) ↔ Division r k t hi lo := by
  have b := bound law k t
  have diff : t - min k t = t-k := by omega
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨by simp only [target]; omega,min k t,r.owed (t-k),
      by omega,by omega,by omega,?_,rfl⟩
    rw [← rest_iff law,diff]
  · rintro ⟨sum,u,v,a,d,e,f,g⟩
    have h : u = min k t := by omega
    subst u
    rw [← rest_iff law,diff] at f
    subst v
    change hi = firstPart r k t at g
    simp only [target]
    omega

theorem conserved {r} (law : Split.legal r = true) (k t s) :
    target r k t s + target r k t (other s) = t := by
  have h := bound law k t
  cases s <;> simp only [target,other] <;> omega

theorem growth {r} (law : Split.legal r = true) (k t n s) :
    target r k t s ≤ target r k (t+n) s ∧ target r k (t+n) s ≤ target r k t s + n := by
  have b := Series.rises r law (t-k) (t+n-k) (by omega)
  have u := Direct.addDue_le .account r law (t-k) (t+n-k-(t-k))
  rw [Series.addDue,show t-k+(t+n-k-(t-k)) = t+n-k by omega] at u
  change r.owed (t+n-k) - r.owed (t-k) ≤ _ at u
  have a := bound law k t
  have d := bound law k (t+n)
  unfold firstPart at a d
  cases s <;> simp only [target,firstPart] <;> omega



def credit (b : Bond) (x : Row) := if b.direct x.cash then x.cash.what.units else 0
def amount (b : Bond) (ys : List Row) := sumBy (credit b) ys

theorem physical {ys t} (cut : ∀ x ∈ ys, x.cash.time.through t = true) (b n) :
    amount b ys = n ↔ Received b t (ys.map Row.cash) n := by
  rw [← received_iff]
  have eq : volume b t (ys.map Row.cash) = amount b ys := by
    unfold amount
    induction ys with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,volume,cut x (List.mem_cons_self ..),true_and,sumBy,credit,
        ih (fun y m => cut y (List.mem_cons_of_mem _ m))]
  rw [eq]

def paid (c : Pact) (ys : List Row) (s : Side) := amount (loan c s) ys
def moved (c : Pact) (ys : List Row) (s : Side) := amount (bank c s) ys
def total (c : Pact) (ys : List Row) := paid c ys .high + paid c ys .low
def held (c : Pact) (ys : List Row) (s : Side) :=
  paid c ys s + moved c ys s - moved c ys (other s)
def left (c : Pact) (ys : List Row) (s : Side) :=
  (loan c s).units - paid c ys s - moved c ys s
def gap (c : Pact) (k : Nat) (ys : List Row) (s : Side) :=
  target c.terms k (total c ys) s - held c ys s
def supply (c : Pact) (ys : List Row) (s : Side) :=
  paid c ys (other s) - moved c ys s
def limit (c : Pact) (k : Nat) (ys : List Row) (s : Side) :=
  min (gap c k ys s) (min (left c ys s) (supply c ys s))

def Room (c : Pact) (ys : List Row) := ∀ s,
  paid c ys s + moved c ys s ≤ (loan c s).units ∧ moved c ys s ≤ paid c ys (other s)

theorem cash {c ys} (h : Room c ys) (s) :
    held c ys s + moved c ys (other s) = paid c ys s + moved c ys s ∧
    left c ys s + paid c ys s + moved c ys s = (loan c s).units ∧
    held c ys s + held c ys (other s) = total c ys := by
  obtain ⟨p,q⟩ := h s
  have u := (h (other s)).2
  have w : paid c ys s + paid c ys (other s) = total c ys := by
    cases s <;> simp [other,total,Nat.add_comm]
  simp only [held,left,twice] at u ⊢
  omega

theorem imbalance {c ys} (law : c.terms.legal = true) (h : Room c ys) (k s) :
    gap c k ys s = held c ys (other s) - target c.terms k (total c ys) (other s) ∧
    (gap c k ys s = 0 ∨ gap c k ys (other s) = 0) ∧
    (0 < gap c k ys s ↔ held c ys s < target c.terms k (total c ys) s) ∧
    (gap c k ys s = 0 ∧ gap c k ys (other s) = 0 ↔
      held c ys s = target c.terms k (total c ys) s) := by
  have a := (cash h s).2.2
  have b := conserved law k (total c ys) s
  unfold gap
  omega

theorem limit_iff {c ys} (h : Room c ys) (k s n) :
    n ≤ limit c k ys s ↔
    n = 0 ∨ (held c ys s + n ≤ target c.terms k (total c ys) s ∧
      paid c ys s + moved c ys s + n ≤ (loan c s).units ∧
      moved c ys s + n ≤ paid c ys (other s)) := by
  obtain ⟨a,b⟩ := h s
  simp only [limit,gap,left,supply,Nat.le_min]
  omega

end Dogma.Rank.Tranche
