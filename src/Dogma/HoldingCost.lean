import Dogma.DebtorCredit



set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline.Comparison.Holding
open Interest (Schedule accrue dayCharge)

def outstanding (c : Case) (d : Nat) : Nat :=
  if d=c.start.day then Overlap.atStart c.book c.start else openAmount c.book d
def base (c : Case) : Schedule := fun d => some (outstanding c d)
def Sum (c : Case) (r : Schedule) (y w n) :=
  ∃ k, Interest.InterestDue (base c) (scale y w r) c.start.day (count c) k ∧
    0<10000*y ∧ n*(10000*y)≤k+10000*y/2 ∧ k+10000*y/2<(n+1)*(10000*y)

def credit (c : Case) (i : Inquiry) (y w) (o : Opportunity) :=
  if plain c i && (concerns c o && o.feasible == .yes && o.comparable == .yes) then
    price (base c) (fun _ => some o.rate) c.start.day (count c) y w
  else none
theorem credit_iff (c i y w o n) : credit c i y w o=some n ↔
    Normal c i ∧ Open c o ∧ Sum c (fun _ => some o.rate) y w n := by
  unfold credit
  rw [Defects.if_result,Bool.and_eq_true,plain_iff,relevant,computed]
  exact and_assoc

def deemed (c : Case) (i : Inquiry) (m : Market) (y w) :=
  if plain c i then price (base c) (hypothetical c m) c.start.day (count c) y w else none
theorem deemed_iff (c i m y w n) : deemed c i m y w=some n ↔
    Normal c i ∧ Sum c (hypothetical c m) y w n := by
  simp only [deemed,Defects.if_result,plain_iff,computed,Sum]

theorem sameStream (p q r : Schedule) d n
    (h : ∀ i, d≤i → i<d+n → p i=q i) : accrue p r d n=accrue q r d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have a : dayCharge p r d=dayCharge q r d := by
      unfold dayCharge
      rw [h d (by omega) (by omega)]
    rw [accrue,accrue,a,ih (d+1) (fun i lo hi => h i (by omega) (by omega))]

theorem sameWindow (v) (c : Case) (u i y w o m)
    (h : ∀ d, c.start.day≤d → d<c.start.day+count c → principal v c u d=base c d) :
    credit c i y w o=cost v c u i y w o ∧ deemed c i m y w=deposit v c u i m y w := by
  have p (r : Schedule) : price (principal v c u) r c.start.day (count c) y w =
      price (base c) r c.start.day (count c) y w := by
    unfold price
    rw [sameStream _ _ _ _ _ h]
  simp [credit,cost,deemed,deposit,p]

def signal (v) (c : Case) (u) (i : Inquiry) (y w o) :=
  difference (bill v c u i.papers y w) (credit c i y w o)
theorem signal_iff (v c u i y w o saved more) :
    signal v c u i y w o=some (saved,more) ↔
    ∃ a b, bill v c u i.papers y w=some a ∧
      (Normal c i ∧ Open c o ∧ Sum c (fun _ => some o.rate) y w b) ∧
      saved=b-a ∧ more=a-b := by
  simp only [signal,cheaper,credit_iff]

def hypotheticalSignal (v) (c : Case) (u) (i : Inquiry) (y w o k) :=
  difference (lending v c u i y w k) (credit c i y w o)

theorem cheaperDelay (v c u i y w o) :
    (∃ a b, bill v c u i.papers y w=some a ∧ credit c i y w o=some b ∧ a<b) ↔
    ∃ s, 0<s ∧ signal v c u i y w o=some (s,0) := by
  simp only [signal,cheaper]
  constructor
  · rintro ⟨a,b,p,q,h⟩
    exact ⟨b-a,by omega,a,b,p,q,rfl,by omega⟩
  · rintro ⟨s,h,a,b,p,q,rfl,_⟩
    exact ⟨a,b,p,q,by omega⟩

theorem unknownOffer {v c u i y w o} (h : o.feasible ≠ .yes ∨ o.comparable ≠ .yes) :
    signal v c u i y w o=none := by
  rcases h with h|h <;> simp [signal,credit,h,difference]
end Dogma.Overdue.Period.Discipline.Comparison.Holding
