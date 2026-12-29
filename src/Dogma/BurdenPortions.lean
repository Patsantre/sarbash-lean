import Dogma.BurdenSeveralShares





set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.BurdenSeveral.Portions
open External External.Schedule

def holders (r : Expense.Request) := (Expense.duty r).group.holders.ids
def due (r : Expense.Request) (k : Person) :=
  (ticks r.x.c r.payer k).getD 0
def sumOf (v : Person → Nat) : List Person → Nat
  | [] => 0
  | p::ps => v p + sumOf v ps

def covered (r : Expense.Request) (k : Person) :=
  ticks r.x.c r.payer k == some (due r k) &&
  watch r.x r.payer k (Portion.payer r.payer) == some (due r k)

def Paid (r : Expense.Request) (k : Person) :=
  ∃ n, ticks r.x.c r.payer k = some n ∧ Valid r.x ∧
    ∀ z, World r.x z → credited r.x r.payer k (Portion.payer r.payer) n z=n

theorem covered_iff (r k) : covered r k=true ↔ Paid r k := by
  simp only [covered,Bool.and_eq_true,beq_iff_eq,contribution]
  constructor
  · rintro ⟨t,n,w,v,u⟩
    rw [←Option.some.inj (w.symm.trans t)] at u
    exact ⟨n,w,v,u⟩
  rintro ⟨n,t,v,u⟩
  rw [show due r k=n by simp [due,t]]
  exact ⟨t,n,t,v,u⟩

def fully (r : Expense.Request) :=
  fromAll r.x.c && !toAll r.x.c && about r.x.c r.payer r.holder &&
    (holders r).all (covered r) && sumOf (due r) (holders r) == Expense.size r

structure AllPaid (r : Expense.Request) : Prop where
  solidarity : fromAll r.x.c=true
  distinctRights : toAll r.x.c=false
  payer : r.payer∈Expense.names r
  holder : r.holder∈holders r
  every : ∀ k∈holders r, Paid r k
  amount : sumOf (due r) (holders r)=Expense.size r

theorem fully_iff (r) : fully r=true ↔ AllPaid r := by
  have e : about r.x.c r.payer r.holder=true ↔
      r.payer∈Expense.names r ∧ r.holder∈holders r := endpoints ..
  simp only [fully,Bool.and_eq_true,Bool.not_eq_true',e,List.all_eq_true,
    covered_iff,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,i,j⟩ => ⟨a,b,c,d,i,j⟩,
    fun h => ⟨h.solidarity,h.distinctRights,h.payer,h.holder,h.every,h.amount⟩⟩

theorem participants {r : Expense.Request} (h : AllPaid r) :
    Many.Distinct (holders r) ∧ Valid r.x ∧ ∃ z, World r.x z := by
  have ok : Frame (Expense.duty r) := ((JointDuty.determined_iff ..).mp h.solidarity).1
  obtain ⟨_,_,v,_⟩ := h.every _ h.holder
  exact ⟨ok.2.1,v,present _ v⟩

theorem everyPair {r : Expense.Request} (h : AllPaid r) (d k)
    (e : about r.x.c d k=true) :
    ticks r.x.c d k=some (due r k) ∧ External.Schedule.balance r.x d k=some 0 ∧
    watch r.x d k (Portion.payer r.payer)=some (due r k) ∧
    ∀ z, World r.x z →
      credited r.x d k (Portion.payer r.payer) (due r k) z=due r k ∧
      credited r.x d k (fun w => !(Portion.payer r.payer w)) (due r k) z=0 ∧
      left r.x d k (due r k) z=0 := by
  have i := ((endpoints ..).mp e).2
  have atP : about r.x.c r.payer k=true := (endpoints ..).mpr ⟨h.payer,i⟩
  have a := (covered_iff _ _).mpr (h.every k i)
  simp only [covered,Bool.and_eq_true,beq_iff_eq] at a
  have t := (samePayers _ _ _ _ h.solidarity e atP).2.trans a.1
  have u := (sameDebtors r.x d r.payer k _ h.solidarity e atP).2.trans a.2
  obtain ⟨n,b,v,q⟩ := (contribution ..).mp u
  rw [Option.some.inj (b.symm.trans t)] at q
  have c := (within _ _ _ _ _ _ u t).2
  have zero (z) (w : World r.x z) :
      credited r.x d k (fun x => !(Portion.payer r.payer x)) (due r k) z=0 ∧
      left r.x d k (due r k) z=0 := by
    have := c z w
    omega
  exact ⟨t,(Schedule.remaining ..).mpr ⟨_,t,v,fun z w => (zero z w).2⟩,u,
    fun z w => ⟨q z w,zero z w⟩⟩

theorem equalSum (f g : Person → Nat) (xs : List Person)
    (e : ∀ k∈xs, f k=g k) : sumOf f xs=sumOf g xs := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [sumOf,sumOf,e k (.head _),ih (fun i m => e i (.tail _ m))]



theorem actual {r : Expense.Request} (h : AllPaid r)
    (d) (m : d∈Expense.names r) (z) (w : World r.x z) :
    sumOf (fun k => credited r.x d k (Portion.payer r.payer) (due r k) z) (holders r)
      = (Expense.duty r).face * r.x.c.scale := by
  refine Eq.trans (equalSum _ (due r) _ ?_) h.amount
  exact fun k i => ((everyPair h d k ((endpoints ..).mpr ⟨m,i⟩)).2.2.2 z w).1

end Dogma.Plural.BurdenSeveral.Portions
