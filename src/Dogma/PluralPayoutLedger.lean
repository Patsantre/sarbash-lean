import Dogma.BurdenFull




set_option autoImplicit false
set_option maxHeartbeats 3600000

namespace Dogma.Plural.Payout
open Active External External.Schedule BurdenSeveral BurdenSeveral.Portions
open External.Schedule.Expense (Request duty size names)

def rights (r : Request) :=
  if toAll r.x.c then [r.holder] else holders r

def inScopeOf (r : Request) :=
  fromAll r.x.c && about r.x.c r.payer r.holder &&
  (rights r).all (fun k => ticks r.x.c r.payer k == some (Portions.due r k)) &&
  sumOf (Portions.due r) (rights r) == size r

structure Scope (r : Request) : Prop where
  solidary : fromAll r.x.c=true
  payer : r.payer ∈ names r
  holder : r.holder ∈ holders r
  amounts : ∀ k∈rights r, ticks r.x.c r.payer k=some (Portions.due r k)
  total : sumOf (Portions.due r) (rights r)=size r
  valid : Valid r.x

theorem scope_iff (r) : inScopeOf r=true ∧ Valid r.x ↔ Scope r := by
  have a : about r.x.c r.payer r.holder=true ↔ r.payer∈names r ∧ r.holder∈holders r :=
    endpoints ..
  simp only [inScopeOf,Bool.and_eq_true,a,List.all_eq_true,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨s,p,h,t,b,v⟩ => ⟨s,p,h,t,b,v⟩,
    fun g => ⟨g.solidary,g.payer,g.holder,g.amounts,g.total,g.valid⟩⟩

theorem independent {r} (s : Scope r) : Many.Distinct (rights r) := by
  have f : Frame (duty r) := ((JointDuty.determined_iff ..).mp s.solidary).1
  unfold rights
  split
  · exact .cons (by simp) .nil
  exact f.2.1



theorem oneRight {r} (s : Scope r) {j k w u}
    (a : j∈rights r) (b : k∈rights r)
    (m : w∈entries r.x r.payer j) (n : u∈entries r.x r.payer k)
    (e : w.uid=u.uid) : w=u ∧ j=k := by
  have t := Trace.unique_id s.valid.2.2.2.2.2.1
    (List.mem_filter.mp m).1 (List.mem_filter.mp n).1 e
  subst u
  by_cases h : toAll r.x.c=true
  · simp [rights,h] at a b
    exact ⟨rfl,a.trans b.symm⟩
  have y := ((inPool ..).mp m).2.2.2.2.2.resolve_left h
  have z := ((inPool ..).mp n).2.2.2.2.2.resolve_left h
  exact ⟨rfl,y.symm.trans z⟩



structure Ledger where
  sent : Nat
  used : Nat
  byOthers : Nat
  unpaid : Nat
  deriving Repr, DecidableEq

def sent (r : Request) := value (Portion.payer r.payer) (wires r.x)
def part (r : Request) (z : View) (f : Portion.Pick) (k : Person) :=
  credited r.x r.payer k f (Portions.due r k) z
def rest (r : Request) (z : View) (k : Person) :=
  left r.x r.payer k (Portions.due r k) z
def own (r : Request) := Portion.payer r.payer
def snapshot (r : Request) (z : View) : Ledger :=
  ⟨sent r, sumOf (part r z (own r)) (rights r),
    sumOf (part r z (fun w => !(own r w))) (rights r),
    sumOf (rest r z) (rights r)⟩

def ledger (r : Request) :=
  if inScopeOf r then Schedule.read r.x (fun z => some (snapshot r z)) else none

theorem ledger_iff (r l) : ledger r=some l ↔
    Scope r ∧ ∀ z,World r.x z → snapshot r z=l := by
  unfold ledger
  rw [←scope_iff]
  split <;> rename_i h <;> simp only [h,Schedule.exactly,Option.some.injEq] <;> simp_all

theorem splitAmount (r z k) :
    part r z (own r) k + part r z (fun w => !(own r w)) k + rest r z k=Portions.due r k :=
  conservation ..

theorem counted {r} (s : Scope r) (z) :
    (snapshot r z).used+(snapshot r z).byOthers+(snapshot r z).unpaid=size r := by
  rw [←s.total]
  simp only [snapshot]
  induction rights r with
  | nil => rfl
  | cons k ks ih =>
    simp only [sumOf]
    have := splitAmount r z k
    omega

theorem part_le (f v : Portion.Pick) (n) (ws) :
    Portion.amount f v n ws ≤ value f ws := by
  induction ws generalizing n with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have h := ih (n-Portion.units v w)
    simp only [Portion.amount,value,Portion.units] at h ⊢
    cases a : f w <;> cases b : v w <;> simp only [a,b,if_true,if_false,Bool.false_eq_true] at * <;> omega

theorem sum_le (f g : Person → Nat) (xs : List Person)
    (h : ∀ k∈xs, f k≤g k) : sumOf f xs ≤ sumOf g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons k ks ih => exact Nat.add_le_add (h k (.head _)) (ih fun i m => h i (.tail _ m))


theorem partition (f : Portion.Pick) (ks : List Person) (d : Many.Distinct ks)
    (ws : List Wire) :
    sumOf (fun k => value f (ws.filter (Portion.receiver k))) ks =
      value f (ws.filter fun w => decide (w.what.recipient∈ks)) := by
  induction d with
  | nil =>
    induction ws with
    | nil => rfl
    | cons w ws ih => simpa [List.filter] using ih
  | @cons k ks fresh _ ih =>
    rw [sumOf,ih]
    clear ih
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      by_cases h : w.what.recipient=k
      · have t : w.what.recipient ∉ ks := h.symm ▸ fresh
        simp only [List.filter_cons,Portion.receiver,beq_iff_eq,decide_eq_true_eq,
          List.mem_cons,h,fresh,true_or,if_true,if_false,value] at *
        omega
      · by_cases m : w.what.recipient∈ks <;>
          simp only [List.filter_cons,Portion.receiver,beq_iff_eq,decide_eq_true_eq,
            List.mem_cons,h,m,false_or,if_true,if_false,value] at * <;> omega

theorem transfers {r} (s : Scope r) (f : Portion.Pick) :
    sumOf (fun k => value f (entries r.x r.payer k)) (rights r)=value f (wires r.x) := by
  cases h : toAll r.x.c with
  | true =>
    unfold entries External.pool
    simp [rights,h,sumOf,s.solidary]
    generalize wires r.x=ws
    suffices (ws.filter fun _ => true)=ws by rw [this]
    induction ws <;> simp_all [List.filter]
  | false =>
    have d := independent s
    simp only [rights,h,Bool.false_eq_true,if_false] at d ⊢
    have e (k) : entries r.x r.payer k=(wires r.x).filter (Portion.receiver k) := by
      unfold entries External.pool Portion.receiver
      simp [s.solidary,h]
    simp only [e,partition f _ d]
    have m : ∀ w∈wires r.x,w.what.recipient∈holders r :=
      fun w a => (s.valid.2.2.2.2.2.2 w a).2.1
    have aux (ws : List Wire) (ok : ∀ w∈ws,w.what.recipient∈holders r) :
        (ws.filter fun w => decide (w.what.recipient∈holders r))=ws := by
      induction ws with
      | nil => rfl
      | cons w ws ih => simp [List.filter,ok w (.head _),ih (fun i b => ok i (.tail _ b))]
    rw [aux _ m]

theorem conservation_iff {r l} (a : ledger r=some l) :
    l.sent=sent r ∧ l.used≤l.sent ∧ l.used+l.byOthers+l.unpaid=size r ∧
    (l.used=size r ↔ l.byOthers=0 ∧ l.unpaid=0) := by
  obtain ⟨s,h⟩ := (ledger_iff ..).mp a
  obtain ⟨z,w⟩ := present _ s.valid
  rw [←h z w]
  have t := counted s z
  refine ⟨rfl,?_,t,by omega⟩
  have b := transfers s (own r)
  change sumOf _ _ ≤ value (own r) (wires r.x)
  rw [←b]
  exact sum_le _ _ _ fun k _ => part_le ..

theorem saturated (f g : Person → Nat) (xs : List Person) (le : ∀ k,f k≤g k) :
    sumOf f xs=sumOf g xs ↔ ∀ k∈xs,f k=g k := by
  refine ⟨?_,equalSum _ _ _⟩
  induction xs with
  | nil => simp
  | cons k ks ih =>
    have a := le k
    have b := sum_le f g ks (fun i _ => le i)
    rw [sumOf,sumOf,List.forall_mem_cons]
    intro e
    exact ⟨by omega,ih (by omega)⟩

def filled (r : Request) : Ledger := ⟨sent r,size r,0,0⟩

theorem filled_iff (r) : ledger r=some (filled r) ↔
    Scope r ∧ ∀ k∈rights r,Portions.Paid r k := by
  rw [ledger_iff]
  apply and_congr_right
  intro s
  have used (z) : (snapshot r z).used=size r ↔
      ∀ k∈rights r, part r z (own r) k=Portions.due r k := by
    rw [←s.total]
    exact saturated _ _ _ (fun k => (Portion.bound ..).1)
  constructor
  · intro h k m
    exact ⟨_,s.amounts k m,s.valid,fun z w => (used z).mp (congrArg Ledger.used (h z w)) k m⟩
  intro h z w
  have v : (snapshot r z).used=size r := by
    apply (used z).mpr
    intro k m
    obtain ⟨n,t,_,a⟩ := h k m
    obtain rfl := Option.some.inj (t.symm.trans (s.amounts k m))
    exact a _ w
  have b := counted s z
  have e : (snapshot r z).sent=sent r := rfl
  cases u : snapshot r z with
  | mk a i j n =>
    rw [u] at v b e
    simp only [filled,Ledger.mk.injEq] at *
    exact ⟨e,v,by omega,by omega⟩




theorem payment_iff (r) :
    ledger r=some (filled r) ↔ Expense.Paid r ∨ AllPaid r := by
  rw [filled_iff]
  constructor
  · rintro ⟨s,h⟩
    cases a : toAll r.x.c with
    | false =>
      have k : rights r=holders r := by simp [rights,a]
      rw [k] at h
      exact .inr ⟨s.solidary,a,s.payer,s.holder,h,k ▸ s.total⟩
    | true =>
      have e := (endpoints ..).mpr ⟨s.payer,s.holder⟩
      obtain ⟨n,t,v,u⟩ := h r.holder (by simp [rights,a])
      have b : n=size r := (allOrEach _ _ _ _ s.solidary a e).mp t
      subst n
      exact .inl ⟨s.solidary,a,s.payer,s.holder,v,u⟩
  rintro (h|h)
  · obtain ⟨p,a,i,j,v,u⟩ := h
    have e : about r.x.c r.payer r.holder=true := (endpoints ..).mpr ⟨i,j⟩
    have t : ticks r.x.c r.payer r.holder=some (size r) :=
      (allOrEach _ _ _ _ p a e).mpr rfl
    have b : Portions.due r r.holder=size r := by simp [Portions.due,t]
    have g : rights r=[r.holder] := by simp [rights,a]
    refine ⟨⟨p,i,j,?_,by simp [g,sumOf,b],v⟩,?_⟩
    · simp [g,b,t]
    · simp [g]
      exact ⟨_,t,v,u⟩
  · have g : rights r=holders r := by simp [rights,h.distinctRights]
    rw [g]
    refine ⟨⟨h.solidarity,h.payer,h.holder,?_,by rw [g,h.amount],(participants h).2.1⟩,h.every⟩
    rw [g]
    intro k m
    exact (everyPair h _ _ ((endpoints ..).mpr ⟨h.payer,m⟩)).1

theorem paid_iff {r l} (a : ledger r=some l) :
    l.used=size r ↔ Expense.Paid r ∨ AllPaid r := by
  rw [←payment_iff, a,Option.some.injEq]
  constructor
  · intro h
    obtain ⟨m,_,_,b⟩ := conservation_iff a
    cases l
    exact (Ledger.mk.injEq ..).mpr ⟨m,h,b.mp h⟩
  rintro rfl
  rfl

theorem noReplay {r l} (a : ledger r=some l) (xs : List Wire) (w : Wire) (ys : List Wire)
    (e : wires r.x=xs++w::ys) (u : Wire) (m : u∈ys) : w.uid≠u.uid := by
  have v := ((ledger_iff ..).mp a).1.valid.2.2.2.2.2.1
  rw [e] at v
  clear e
  induction xs with
  | nil =>
    cases v with
    | cons _ _ _ fresh => exact (fresh u m).1
  | cons i xs ih =>
    cases v with
    | cons _ _ tail _ => exact ih tail

theorem zeroSum (f : Person → Nat) (xs) :
    sumOf f xs=0 ↔ ∀ k∈xs,f k=0 := by
  induction xs with
  | nil => simp [sumOf]
  | cons k ks ih => rw [sumOf,List.forall_mem_cons,←ih]; omega



theorem discharged_iff {r l} (a : ledger r=some l) :
    l.unpaid=0 ↔ ∀ d k,about r.x.c d k=true → Schedule.balance r.x d k=some 0 := by
  obtain ⟨s,f⟩ := (ledger_iff ..).mp a
  have groupZero : l.unpaid=0 ↔ ∀ k∈rights r,Schedule.balance r.x r.payer k=some 0 := by
    constructor
    · intro b k m
      refine (Schedule.remaining ..).mpr ⟨_,s.amounts k m,s.valid,?_⟩
      intro z w
      have t : (snapshot r z).unpaid=0 := (congrArg Ledger.unpaid (f z w)).trans b
      exact (zeroSum _ _).mp t k m
    · intro b
      obtain ⟨z,w⟩ := present _ s.valid
      rw [←f z w]
      apply (zeroSum ..).mpr
      intro k m
      obtain ⟨n,t,_,p⟩ := (Schedule.remaining ..).mp (b k m)
      obtain rfl := Option.some.inj (t.symm.trans (s.amounts k m))
      exact p z w
  rw [groupZero]
  have source : about r.x.c r.payer r.holder=true := (endpoints ..).mpr ⟨s.payer,s.holder⟩
  constructor
  · intro b d k m
    cases h : toAll r.x.c with
    | true => exact released _ _ _ _ _ (b _ (by simp [rights,h])) s.solidary h source m
    | false =>
      have i := ((endpoints ..).mp m).2
      have g : about r.x.c r.payer k=true := (endpoints ..).mpr ⟨s.payer,i⟩
      rw [(sameDebtors _ _ _ _ (own r) s.solidary m g).1]
      exact b k (by simpa only [rights,h,Bool.false_eq_true,if_false] using i)
  intro b k m
  apply b
  apply (endpoints ..).mpr
  refine ⟨s.payer,?_⟩
  unfold rights at m
  split at m
  · simp at m
    subst k
    exact s.holder
  exact m



theorem tableSum (f : Person → Nat) (scale : Nat) (xs : Table)
    (h : ∀ k n,(k,n)∈xs → f k=n*scale) :
    sumOf f (xs.map Prod.fst)=sum xs*scale := by
  induction xs with
  | nil => simp [sumOf,sum]
  | cons a xs ih =>
    obtain ⟨k,n⟩ := a
    rw [List.map_cons,sumOf,sum,Nat.add_mul,h k n (.head _),ih (fun i b m => h i b (.tail _ m))]

theorem equalSumConst (v : Nat) (xs : List Person) :
    sumOf (fun _ => v) xs=v*xs.length := by
  induction xs with
  | nil => simp [sumOf]
  | cons i xs ih => rw [sumOf,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem limits (r : Request) (p : fromAll r.x.c=true)
    (i : r.payer∈names r) (j : r.holder∈holders r)
    (m : ∀ k∈holders r,∃ n,ticks r.x.c r.payer k=some n) :
    sumOf (Portions.due r) (rights r)=size r := by
  cases t : toAll r.x.c with
  | true =>
    have a : about r.x.c r.payer r.holder=true := (endpoints ..).mpr ⟨i,j⟩
    have u := (allOrEach _ _ _ _ p t a).mpr rfl
    simp [rights,t,sumOf,Portions.due,u,Expense.size,Expense.duty]
  | false =>
    have f : Frame (duty r) := ((JointDuty.determined_iff ..).mp p).1
    let v := reasonsFor (group r.x.c) .holders
    have q : JointDuty.determined (duty r) .holders v=false := t
    have g (k) (h : k∈holders r) :
        ∃ a,JointDuty.Quota (duty r) .holders v r.x.c.owners k a ∧
          Portions.due r k*a.count=a.total*r.x.c.scale := by
      obtain ⟨n,u⟩ := m k h
      obtain ⟨a,⟨_,_,b⟩,e⟩ := (measured ..).mp u
      have d : Portions.due r k=n := by simp [Portions.due,u]
      exact ⟨a,(b.resolve_right (by simp [p])).2,d.symm ▸ e⟩
    simp only [rights,t,Bool.false_eq_true,if_false]
    cases z : terms .externalBasis (duty r) .holders r.x.c.owners with
    | none =>
      have e (k) (h : k∈holders r) : Portions.due r k*(holders r).length=size r := by
        obtain ⟨a,⟨_,_,u⟩,y⟩ := g k h
        rcases u with ⟨bad,_⟩|⟨_,⟨_,rfl⟩|⟨_,_,b,_⟩⟩
        · rw [q] at bad; cases bad
        · exact y
        rw [z] at b
        cases b
      have same (k) (h : k∈holders r) : Portions.due r k=Portions.due r r.holder :=
        Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) ((e k h).trans (e _ j).symm)
      rw [equalSum _ (fun _ => Portions.due r r.holder) _ same,equalSumConst,e _ j]
    | some xs =>
      obtain ⟨a,⟨_,_,u⟩,_⟩ := g _ j
      have d : Division (duty r) .holders xs := by
        rcases u with ⟨bad,_⟩|⟨_,⟨bad,_⟩|⟨ys,_,e,b,_⟩⟩
        · rw [q] at bad; cases bad
        · rw [z] at bad; cases bad
        rw [z] at e
        cases e
        exact b
      have e (k n) (h : (k,n)∈xs) : Portions.due r k=n*r.x.c.scale := by
        have a : k∈holders r := by
          change k∈((duty r).side .holders).ids
          rw [←d.2.1]
          exact List.mem_map.mpr ⟨_,h,rfl⟩
        have w : ticks r.x.c r.payer k=some (n*r.x.c.scale) :=
          (measured ..).mpr ⟨⟨n,1⟩,⟨i,a,.inl ⟨p,f,a,.inr ⟨q,.inr ⟨xs,n,z,d,h,rfl⟩⟩⟩⟩,Nat.mul_one _⟩
        simp [Portions.due,w]
      have ids : xs.map Prod.fst=holders r := d.2.1
      rw [←ids,tableSum _ _ _ e,d.2.2]
      rfl

end Dogma.Plural.Payout
