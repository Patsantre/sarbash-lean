import Dogma.WindupPropertyRights




set_option autoImplicit false
namespace Dogma.Windup.Disposal

def money (x : Act) : Nat :=
  match x.what.object with
  | .money _ => x.what.units
  | _ => 0

def spent (xs : List Act) := xs.foldr (fun x n => money x + n) 0

def pieces (x : Act) : List Key :=
  match x.what.object with
  | .thing k => [k]
  | _ => []

def sent (xs : List Act) := xs.bind pieces
def remaining (p : Inventory) (xs : List Act) :=
  (ids p).filter fun i => decide (i ∉ sent xs)

theorem sent_iff (xs i) :
    i ∈ sent xs ↔ ∃ x ∈ xs, x.what.object = .thing i := by
  have eq (x : Act) : i ∈ pieces x ↔ x.what.object = .thing i := by
    cases e : x.what.object <;> simp [pieces,e,eq_comm]
  simp only [sent,Joint.collect,eq]

def audit (p : Inventory) (xs : List Act) :=
  release p && Trace.ordered xs &&
    Many.distinct (((journal p.file) ++ xs).map Item.uid) &&
    Many.distinct (((journal p.file) ++ xs).map Item.time) &&
    Many.distinct (sent xs) && xs.all (proper p) &&
    decide (cost p.file + spent xs ≤ p.file.cash)

def History (p : Inventory) (xs : List Act) :=
  Available p ∧ Trace.Admissible xs ∧
    Many.Distinct (((journal p.file) ++ xs).map Item.uid) ∧
    Many.Distinct (((journal p.file) ++ xs).map Item.time) ∧
    Many.Distinct (sent xs) ∧ ∀ x ∈ xs, Proper p x

theorem audit_iff (p xs) : audit p xs = true ↔
    History p xs ∧ cost p.file + spent xs ≤ p.file.cash := by
  simp only [audit,History,Bool.and_eq_true,release_iff,Trace.ordered_iff,Many.distinct_iff,
    List.all_eq_true,decide_eq_true_eq,and_assoc]
  apply and_congr_right
  intro a
  simp only [proper_iff p _ a]

def distribute (p : Inventory) (xs : List Act) : Option (Nat × List Key) :=
  if audit p xs then some (p.file.cash - (cost p.file + spent xs), remaining p xs)
  else none

theorem distribute_iff (p xs n ks) :
    distribute p xs = some (n,ks) ↔
      History p xs ∧ cost p.file + spent xs + n = p.file.cash ∧ ks = remaining p xs := by
  unfold distribute
  split
  · rename_i h
    obtain ⟨v,b⟩ := (audit_iff ..).mp h
    have eq : p.file.cash - (cost p.file + spent xs) = n ↔
        cost p.file + spent xs + n = p.file.cash := by omega
    simp only [Option.some.injEq,Prod.mk.injEq,v,true_and,eq,eq_comm (a:=ks)]
  · rename_i h
    rw [audit_iff] at h
    constructor
    · intro e; cases e
    · rintro ⟨a,b,_⟩
      exact (h ⟨a,by omega⟩).elim

variable {p : Inventory} {xs ys : List Act} {n : Nat} {ks : List Key}

theorem cashBalance (h : distribute p xs = some (n,ks)) :
    close p.file = some (0,spent xs + n) ∧
    Order.given (books p.file) + capital p.file + spent xs + n = p.file.cash := by
  obtain ⟨v,e,_⟩ := (distribute_iff ..).mp h
  exact ⟨(beforeIssue ..).mpr ⟨v.1.1,by rw [←Nat.add_assoc]; exact e⟩,e⟩

theorem earlier (h : distribute p xs = some (n,ks)) {x} (m : x ∈ xs) :
    Window p.file x.time ∧
    (∀ q ∈ p.file.claims, Received q.obligation q.entry.when q.settled q.obligation.units ∧
      writeOff q .debtor p.file.c p.file.s p.file.noOther = some 0) ∧
    (∀ a ∈ p.file.shifts, Legal a.book a.law ∧
      decideCase a.book p.file.c p.file.s (.reassigned a.law) = some (assigned a.book a.law)) ∧
    (∀ r ∈ p.file.funds, Legal r.plan.opening r.plan.law ∧
      Received (Fund.capital r.plan) p.file.c r.acts (Fund.target r.plan)) := by
  have v := ((distribute_iff ..).mp h).1
  have r := v.1.1
  have z := (Bool.and_eq_true ..).mp ((ready_iff ..).mpr r)
  refine ⟨(v.2.2.2.2.2 x m).1,?_,?_,?_⟩
  · intro q u
    have paid := (allPaid ..).mp ((beq_iff_eq ..).mp z.2) q u
    exact ⟨r.2 q u,((each _ r.1 q u).2.1.trans (congrArg some ((Pool.cleared _).mpr paid)))⟩
  · intro a u
    have d := successor _ r.1 a u
    exact ⟨d.2.1,d.2.2.1⟩
  · intro a u
    have d := reserve _ r.1 a u
    exact ⟨d.1,d.2.1⟩


def Delivered (p : Inventory) (xs : List Act) (i : Key) (who : Person) :=
  ∃ x ∈ xs, ∃ b, Entitled p x.time b ∧ b.object = .thing i ∧ b.creditor = who ∧
    Qualifies b x ∧ x.what.units = 1

theorem delivery_iff (h : distribute p xs = some (n,ks)) (i who) :
    Delivered p xs i who ↔
      ∃ x ∈ xs, x.what.object = .thing i ∧ x.what.recipient = who := by
  constructor
  · rintro ⟨x,m,b,_,o,r,q,_⟩
    exact ⟨x,m,q.2.2.1.2.2.2.1.symm.trans o,q.2.2.1.2.1.symm.trans r⟩
  · rintro ⟨x,m,o,r⟩
    have v := ((distribute_iff ..).mp h).1
    rcases (v.2.2.2.2.2 x m).2 with c|⟨u,b,t,q⟩
    · have e := c.1
      rw [o] at e
      cases e
    · exact ⟨x,m,b,t,q.2.2.1.2.2.2.1.trans o,q.2.2.1.2.1.trans r,q,u⟩

theorem stock_iff (h : distribute p xs = some (n,ks)) (i) :
    i ∈ ks ↔ i ∈ ids p ∧ ¬∃ who, Delivered p xs i who := by
  rw [((distribute_iff ..).mp h).2.2]
  simp only [remaining,List.mem_filter,decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply not_congr
  rw [sent_iff]
  constructor
  · rintro ⟨x,u,o⟩
    exact ⟨_,(delivery_iff h ..).mpr ⟨x,u,o,rfl⟩⟩
  · rintro ⟨a,v⟩
    obtain ⟨x,m,o,_⟩ := (delivery_iff h ..).mp v
    exact ⟨x,m,o⟩

theorem owned (p : Inventory) (xs i who) (h : Delivered p xs i who) :
    who ∈ p.members ∧ ∃ v ∈ p.lots, v.id = i ∧ v.owner = p.file.entry.entity ∧
      v.title = .yes ∧ v.free = .yes := by
  obtain ⟨_,_,b,t,o,rfl,_⟩ := h
  obtain ⟨d,m,_,_,_,v,hv,k,g,u⟩ := title t
  exact ⟨m,v,hv,Object.thing.inj (k.symm.trans o),g.trans d,u⟩

theorem finished_iff (p xs) : distribute p xs = some (0,[]) ↔
    History p xs ∧ cost p.file + spent xs = p.file.cash ∧
      ∀ i ∈ ids p, ∃ who, Delivered p xs i who := by
  constructor
  · intro h
    obtain ⟨v,e,_⟩ := (distribute_iff ..).mp h
    refine ⟨v,e,fun i m => ?_⟩
    by_cases k : i ∈ sent xs
    · obtain ⟨x,u,o⟩ := (sent_iff ..).mp k
      exact ⟨_,(delivery_iff h ..).mpr ⟨x,u,o,rfl⟩⟩
    · have g := ((distribute_iff ..).mp h).2.2
      have t : i ∈ remaining p xs := List.mem_filter.mpr ⟨m,decide_eq_true k⟩
      rw [←g] at t
      cases t
  · rintro ⟨v,e,f⟩
    have h := (distribute_iff p xs 0 (remaining p xs)).mpr ⟨v,e,rfl⟩
    suffices remaining p xs = [] by rw [this] at h; exact h
    cases z : remaining p xs with
    | nil => rfl
    | cons i tail =>
      have q := (stock_iff h i).mp (by rw [z]; exact List.mem_cons_self ..)
      exact False.elim (q.2 (f i q.1))

theorem disjoint {α : Type} {as bs : List α} (h : Many.Distinct (as ++ bs))
    {i} (m : i ∈ as) : i ∉ bs := by
  induction as with
  | nil => cases m
  | cons x as ih =>
    rw [List.cons_append] at h
    cases h with
    | cons no tail =>
      rcases List.mem_cons.mp m with rfl|m
      · exact fun k => no (Joint.append.mpr (.inr k))
      · exact ih tail m


theorem noActTwice (h : distribute p xs = some (n,ks)) (a b : List Act)
    (cut : journal p.file ++ xs = a ++ b) {x y} (m : x ∈ a) (u : y ∈ b) :
    x.uid ≠ y.uid ∧ x.time ≠ y.time := by
  obtain ⟨_,_,d,t,_⟩ := ((distribute_iff ..).mp h).1
  rw [cut,List.map_append] at d t
  exact ⟨fun eq => disjoint d (List.mem_map.mpr ⟨x,m,eq⟩) (List.mem_map.mpr ⟨y,u,rfl⟩),
    fun eq => disjoint t (List.mem_map.mpr ⟨x,m,eq⟩) (List.mem_map.mpr ⟨y,u,rfl⟩)⟩

theorem sent_append (a b : List Act) : sent (a ++ b) = sent a ++ sent b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change pieces x ++ sent (xs ++ b) = (pieces x ++ sent xs) ++ sent b
    rw [ih,List.append_assoc]

theorem noThingTwice (h : distribute p (xs ++ ys) = some (n,ks)) {x y i}
    (m : x ∈ xs) (u : y ∈ ys) (o : x.what.object = .thing i) :
    y.what.object ≠ .thing i := by
  have d := ((distribute_iff ..).mp h).1.2.2.2.2.1
  rw [sent_append] at d
  exact fun e => disjoint d ((sent_iff ..).mpr ⟨x,m,o⟩) ((sent_iff ..).mpr ⟨y,u,e⟩)

theorem spent_append (a b : List Act) : spent (a ++ b) = spent a + spent b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change money x + spent (xs ++ b) = money x + spent xs + spent b
    rw [ih,Nat.add_assoc]

theorem distinctPrefix {α : Type} {a b : List α} (h : Many.Distinct (a ++ b)) :
    Many.Distinct a := by
  induction a with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons no tail => exact .cons (fun m => no (Joint.append.mpr (.inl m))) (ih tail)

theorem tracePrefix {a b : List Act} (h : Trace.Admissible (a ++ b)) :
    Trace.Admissible a := by
  induction a with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ _ t f => exact .cons _ _ (ih t) (fun y m => f y (Joint.append.mpr (.inl m)))

theorem prefixBalance (h : distribute p (xs ++ ys) = some (n,ks)) :
    distribute p xs = some (spent ys + n,remaining p xs) ∧
    ∀ i, i ∈ ks ↔ i ∈ remaining p xs ∧ i ∉ sent ys := by
  obtain ⟨⟨a,tr,u,t,d,f⟩,e,rfl⟩ := (distribute_iff ..).mp h
  rw [←List.append_assoc,List.map_append] at u t
  rw [sent_append] at d
  rw [spent_append] at e
  constructor
  · exact (distribute_iff ..).mpr
      ⟨⟨a,tracePrefix tr,distinctPrefix u,distinctPrefix t,distinctPrefix d,
        fun x m => f x (Joint.append.mpr (.inl m))⟩,by omega,rfl⟩
  · intro i
    simp only [remaining,List.mem_filter,decide_eq_true_eq,sent_append,Joint.append,
      not_or,and_assoc]



def pending (p : Inventory) (xs : List Act) (t : Moment) : Option (List Bond) := do
  let (_,left) ← distribute p xs
  let bs ← rights p t
  if xs.all (fun x => x.time.earlier t) then
    some (bs.filter fun b => decide (b.object ∈ left.map Object.thing))
  else none

theorem pending_iff (h : distribute p xs = some (n,ks)) (t b) :
    (∃ bs, pending p xs t = some bs ∧ b ∈ bs) ↔
    (∀ x ∈ xs, x.time.earlier t = true) ∧ Entitled p t b ∧
      ∃ i, b.object = .thing i ∧ ¬∃ who, Delivered p xs i who := by
  have link : Entitled p t b → (b.object ∈ ks.map Object.thing ↔
      ∃ i, b.object = .thing i ∧ ¬∃ who, Delivered p xs i who) := by
    intro e
    constructor
    · intro m
      obtain ⟨i,k,u⟩ := List.mem_map.mp m
      exact ⟨i,u.symm,((stock_iff h i).mp k).2⟩
    · rintro ⟨i,u,k⟩
      obtain ⟨_,_,_,_,_,v,m,o,_⟩ := title e
      exact List.mem_map.mpr ⟨i,(stock_iff h i).mpr
        ⟨List.mem_map.mpr ⟨v,m,Object.thing.inj (o.symm.trans u)⟩,k⟩,u.symm⟩
  have eq : (Entitled p t b ∧ ∃ i, b.object = .thing i ∧ ¬∃ who, Delivered p xs i who) ↔
      Entitled p t b ∧ b.object ∈ ks.map Object.thing :=
    and_congr_right fun e => (link e).symm
  rw [eq,←rights_iff]
  cases r : rights p t with
  | none => simp [pending,h,r]
  | some ls =>
    by_cases a : xs.all (fun x => x.time.earlier t) = true
    · have v : ∀ x ∈ xs, x.time.earlier t = true := (List.all_eq_true ..).mp a
      simp only [pending,h,r,Option.bind_eq_bind,Option.bind,a,if_true,Option.some.injEq]
      constructor
      · rintro ⟨_,rfl,m⟩
        have z := List.mem_filter.mp m
        exact ⟨v,⟨ls,rfl,z.1⟩,of_decide_eq_true z.2⟩
      · rintro ⟨_,⟨_,rfl,m⟩,u⟩
        exact ⟨_,rfl,List.mem_filter.mpr ⟨m,decide_eq_true u⟩⟩
    · have v := mt (List.all_eq_true ..).mpr a
      simp [pending,h,r,v]


theorem otherItems (b : Bond) (i : Key) (o : b.object = .thing i) (t : Moment)
    (a z : List Act) (noneSent : i ∉ sent a) :
    volume b t (a ++ z) = volume b t z := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have skip : ¬ (x.time.through t = true ∧ b.direct x = true) := by
      intro h
      have q := (direct_iff ..).mp h.2
      exact noneSent ((sent_iff ..).mpr
        ⟨x,List.mem_cons_self ..,q.2.2.1.2.2.2.1.symm.trans o⟩)
    rw [List.cons_append,volume,if_neg skip,Nat.zero_add]
    apply ih
    intro m
    obtain ⟨y,u,v⟩ := (sent_iff ..).mp m
    exact noneSent ((sent_iff ..).mpr ⟨y,List.mem_cons_of_mem _ u,v⟩)




theorem atDelivery {x : Act} {i : Key}
    (h : distribute p (xs ++ x :: ys) = some (n,ks))
    (o : x.what.object = .thing i) :
    i ∉ ks ∧ ∃ b bs, pending p xs x.time = some bs ∧ b ∈ bs ∧
      b.object = .thing i ∧ Qualifies b x ∧
      Received b p.file.entry.when (xs ++ x :: ys) 1 := by
  have m : x ∈ xs ++ x :: ys := Joint.append.mpr (.inr (List.mem_cons_self ..))
  have v := ((distribute_iff ..).mp h).1
  have tr : Trace.Admissible (xs ++ [x]) := by
    apply tracePrefix (b:=ys)
    rw [List.append_assoc]
    exact v.2.1
  have before : i ∉ sent xs := by
    intro g
    obtain ⟨y,u,a⟩ := (sent_iff ..).mp g
    exact noThingTwice h u (List.mem_cons_self ..) a o
  have after : i ∉ sent ys := by
    intro g
    obtain ⟨y,u,a⟩ := (sent_iff ..).mp g
    have e : distribute p ((xs ++ [x]) ++ ys) = some (n,ks) := by
      rw [List.append_assoc]
      exact h
    exact noThingTwice e (Joint.append.mpr (.inr (List.mem_cons_self ..))) u o a
  have left := (prefixBalance h).1
  have done := (delivery_iff h i x.what.recipient).mpr ⟨x,m,o,rfl⟩
  refine ⟨fun k => ((stock_iff h i).mp k).2 ⟨_,done⟩,?_⟩
  rcases (v.2.2.2.2.2 x m).2 with c|⟨unit,b,e,q⟩
  · have err := c.1
    rw [o] at err
    contradiction
  have obj := q.2.2.1.2.2.2.1.trans o
  have pendingNow : ∃ bs, pending p xs x.time = some bs ∧ b ∈ bs := by
    apply (pending_iff left ..).mpr
    refine ⟨fun y u => (preceding _ _ _ tr u).1,e,i,obj,?_⟩
    rintro ⟨who,d⟩
    obtain ⟨y,u,k,_⟩ := (delivery_iff left ..).mp d
    exact before ((sent_iff ..).mpr ⟨y,u,k⟩)
  obtain ⟨bs,g,k⟩ := pendingNow
  refine ⟨b,bs,g,k,obj,q,(received_iff ..).mp ?_⟩
  have time : x.time.through p.file.entry.when = true := by
    simp [Moment.through,e.2.1.1]
  have zero := otherItems b i obj p.file.entry.when ys [] after
  rw [List.append_nil] at zero
  rw [otherItems b i obj _ _ _ before,volume,if_pos ⟨time,(direct_iff ..).mpr q⟩,
    zero,volume,Nat.add_zero,unit]

end Dogma.Windup.Disposal
