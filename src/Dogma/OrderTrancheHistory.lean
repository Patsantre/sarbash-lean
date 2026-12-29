import Dogma.OrderTranche





set_option autoImplicit false
namespace Dogma.Rank.Tranche
open Direct (Row Part sumBy sum_append actual)

def before (ys : List Row) (x : Row) :=
  ys.filter (fun y => y.cash.time.earlier x.cash.time)

def seen (xs : List Row) (t : Moment) :=
  xs.filter (fun x => x.cash.time.through t)

def space (c : Pact) (ys : List Row) (s : Side) :=
  decide (paid c ys s + moved c ys s ≤ (loan c s).units ∧ moved c ys s ≤ paid c ys (other s))

theorem space_iff (c ys) : (space c ys .high && space c ys .low) = true ↔ Room c ys := by
  simp only [space,Bool.and_eq_true,decide_eq_true_eq,Room]
  exact ⟨fun ⟨a,b⟩ s => by cases s <;> assumption,fun h => ⟨h _,h _⟩⟩

def source (c : Pact) (ys : List Row) (x : Row) (s : Side) (p : Part) :=
  decide (0 < p.2) && (before ys x).any fun y =>
    y.cash.uid == p.1 && (loan c (other s)).direct y.cash &&
    decide (sumBy (Direct.debit p.1) ys ≤ y.cash.what.units)

def Origin (c : Pact) (ys : List Row) (x : Row) (s : Side) (p : Part) :=
  0 < p.2 ∧ ∃ y ∈ ys, y.cash.time.earlier x.cash.time = true ∧
    y.cash.uid = p.1 ∧ Qualifies (loan c (other s)) y.cash ∧
    sumBy (Direct.debit p.1) ys ≤ y.cash.what.units

theorem source_iff (c ys x s p) : source c ys x s p = true ↔ Origin c ys x s p := by
  simp [source,Origin,before,List.any_eq_true,List.mem_filter,direct_iff,and_assoc]

def checkPayment (c : Pact) (k : Nat) (ys : List Row) (x : Row) (ps : List Part) (s : Side) :=
  let pre := before ys x
  (bank c s).direct x.cash && decide (x.cash.what.units ≤ limit c k pre s) &&
    ps.all (source c ys x s)

def Payment (c : Pact) (k : Nat) (ys : List Row) (x : Row) (ps : List Part) (s : Side) :=
  let pre := before ys x
  Qualifies (bank c s) x.cash ∧
    held c pre s + x.cash.what.units ≤ target c.terms k (total c pre) s ∧
    paid c pre s + moved c pre s + x.cash.what.units ≤ (loan c s).units ∧
    moved c pre s + x.cash.what.units ≤ paid c pre (other s) ∧
    ∀ p ∈ ps, Origin c ys x s p

theorem payment_iff (c k ys x ps s) :
    checkPayment c k ys x ps s = true ↔ Payment c k ys x ps s := by
  simp only [checkPayment,Payment,direct_iff,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,source_iff,and_assoc,limit,gap,left,supply,Nat.le_min]
  apply and_congr_right
  intro ok
  have pos := ok.2.2.2
  have aux (n a b d : Nat) (p : 0 < n) : n ≤ a-b-d ↔ b+d+n ≤ a := by omega
  have aux' (n a b : Nat) (p : 0 < n) : n ≤ a-b ↔ b+n ≤ a := by omega
  rw [aux _ _ _ _ pos,aux' _ _ _ pos,aux' _ _ _ pos]

def checkRow (c : Pact) (k : Nat) (ys : List Row) (x : Row) : Bool :=
  match x.route with
  | .senior => c.senior.direct x.cash
  | .junior => c.junior.direct x.cash
  | .forward ps =>
    Direct.distinct ps && sumBy Prod.snd ps == x.cash.what.units &&
    (checkPayment c k ys x ps .high || checkPayment c k ys x ps .low)
  | .assignee => false

def Step (c : Pact) (k : Nat) (ys : List Row) (x : Row) : Prop :=
  match x.route with
  | .senior => Qualifies c.senior x.cash
  | .junior => Qualifies c.junior x.cash
  | .forward ps =>
    (∀ a p b, ps = a ++ p::b → ∀ q ∈ b, p.1 ≠ q.1) ∧
    sumBy Prod.snd ps = x.cash.what.units ∧ ∃ s, Payment c k ys x ps s
  | .assignee => False

theorem step_iff (c k ys x) : checkRow c k ys x = true ↔ Step c k ys x := by
  cases h : x.route with
  | forward ps =>
    simp only [checkRow,Step,h,Bool.and_eq_true,Direct.distinct_iff,beq_iff_eq,
      Bool.or_eq_true,payment_iff,and_assoc]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    constructor
    · rintro (u|u)
      · exact ⟨.high,u⟩
      · exact ⟨.low,u⟩
    · rintro ⟨(_|_),g⟩
      · exact .inl g
      · exact .inr g
  | _ => simp [checkRow,Step,h,direct_iff]

def inspect (c : Pact) (k : Nat) (ms : Marks) (xs : List Row) (t : Moment) :=
  let ys := actual xs t
  consent c k ms && Local.live c && Trace.ordered ((seen xs t).map Row.cash) &&
    (space c ys .high && space c ys .low) &&
    ys.all (fun x => (space c (before ys x) .high && space c (before ys x) .low) &&
      checkRow c k ys x)

def Facts (c : Pact) (k : Nat) (ms : Marks) (xs : List Row) (t : Moment) :=
  let ys := actual xs t
  Signed c k ms ∧ Local.Current c ∧ Trace.Admissible ((seen xs t).map Row.cash) ∧
    Room c ys ∧ ∀ x ∈ ys, Room c (before ys x) ∧ Step c k ys x

theorem inspect_iff (c k ms xs t) : inspect c k ms xs t = true ↔ Facts c k ms xs t := by
  have u (ys) : (space c ys .high = true ∧ space c ys .low = true) ↔ Room c ys := by
    rw [← Bool.and_eq_true,space_iff]
  simp only [inspect,Facts,u,Bool.and_eq_true,consent_iff,Local.live_iff,
    Trace.ordered_iff,List.all_eq_true,step_iff,and_assoc]

theorem Facts.law {c k ms xs t} (h : Facts c k ms xs t) : c.terms.legal = true :=
  h.1.1.2.2.2.2.2.2.2.2.2.1

theorem Facts.room {c k ms xs t} (h : Facts c k ms xs t) : Room c (actual xs t) :=
  h.2.2.2.1

theorem actual_ordered {xs t} (h : Trace.Admissible ((seen xs t).map Row.cash)) :
    Trace.Admissible ((actual xs t).map Row.cash) := by
  have eq : actual xs t = (seen xs t).filter Row.received := by
    unfold actual seen
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases a : x.received <;> cases b : x.cash.time.through t <;> simp [List.filter,a,b,ih]
  rw [eq]
  have aux (ys : List Row) (p : Trace.Admissible (ys.map Row.cash)) :
      Trace.Admissible ((ys.filter Row.received).map Row.cash) := by
    induction ys with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.map_cons] at p
      cases p with
      | cons _ _ tail sep =>
        rw [List.filter]
        split
        · rw [List.map_cons]
          refine .cons _ _ (ih tail) ?_
          intro b m
          obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
          exact sep _ (List.mem_map.mpr ⟨y,(List.mem_filter.mp u).1,rfl⟩)
        · exact ih tail
  exact aux _ h

theorem Facts.ordered {c k ms xs t} (h : Facts c k ms xs t) :
    Trace.Admissible ((actual xs t).map Row.cash) := actual_ordered h.2.2.1

theorem filter_append (f : Row → Bool) (xs ys : List Row) :
    (xs ++ ys).filter f = xs.filter f ++ ys.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases a : f x <;> simp [List.filter,a,ih]


theorem prefix_eq {ys : List Row} (ord : Trace.Admissible (ys.map Row.cash))
    {pre x post} (e : ys = pre ++ x::post) : before ys x = pre := by
  subst ys
  obtain ⟨l,r⟩ := Direct.uniqueCut pre post x ord
  have yes (zs : List Row) (h : ∀ y ∈ zs, y.cash.time.earlier x.cash.time = true) :
      before zs x = zs := by
    induction zs with
    | nil => rfl
    | cons y ys ih =>
      unfold before at *
      simp [List.filter,h y (List.mem_cons_self ..),ih (fun z m => h z (List.mem_cons_of_mem _ m))]
  have no (zs : List Row) (h : ∀ y ∈ zs, y.cash.time.earlier x.cash.time ≠ true) :
      before zs x = [] := by
    induction zs with
    | nil => rfl
    | cons y ys ih =>
      unfold before at *
      rw [List.filter,Bool.eq_false_iff.mpr (h y (List.mem_cons_self ..))]
      exact ih (fun z m => h z (List.mem_cons_of_mem _ m))
  have u := yes pre (fun y m => (l y m).2)
  have v : before (x::post) x = [] := by
    apply no
    intro y m f
    rcases List.mem_cons.mp m with rfl|m
    · simp [Moment.before_iff] at f
    · have g := Moment.trans (r y m).2 f
      simp [Moment.before_iff] at g
  unfold before at *
  rw [filter_append,u,v,List.append_nil]

theorem sourceAddress {c} (pair : Local.BankPair c) {x : Item Delivery} {s r : Side}
    (p : Qualifies (bank c s) x) (q : Qualifies (bank c r) x) : s = r := by
  have a : (loan c s).creditor = (loan c r).creditor := p.2.2.1.2.1.trans q.2.2.1.2.1.symm
  cases s <;> cases r <;> first | rfl | exact False.elim (pair.2.2.1 a) |
    exact False.elim (pair.2.2.1 a.symm)

theorem separate {c} (pair : Local.BankPair c) {x : Item Delivery} {s r : Side}
    (p : Qualifies (bank c s) x) (q : Qualifies (loan c r) x) : False := by
  have a : (loan c r).debtor = (loan c (other s)).creditor :=
    q.2.2.1.1.trans p.2.2.1.1.symm
  rw [debtor pair r,← debtor pair (other s)] at a
  cases s
  · exact pair.2.2.2.1 a
  · exact pair.2.2.2.2.1 a



theorem payment {c k ms xs t} (h : Facts c k ms xs t) {x s}
    (m : x ∈ actual xs t) (q : Qualifies (bank c s) x.cash) :
    ∃ ps, x.route = .forward ps ∧ Direct.distinct ps = true ∧
      sumBy Prod.snd ps = x.cash.what.units ∧ Payment c k (actual xs t) x ps s := by
  have g := (h.2.2.2.2 x m).2
  cases a : x.route <;> simp only [Step,a] at g
  · exact False.elim (separate (r:=.low) h.1.1 q g)
  · exact False.elim (separate (r:=.high) h.1.1 q g)
  · obtain ⟨d,e,r,v⟩ := g
    have u := sourceAddress h.1.1 q v.1
    subst r
    exact ⟨_,rfl,(Direct.distinct_iff _).mpr d,e,v⟩

theorem origin {c k ms xs t} (h : Facts c k ms xs t) {pre x post ps p}
    (cut : actual xs t = pre ++ x::post) (route : x.route = .forward ps) (part : p ∈ ps) :
    ∃ s, Qualifies (bank c s) x.cash ∧ x.cash.what.units ≤ limit c k pre s ∧
      0 < p.2 ∧ ∃ y ∈ pre, y.cash.uid = p.1 ∧ Qualifies (loan c (other s)) y.cash ∧
      y.cash.time.earlier x.cash.time = true ∧
      sumBy (Direct.debit p.1) (actual xs t) ≤ y.cash.what.units ∧
      ∀ z ∈ actual xs t, z.cash.uid = p.1 → z = y := by
  have m : x ∈ actual xs t := cut.symm ▸ Joint.append.mpr (.inr (List.mem_cons_self ..))
  have step := (h.2.2.2.2 x m).2
  simp only [Step,route] at step
  obtain ⟨_,_,s,v⟩ := step
  have w := (payment_iff ..).mpr v
  simp only [checkPayment,Bool.and_eq_true,decide_eq_true_eq,prefix_eq h.ordered cut] at w
  obtain ⟨a,y,u,time,i,b,d⟩ := v.2.2.2.2 p part
  have l : y ∈ before (actual xs t) x := List.mem_filter.mpr ⟨u,time⟩
  rw [prefix_eq h.ordered cut] at l
  exact ⟨s,v.1,w.1.2,a,y,l,i,b,time,d,
    fun z mem eq => Direct.uniqueRow h.ordered mem u (eq.trans i.symm)⟩

private theorem part_of_spend (ys : List Row) (i : Key)
    (pos : 0 < sumBy (Direct.debit i) ys) :
    ∃ x ∈ ys, ∃ ps, x.route = .forward ps ∧ ∃ p ∈ ps, p.1 = i := by
  induction ys with
  | nil => exact False.elim (Nat.not_lt_zero _ pos)
  | cons x xs ih =>
    rw [sumBy] at pos
    by_cases h : 0 < sumBy (Direct.debit i) xs
    · obtain ⟨y,m,u⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem _ m,u⟩
    have v : 0 < Direct.debit i x := by omega
    cases e : x.route <;> simp only [Direct.debit,e] at v <;> try contradiction
    rename_i ps
    refine ⟨x,List.mem_cons_self ..,ps,e,?_⟩
    clear e pos h ih
    induction ps with
    | nil => exact False.elim (Nat.not_lt_zero _ v)
    | cons p ps rec =>
      by_cases eq : p.1 = i
      · exact ⟨p,List.mem_cons_self ..,eq⟩
      simp only [sumBy,if_neg eq,Nat.zero_add] at v
      obtain ⟨q,m,w⟩ := rec v
      exact ⟨q,List.mem_cons_of_mem _ m,w⟩

theorem noDouble {c k ms xs t} (h : Facts c k ms xs t) (i : Key) :
    let ys := actual xs t
    sumBy (Direct.debit i) ys = 0 ∨
    ∃ y ∈ ys, y.cash.uid = i ∧ (∃ r, Qualifies (loan c r) y.cash) ∧
      sumBy (Direct.debit i) ys ≤ y.cash.what.units ∧
      ∀ z ∈ ys, z.cash.uid = i → z = y := by
  dsimp only
  by_cases e : sumBy (Direct.debit i) (actual xs t) = 0
  · exact .inl e
  obtain ⟨x,m,ps,a,p,b,rfl⟩ := part_of_spend _ _ (Nat.pos_of_ne_zero e)
  have g := (h.2.2.2.2 x m).2
  simp only [Step,a] at g
  obtain ⟨_,_,s,u⟩ := g
  obtain ⟨_,y,w,_,i,q,le⟩ := u.2.2.2.2 p b
  exact .inr ⟨y,w,i,⟨_,q⟩,le,fun z l j => Direct.uniqueRow h.ordered l w (j.trans i.symm)⟩

theorem amount_append (b xs ys) :
    amount b (xs ++ ys) = amount b xs + amount b ys := sum_append ..



theorem transition {c k ms xs t} (h : Facts c k ms xs t) {pre x post s}
    (cut : actual xs t = pre ++ x::post) (q : Qualifies (bank c s) x.cash) :
    let now := pre ++ [x]
    let n := x.cash.what.units
    total c now = total c pre ∧ moved c now s = moved c pre s + n ∧
    moved c now (other s) = moved c pre (other s) ∧
    held c now s = held c pre s + n ∧ left c now s + n = left c pre s ∧
    gap c k now s + n = gap c k pre s := by
  have m : x ∈ actual xs t := cut.symm ▸ Joint.append.mpr (.inr (List.mem_cons_self ..))
  obtain ⟨ps,_,_,_,v⟩ := payment h m q
  simp only [Payment,prefix_eq h.ordered cut] at v
  obtain ⟨_,goal,right,_,_⟩ := v
  have paidEq (r) : paid c (pre ++ [x]) r = paid c pre r := by
    have bad : ¬ Qualifies (loan c r) x.cash := separate h.1.1 q
    simp [paid,amount_append,show amount (loan c r) [x] = 0 by
      simp [amount,sumBy,credit,direct_iff,bad]]
  have u : total c (pre ++ [x]) = total c pre := by simp [total,paidEq]
  have add : moved c (pre ++ [x]) s = moved c pre s + x.cash.what.units := by
    simp [moved,amount,sum_append,sumBy,credit,direct_iff,q]
  have opp : moved c (pre ++ [x]) (other s) = moved c pre (other s) := by
    have no : ¬ Qualifies (bank c (other s)) x.cash := by
      intro a
      have e := sourceAddress h.1.1 a q
      cases s <;> cases e
    simp [moved,amount,sum_append,sumBy,credit,direct_iff,no]
  have available := h.2.2.2.2 x m |>.1 (other s) |>.2
  rw [prefix_eq h.ordered cut,twice] at available
  have e : held c (pre ++ [x]) s = held c pre s + x.cash.what.units := by
    rw [held,held,paidEq,add,opp]
    omega
  dsimp only
  refine ⟨u,add,opp,e,?_,?_⟩
  · rw [left,left,paidEq,add]
    omega
  · rw [gap,gap,u,e]
    omega



def Funded (c : Pact) (s : Side) (ys : List Row) (x : Row) (ps : List Part) :=
  ∀ p ∈ ps, 0 < p.2 ∧ ∃ y ∈ ys, y.cash.uid = p.1 ∧ Qualifies (loan c (other s)) y.cash ∧
    sumBy (Direct.debit p.1) ys + Direct.debit p.1 x ≤ y.cash.what.units

private theorem extend_step {c k ys x s ps} (ord : Trace.Admissible ((ys ++ [x]).map Row.cash))
    (rt : x.route = .forward ps) (fund : Funded c s ys x ps) {w : Row}
    (wm : w ∈ ys) (step : Step c k ys w) : Step c k (ys ++ [x]) w := by
  have early := ((Direct.uniqueCut ys [] x ord).1 w wm).2
  have late : x.cash.time.earlier w.cash.time = false := by
    rw [← Bool.not_eq_true]
    intro e
    have u := Moment.trans early e
    simp [Moment.before_iff] at u
  have eq : before (ys ++ [x]) w = before ys w := by
    simp [before,filter_append,List.filter,late]
  cases e : w.route <;> simp only [Step,e] at step ⊢ <;> try assumption
  obtain ⟨d,n,r,ok⟩ := step
  refine ⟨d,n,r,?_⟩
  simp only [Payment,eq] at ok ⊢
  obtain ⟨q,l,a,b,g⟩ := ok
  refine ⟨q,l,a,b,?_⟩
  intro p m
  obtain ⟨pos,y,mem,u,i,addr,lim⟩ := g p m
  have old : y ∈ ys ++ [x] := Joint.append.mpr (.inl mem)
  refine ⟨pos,y,old,u,i,addr,?_⟩
  rw [sum_append,sumBy,sumBy,Nat.add_zero]
  by_cases has : ∃ v ∈ ps, v.1 = p.1
  · obtain ⟨v,j,f⟩ := has
    obtain ⟨_,z,zmem,jj,_,h⟩ := fund v j
    have same := Direct.uniqueRow ord (x:=z) (Joint.append.mpr (.inl zmem)) old
      (jj.trans (f.trans i.symm))
    rw [same,f] at h
    exact h
  · have none : Direct.debit p.1 x = 0 := by
      by_cases a : Direct.debit p.1 x = 0
      · exact a
      have ppos : 0 < sumBy (Direct.debit p.1) [x] := by
        simpa [sumBy] using Nat.pos_of_ne_zero a
      obtain ⟨z,mz,parts,rr,y,my,j⟩ := part_of_spend _ _ ppos
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mz
      subst z
      rw [rt] at rr
      cases rr
      exact False.elim (has ⟨y,my,j⟩)
    simpa [none] using lim

private theorem room_next {c ys s x} (pair : Local.BankPair c) (h : Room c ys)
    (q : Qualifies (bank c s) (Row.cash x))
    (money : moved c ys s + x.cash.what.units ≤ paid c ys (other s))
    (title : paid c ys s + moved c ys s + x.cash.what.units ≤ (loan c s).units) :
    Room c (ys ++ [x]) := by
  have p (r) : paid c (ys ++ [x]) r = paid c ys r := by
    have bad : ¬ Qualifies (loan c r) x.cash := separate pair q
    simp [paid,amount,sum_append,sumBy,credit,direct_iff,bad]
  intro r
  rw [p,p]
  by_cases eq : r = s
  · subst r
    have add : moved c (ys ++ [x]) s = moved c ys s + x.cash.what.units := by
      simp [moved,amount,sum_append,sumBy,credit,direct_iff,q]
    rw [add,← Nat.add_assoc]
    exact ⟨title,money⟩
  · have bad : ¬ Qualifies (bank c r) x.cash := fun a => eq (sourceAddress pair a q)
    have same : moved c (ys ++ [x]) r = moved c ys r := by
      simp [moved,amount,sum_append,sumBy,credit,direct_iff,bad]
    rw [same]
    exact h r

theorem forward_iff {c k ms xs t x ps s} (h : Facts c k ms xs t)
    (rt : x.route = .forward ps) (receipt : x.received = true) (time : x.cash.time.through t = true)
    (ord : Trace.Admissible ((seen (xs ++ [x]) t).map Row.cash))
    (q : Qualifies (bank c s) x.cash) :
    Facts c k ms (xs ++ [x]) t ↔
    Direct.distinct ps = true ∧ sumBy Prod.snd ps = x.cash.what.units ∧
    Funded c s (actual xs t) x ps ∧ x.cash.what.units ≤ limit c k (actual xs t) s := by
  let ys := actual xs t
  have eq : actual (xs ++ [x]) t = ys ++ [x] := by
    simp [ys,actual,filter_append,List.filter,receipt,time]
  have sorted := actual_ordered ord
  rw [eq] at sorted
  have first := (Direct.uniqueCut ys [] x sorted).1
  have pre : before (ys ++ [x]) x = ys := prefix_eq sorted (post:=[]) rfl
  constructor
  · intro good
    have m : x ∈ actual (xs ++ [x]) t := by rw [eq]; exact Joint.append.mpr (.inr (List.mem_cons_self ..))
    obtain ⟨l,u,d,n,g⟩ := payment good m q
    rw [rt] at u
    cases u
    rw [eq] at g
    have cap := (payment_iff ..).mpr g
    simp only [checkPayment,pre,Bool.and_eq_true,decide_eq_true_eq] at cap
    refine ⟨d,n,?_,cap.1.2⟩
    intro p pm
    obtain ⟨pos,y,b,e,i,a,w⟩ := g.2.2.2.2 p pm
    have m : y ∈ before (ys ++ [x]) x := List.mem_filter.mpr ⟨b,e⟩
    rw [pre] at m
    rw [sum_append,sumBy,sumBy,Nat.add_zero] at w
    exact ⟨pos,y,m,i,a,w⟩
  · rintro ⟨d,n,fund,cap⟩
    obtain ⟨goal,title,money⟩ :=
      ((limit_iff h.room k s _).mp cap).resolve_left (Nat.ne_of_gt q.2.2.2)
    unfold Facts
    rw [eq]
    refine ⟨h.1,h.2.1,ord,room_next h.1.1 h.room q money title,?_⟩
    intro y m
    rcases Joint.append.mp m with b|b
    · obtain ⟨room,step⟩ := h.2.2.2.2 _ b
      have late : x.cash.time.earlier y.cash.time = false := by
        rw [← Bool.not_eq_true]
        intro e
        have u := Moment.trans (first y b).2 e
        simp [Moment.before_iff] at u
      have same : before (ys ++ [x]) y = before ys y := by
        simp [before,filter_append,List.filter,late]
      rw [same]
      exact ⟨room,extend_step sorted rt fund b step⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at b
      subst y
      rw [pre]
      simp only [Step,rt]
      refine ⟨h.room,(Direct.distinct_iff ..).mp d,n,s,?_⟩
      simp only [Payment,pre]
      refine ⟨q,goal,title,money,?_⟩
      intro p pm
      obtain ⟨pos,y,b,i,a,w⟩ := fund p pm
      exact ⟨pos,y,Joint.append.mpr (.inl b),(first y b).2,i,a,
        by simpa only [sum_append,sumBy,Nat.add_zero] using w⟩
end Dogma.Rank.Tranche
