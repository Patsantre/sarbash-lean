import Dogma.OrderTrancheHistory





set_option autoImplicit false
namespace Dogma.Rank.Tranche
open Direct (Row actual)

inductive Reason where
  | p042l004c000_2 (version : Order.Text) (k : Nat) (receipts : List Row)
  deriving DecidableEq, Repr

structure Passage where
  claim : Bond
  reason : Reason
  deriving DecidableEq, Repr

def evidence (c : Pact) (ys : List Row) (s : Side) :=
  ys.filter fun x => (bank c s).direct x.cash

def succession (c : Pact) (k : Nat) (ys : List Row) (s : Side) (n : Nat) : Option Passage :=
  if n = 0 then none else
  some ⟨{loan c s with creditor := (loan c (other s)).creditor, units := n, source := c.serial, basis := .statute},
    .p042l004c000_2 (Order.version c) k (evidence c ys s)⟩

def Issued (c : Pact) (k : Nat) (ys : List Row) (s : Side) (n : Nat) :
    Option Passage → Prop
  | none => n = 0
  | some p => 0 < n ∧
    p.claim = {loan c s with creditor := (loan c (other s)).creditor, units := n,
                             source := c.serial, basis := .statute} ∧
    p.reason = .p042l004c000_2 (Order.version c) k (evidence c ys s)

theorem issued_iff (c k ys s n p) : p = succession c k ys s n ↔ Issued c k ys s n p := by
  cases p with
  | none => by_cases h : n = 0 <;> simp [Issued,succession,h]
  | some p =>
    cases p
    by_cases h : n = 0
    · simp [Issued,succession,h]
    · simp [Issued,succession,h,Nat.pos_of_ne_zero h]

structure Column where
  direct : Nat
  plan : Nat
  net : Nat
  duty : Bond
  transferable : Nat
  original : Bond
  received : Nat
  transfer : Option Passage
  deriving DecidableEq, Repr

def column (c : Pact) (k : Nat) (ys : List Row) (s : Side) : Column :=
  ⟨paid c ys s,target c.terms k (total c ys) s,held c ys s,
    {bank c s with units := gap c k ys s},limit c k ys s,
    {loan c s with units := left c ys s},moved c ys s,
    succession c k ys s (moved c ys s)⟩

structure Report where
  high : Column
  low : Column
  deriving DecidableEq, Repr

def Report.side (z : Report) : Side → Column
  | .high => z.high
  | .low => z.low

def report (c : Pact) (k : Nat) (ys : List Row) : Report :=
  ⟨column c k ys .high,column c k ys .low⟩

theorem side_eq (c k ys s) : (report c k ys).side s = column c k ys s := by
  cases s <;> rfl



def Accounts (c : Pact) (k : Nat) (ys : List Row) (s : Side) (v : Column) :=
  v.direct = paid c ys s ∧ v.received = moved c ys s ∧
  v.net + moved c ys (other s) = v.direct + v.received ∧
  (∃ d, d + v.net = max v.net v.plan ∧ v.duty = {bank c s with units := d}) ∧
  (∃ a, a + v.direct + v.received = (loan c s).units ∧
    v.original = {loan c s with units := a}) ∧
  v.transferable = min v.duty.units (min v.original.units (paid c ys (other s)-v.received)) ∧
  Issued c k ys s v.received v.transfer

def Statement (c : Pact) (k : Nat) (ys : List Row) (z : Report) :=
  Division c.terms k (total c ys) z.high.plan z.low.plan ∧
  Accounts c k ys .high z.high ∧ Accounts c k ys .low z.low

theorem column_iff {c ys} (h : Room c ys) (k s v) :
    column c k ys s = v ↔ target c.terms k (total c ys) s = v.plan ∧ Accounts c k ys s v := by
  obtain ⟨m,r,_⟩ := cash h s
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,m,⟨gap c k ys s,by simp only [column,gap]; omega,rfl⟩,
      ⟨_,r,rfl⟩,rfl,(issued_iff ..).mp rfl⟩
  · rcases v with ⟨d,p,n,w,l,b,u,g⟩
    simp only [Accounts,← issued_iff]
    rintro ⟨rfl,rfl,rfl,net,⟨x,a,rfl⟩,⟨y,i,rfl⟩,rfl,rfl⟩
    have j : n = held c ys s := by omega
    have f : x = gap c k ys s := by unfold gap; omega
    have o : y = left c ys s := by omega
    subst n x y
    rfl

theorem report_iff {c k ms xs t} (h : Facts c k ms xs t) (z) :
    report c k (actual xs t) = z ↔ Statement c k (actual xs t) z := by
  rcases z with ⟨a,b⟩
  simp only [report,Report.mk.injEq,column_iff h.room,Statement,← division_iff h.law]
  exact ⟨fun ⟨⟨p,q⟩,r,u⟩ => ⟨⟨p,r⟩,q,u⟩,fun ⟨⟨p,r⟩,q,u⟩ => ⟨⟨p,q⟩,r,u⟩⟩




def exposed (c : Pact) (k : Nat) (ys : List Row) (s : Side) (n : Nat) :=
  min (left c ys s) (target c.terms k (total c ys+n) s - held c ys s)

def blocks (c : Pact) (k : Nat) (ys : List Row) (a : Item Pursuit) (r : Side) :=
  let b := loan c r
  let s := other r
  let n := min (left c ys r) a.what.keep
  a.deal == b.deal && a.what.underKey == b.key && a.what.initiator == b.creditor &&
    a.what.requestedFrom == b.debtor && decide (exposed c k ys s 0 < exposed c k ys s n)

def Obstructs (c : Pact) (k : Nat) (ys : List Row) (a : Item Pursuit) (r : Side) :=
  let b := loan c r
  let s := other r
  let n := min (left c ys r) a.what.keep
  let goal := target c.terms k (total c ys+n) s
  (a.deal,a.what.underKey) = (b.deal,b.key) ∧ a.what.initiator = b.creditor ∧
  a.what.requestedFrom = b.debtor ∧ gap c k ys s < left c ys s ∧
  held c ys s < goal ∧ target c.terms k (total c ys) s < goal

theorem blocks_iff (c k ys a r) : blocks c k ys a r = true ↔ Obstructs c k ys a r := by
  simp only [blocks,Obstructs,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Prod.mk.injEq,
    exposed,gap,Nat.add_zero,and_assoc]
  iterate 4
    apply and_congr_right
    intro _
  omega

def flag (c : Pact) (k : Nat) (xs : List Row) (t : Moment) : Option (Item Pursuit) → Bool
  | none => false
  | some a => a.time.through t &&
    (blocks c k (actual xs a.time) a .high || blocks c k (actual xs a.time) a .low)

def Prohibited (c : Pact) (k : Nat) (xs : List Row) (t : Moment) (a : Option (Item Pursuit)) :=
  ∃ q, a = some q ∧ q.time.through t = true ∧ ∃ r, Obstructs c k (actual xs q.time) q r

theorem flag_iff (c k xs t a) : flag c k xs t a = true ↔ Prohibited c k xs t a := by
  cases a with
  | none => simp [flag,Prohibited]
  | some a =>
    simp [flag,Prohibited,blocks_iff]
    intro _
    constructor
    · rintro (u|u)
      · exact ⟨.high,u⟩
      · exact ⟨.low,u⟩
    · rintro ⟨(_|_),h⟩
      · exact .inl h
      · exact .inr h

def run (c : Pact) (k : Nat) (ms : Marks) (xs : List Row) (t : Moment)
    (a : Option (Item Pursuit)) : Option (Report × Bool) :=
  if inspect c k ms xs t && Local.clearAction (xs.map Direct.ticket) t a
  then some (report c k (actual xs t), flag c k xs t a)
  else none

def Decision (c : Pact) (k : Nat) (ms : Marks) (xs : List Row) (t : Moment)
    (a : Option (Item Pursuit)) (z : Report) (f : Bool) :=
  Facts c k ms xs t ∧
  (∀ q, a = some q → q.time.through t = true → Local.Apart (xs.map Direct.ticket) t q) ∧
  Statement c k (actual xs t) z ∧ (f = true ↔ Prohibited c k xs t a)

theorem run_iff (c k ms xs t a z f) :
    run c k ms xs t a = some (z,f) ↔ Decision c k ms xs t a z f := by
  simp only [run,Local.guarded,Bool.and_eq_true,inspect_iff,Local.clear_iff,
    Option.some.injEq,Prod.mk.injEq,Decision,and_assoc]
  apply and_congr_right; intro h
  rw [report_iff h]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  rw [← flag_iff,eq_comm,Bool.eq_iff_iff]

theorem refusal_iff (c k ms xs t a) :
    run c k ms xs t a = none ↔ ¬ ∃ z f, Decision c k ms xs t a z f := by
  simp only [← run_iff]
  cases run c k ms xs t a with
  | none => simp
  | some u => cases u; simp

theorem result {c k ms xs t a z f} (h : run c k ms xs t a = some (z,f)) :
    Facts c k ms xs t ∧ z = report c k (actual xs t) ∧
      (f = true ↔ Prohibited c k xs t a) := by
  obtain ⟨v,_,u,e⟩ := (run_iff ..).mp h
  exact ⟨v,((report_iff v z).mpr u).symm,e⟩

theorem independent {c k ms xs t a z f a' z' f'}
    (h : run c k ms xs t a = some (z,f)) (u : run c k ms xs t a' = some (z',f')) :
    z = z' := (result h).2.1.trans (result u).2.1.symm

theorem intermediary (c k ms xs t a p) :
    run c k ms xs t (some {a with what := {a.what with actingThrough := p}}) =
      run c k ms xs t (some a) := rfl

theorem joined (c k ms xs t a) (h : c.debtorAssent = true) : run c k ms xs t a = none := by
  simp [run,inspect,Local.live,h]

theorem knowledge (c k ms xs t a u) :
    run {c with knows := u} k ms xs t a = run c k ms xs t a := by
  have eq : ∀ s, loan {c with knows := u} s = loan c s := by intro s; cases s <;> rfl
  have b : ∀ s, bank {c with knows := u} s = bank c s := by intro s; cases s <;> rfl
  simp only [run,inspect,space,checkRow,checkPayment,source,report,column,succession,
    limit,gap,supply,held,left,total,paid,moved,evidence,b,eq,flag,blocks,exposed]
  rfl

section Consequences
variable {c : Pact} {k : Nat} {ms : Marks} {xs : List Row} {t : Moment}
  {a : Option (Item Pursuit)} {z : Report} {f : Bool}

theorem settlement (h : run c k ms xs t a = some (z,f)) (s : Side) :
    let ys := actual xs t
    let u := z.side s
    let v := z.side (other s)
    Received (loan c s) t (ys.map Row.cash) u.direct ∧
    Received (bank c s) t (ys.map Row.cash) u.received ∧
    u.plan + v.plan = u.direct + v.direct ∧ u.net + v.net = u.plan + v.plan ∧
    u.original.units + u.direct + u.received = (loan c s).units ∧
    u.duty.debtor = (loan c (other s)).creditor ∧ u.duty.creditor = (loan c s).creditor ∧
    u.duty.deal = c.serial ∧ u.duty.units = v.net - v.plan ∧
    (0 < u.duty.units ↔ u.net < u.plan) ∧ (u.duty.units = 0 ∨ v.duty.units = 0) ∧
    (∀ n, n ≤ u.transferable ↔ n = 0 ∨ (u.net+n ≤ u.plan ∧
      u.direct + u.received + n ≤ (loan c s).units ∧ u.received+n ≤ v.direct)) ∧
    (u.transfer = none ↔ u.received = 0) := by
  obtain ⟨g,rfl,_⟩ := result h
  have cut : ∀ x ∈ actual xs t, x.cash.time.through t = true :=
    fun _ m => ((Direct.actual_iff ..).mp m).2.2
  have w : paid c (actual xs t) s + paid c (actual xs t) (other s) = total c (actual xs t) := by
    cases s <;> simp [other,total,Nat.add_comm]
  have d := conserved g.law k (total c (actual xs t)) s
  obtain ⟨_,r,p⟩ := cash g.room s
  obtain ⟨e,b,j,_⟩ := imbalance g.law g.room k s
  dsimp only
  rw [side_eq,side_eq]
  refine ⟨(physical cut ..).mp rfl,(physical cut ..).mp rfl,d.trans w.symm,p.trans d.symm,
    r,rfl,rfl,rfl,e,j,b,limit_iff g.room k s,?_⟩
  simp only [column,succession]
  split <;> simp [*]

theorem passage_iff (h : run c k ms xs t a = some (z,f)) (s : Side) (p : Passage) :
    let ys := actual xs t
    (z.side s).transfer = some p ↔
    ∃ n, 0 < n ∧ Received (bank c s) t (ys.map Row.cash) n ∧
    p.claim.debtor = c.junior.debtor ∧
    p.claim = {loan c s with creditor := (loan c (other s)).creditor, units := n,
                              source := c.serial, basis := .statute} ∧
    p.reason = .p042l004c000_2 (Order.version c) k (evidence c ys s) := by
  obtain ⟨g,rfl,_⟩ := result h
  have cut : ∀ x ∈ actual xs t, x.cash.time.through t = true :=
    fun _ m => ((Direct.actual_iff ..).mp m).2.2
  dsimp only
  rw [side_eq]
  simp only [column,succession,moved,← physical cut]
  constructor
  · split
    · intro bad; cases bad
    · next nz =>
      rintro e
      cases e
      exact ⟨_,Nat.pos_of_ne_zero nz,rfl,debtor g.1.1 s,rfl,rfl⟩
  · rcases p with ⟨v,r⟩
    rintro ⟨n,pos,rfl,_,rfl,rfl⟩
    rw [if_neg (Nat.ne_of_gt pos)]

theorem evidence_iff (h : run c k ms xs t a = some (z,f)) (s : Side) (x : Row) :
    let ys := actual xs t
    x ∈ evidence c ys s ↔
    x ∈ xs ∧ x.received = true ∧ x.cash.time.through t = true ∧
      ∃ ps, x.route = .forward ps ∧ Direct.distinct ps = true ∧
        Direct.sumBy Prod.snd ps = x.cash.what.units ∧ Payment c k ys x ps s := by
  simp only [evidence,List.mem_filter,direct_iff]
  constructor
  · rintro ⟨m,q⟩
    obtain ⟨u,v,w⟩ := (Direct.actual_iff ..).mp m
    exact ⟨u,v,w,payment (result h).1 m q⟩
  · rintro ⟨u,v,w,_,_,_,_,p⟩
    exact ⟨(Direct.actual_iff ..).mpr ⟨u,v,w⟩,p.1⟩

end Consequences

theorem actual_append (xs ys t) : actual (xs ++ ys) t = actual xs t ++ actual ys t := by
  simp only [actual,filter_append]

private theorem unchanged {ys : List Row} {t : Moment}
    (later : ∀ y ∈ ys, t.earlier y.cash.time = true) (xs : List Row) {u : Moment}
    (now : u.through t = true) :
    actual (xs ++ ys) u = actual xs u ∧ seen (xs ++ ys) u = seen xs u := by
  have nil (zs : List Row) (h : ∀ y ∈ zs, t.earlier y.cash.time = true) :
      seen zs u = [] := by
    induction zs with
    | nil => rfl
    | cons y zs ih =>
      have n := h y (List.mem_cons_self ..)
      have q : y.cash.time.through u = false := by
        rw [← Bool.not_eq_true,Moment.through_iff]
        rw [Moment.before_iff] at n
        rw [Moment.through_iff] at now
        omega
      unfold seen at *
      simp only [List.filter,q,ih (fun z m => h z (List.mem_cons_of_mem _ m))]
  have b : actual ys u = [] :=
    nil _ (fun y m => later y (List.mem_filter.mp m).1)
  rw [actual_append,b,List.append_nil]
  exact ⟨rfl,by unfold seen; rw [filter_append,show ys.filter _ = _ from nil ys later,List.append_nil]⟩

theorem future (c k ms xs ys t a) (later : ∀ y ∈ ys, Moment.earlier t y.cash.time = true) :
    run c k ms (xs ++ ys) t a = run c k ms xs t a := by
  obtain ⟨e,d⟩ := unchanged later xs (u:=t) (by simp [Moment.through])
  have ticket (zs : List Row) :
      Series.visible (zs.map Direct.ticket) t = (seen zs t).map Direct.ticket := by
    induction zs with
    | nil => rfl
    | cons x zs ih =>
      unfold seen Series.visible at *
      cases g : x.cash.time.through t <;>
        simp only [List.map_cons,List.filter,show (Direct.ticket x).cash = x.cash from rfl,g,ih]
  have sep : Local.clearAction ((xs ++ ys).map Direct.ticket) t a =
      Local.clearAction (xs.map Direct.ticket) t a := by
    apply Bool.eq_iff_iff.mpr
    simp only [Local.clear_iff,Local.Apart,ticket,d]
  have q : flag c k (xs ++ ys) t a = flag c k xs t a := by
    cases a with
    | none => rfl
    | some x =>
      cases g : x.time.through t with
      | false => simp [flag,g]
      | true => simp only [flag,(unchanged later xs g).1]
  simp only [run,inspect,sep,e,d,q]





def fractional : Split → Bool
  | .fraction .. => true
  | _ => false

theorem fractional_iff (s) : fractional s = true ↔ ∃ a b, s = .fraction a b := by
  cases s <;> simp [fractional]

def firstOK (c : Pact) (ms : Direct.Marks) (m : Nat) (pre : List (Item Delivery))
    (e : Quality.Event) (post : List (Item Delivery)) :=
  let ss := Direct.signatures (.first m) ms
  c.debtorAssent && Local.approve c ss && Order.signed ss c.junior.debtor (Order.version c) &&
  fractional c.terms && Foreign.money c.junior.object && decide (0 < m ∧ m ≤ c.senior.units) &&
  Trace.ordered (pre ++ e.act::post) && pre.all c.senior.direct &&
  decide (volume c.senior e.act.time pre ≤ c.senior.units) &&
  volume c.junior e.act.time pre == 0 &&
  e.received && c.junior.direct e.act && decide (e.act.what.units ≤ c.junior.units)

def FirstFacts (c : Pact) (ms : Direct.Marks) (m : Nat) (pre : List (Item Delivery))
    (e : Quality.Event) (post : List (Item Delivery)) :=
  c.debtorAssent = true ∧ Direct.Signed c (.first m) ms ∧
  ((c.junior.debtor,Order.version c),Direct.Clause.first m) ∈ ms ∧
  (∃ a b, c.terms = .fraction a b) ∧ (∃ u, c.junior.object = .money u) ∧
  0 < m ∧ m ≤ c.senior.units ∧ Trace.Admissible (pre ++ e.act::post) ∧
  (∀ x ∈ pre, Qualifies c.senior x) ∧
  (∃ n, Received c.senior e.act.time pre n ∧ n ≤ c.senior.units) ∧
  Received c.junior e.act.time pre 0 ∧ e.received = true ∧ Qualifies c.junior e.act ∧
  e.act.what.units ≤ c.junior.units

theorem firstOK_iff (c ms m pre e post) :
    firstOK c ms m pre e post = true ↔ FirstFacts c ms m pre e post := by
  simp [firstOK,FirstFacts,Direct.signed_iff,Order.signed_iff,Direct.signature_iff,
    fractional_iff,Foreign.money_iff,Trace.ordered_iff,List.all_eq_true,direct_iff,← received_iff,and_assoc]

def first (c : Pact) (ms : Direct.Marks) (m : Nat) (due : Moment) (rules : List Standard.Rule)
    (v : Standard.Reading) (pre : List (Item Delivery)) (e : Quality.Event)
    (post : List (Item Delivery)) : Option (Bool × Quality.Report) :=
  if firstOK c ms m pre e post then
    some (decide (m ≤ volume c.senior e.act.time pre),Quality.inspect v ⟨c.junior,due,rules⟩ e)
  else none

theorem first_iff (c ms m due rules v pre e post f r) :
    first c ms m due rules v pre e post = some (f,r) ↔
    FirstFacts c ms m pre e post ∧
    (f = true ↔ ∃ n, Received c.senior e.act.time pre n ∧ m ≤ n) ∧
    r = Quality.inspect v ⟨c.junior,due,rules⟩ e := by
  simp only [first,Local.guarded,firstOK_iff,Option.some.injEq,Prod.mk.injEq]
  apply and_congr_right; intro _
  rw [eq_comm (a := decide _),Bool.eq_iff_iff,eq_comm (a := r)]
  simp [← received_iff]

theorem first_full (c ms m due rules v pre e post) :
    (∃ r, first c ms m due rules v pre e post = some (true,r) ∧ r.finished = true) ↔
    FirstFacts c ms m pre e post ∧ (∃ n, Received c.senior e.act.time pre n ∧ m ≤ n) ∧
      Quality.Exact v ⟨c.junior,due,rules⟩ e ∧ e.received = true := by
  simp [first_iff,Quality.complete_iff,and_assoc]

theorem first_short {c ms m due rules v pre e post f r}
    (h : first c ms m due rules v pre e post = some (f,r)) :
    f = false ↔ volume c.senior e.act.time pre < m := by
  have u := ((first_iff ..).mp h).2.1
  rw [← Bool.not_eq_true,u]
  simp [← received_iff]

theorem first_bound {c ms m due rules v pre e post f r}
    (h : first c ms m due rules v pre e post = some (f,r)) :
    Local.bound c c.junior.debtor = true ∧
    ∀ k notes xs t a, run c k notes xs t a = none := by
  obtain ⟨⟨member,sign,_⟩,_⟩ := (first_iff ..).mp h
  exact ⟨(Local.debtor_iff ..).mpr ⟨sign.1,member⟩,fun _ _ _ _ _ => joined _ _ _ _ _ _ member⟩





theorem overlap {c ms notes xs t a z f u g}
    (old : Direct.run (Direct.legacy .account) c notes xs t a = some (u,g))
    (now : run c 0 ms xs t a = some (z,f))
    (noHigh : paid c (actual xs t) .high = 0)
    (noBack : moved c (actual xs t) .low = 0) :
    z.high.plan = u.gross ∧ z.high.duty.units = u.allocation.ledger.toForward ∧
    z.high.received = u.allocation.ledger.titleMoved ∧
    z.high.original.units = u.allocation.ledger.seniorOpen ∧
    z.low.original.units = u.allocation.ledger.juniorOpen ∧
    z.high.transferable = u.allocation.transferable := by
  have p := Direct.run_result old
  obtain ⟨_,j,m,_⟩ := Direct.volumes p
  have cut : ∀ x ∈ actual xs t, x.cash.time.through t = true :=
    fun _ w => ((Direct.actual_iff ..).mp w).2.2
  have j' : paid c (actual xs t) .low = Direct.sumBy Direct.junior (actual xs t) :=
    (physical cut ..).mpr j
  have m' : moved c (actual xs t) .high = u.allocation.ledger.titleMoved :=
    (physical cut ..).mpr m
  obtain ⟨_,_,_,q,bal,lim,_⟩ := (Direct.result_iff ..).mp p
  have hi : Direct.sumBy Direct.senior (actual xs t) = 0 := by
    have w := (Direct.volumes p).1
    have d := ((Direct.result_iff ..).mp p).2.1
    rw [d] at w
    exact ((physical cut ..).mpr w).symm.trans noHigh
  have qq : u.gross = c.terms.owed (Direct.sumBy Direct.junior (actual xs t)) := q
  have high : z.high = column c 0 (actual xs t) .high := by rw [(result now).2.1]; rfl
  have low : z.low = column c 0 (actual xs t) .low := by rw [(result now).2.1]; rfl
  simp only [high,low,column,target,firstPart,total,held,gap,limit,supply,left,other,
    noHigh,noBack,m',j',Nat.zero_add,Nat.sub_zero,Nat.zero_min]
  change Balanced _ _ _ (c.terms.owed _) _ _ at bal
  obtain ⟨l,r,d,y,v⟩ := bal
  rw [hi] at y
  change u.allocation.ledger.seniorOpen + _ = c.senior.units - 0 at y
  simp only [loan]
  refine ⟨qq.symm,by omega,trivial,by omega,by omega,?_⟩
  rw [Nat.min_comm, Nat.min_assoc, Nat.min_eq_right (Nat.sub_le_sub_right l _),lim]
  congr 1 <;> omega



theorem next_iff {c k ms xs t z a f x ps s} (h : run c k ms xs t a = some (z,f))
    (rt : x.route = .forward ps) (receipt : x.received = true) (time : x.cash.time.through t = true)
    (ord : Trace.Admissible ((seen (xs ++ [x]) t).map Row.cash))
    (q : Qualifies (bank c s) x.cash) :
    (∃ v, run c k ms (xs ++ [x]) t none = some (v,false)) ↔
    Direct.distinct ps = true ∧ Direct.sumBy Prod.snd ps = x.cash.what.units ∧
      Funded c s (actual xs t) x ps ∧ x.cash.what.units ≤ (z.side s).transferable := by
  obtain ⟨g,rfl,_⟩ := result h
  rw [side_eq]
  change _ ↔ _ ∧ _ ∧ _ ∧ _ ≤ limit c k (actual xs t) s
  rw [← forward_iff g rt receipt time ord q]
  simp [run,Local.clearAction,flag,inspect_iff]




theorem laterDirect {c k ms xs ys t u a b z f w g} (h : run c k ms xs t a = some (z,f))
    (next : run c k ms (xs ++ ys) u b = some (w,g))
    (same : actual xs u = actual xs t)
    (only : ∀ x ∈ actual ys u, ∃ r, Qualifies (loan c r) x.cash) (s) :
    (w.side s).received = (z.side s).received ∧
    (w.side s).transfer = (z.side s).transfer ∧
    (z.side s).plan ≤ (w.side s).plan ∧
    (w.side s).plan ≤ (z.side s).plan + total c (actual ys u) := by
  obtain ⟨ok,rfl,_⟩ := result h
  obtain ⟨_,rfl,_⟩ := result next
  have ext (l : List Row) (p : ∀ x ∈ l, ∃ r, Qualifies (loan c r) x.cash) :
      moved c l s = 0 ∧ evidence c l s = [] := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨r,addr⟩ := p x (List.mem_cons_self ..)
      have no : (bank c s).direct x.cash = false := by
        rw [← Bool.not_eq_true,direct_iff]
        exact fun e => separate ok.1.1 e addr
      obtain ⟨m,q⟩ := ih (fun y j => p y (List.mem_cons_of_mem _ j))
      unfold moved amount at m
      unfold evidence at q
      simp [moved,amount,Direct.sumBy,credit,no,m,evidence,List.filter,q]
  obtain ⟨zero,nil⟩ := ext _ only
  have add (l r) : total c (l ++ r) = total c l + total c r := by
    simp only [total,paid,amount_append]
    omega
  have keep : moved c (actual xs t ++ actual ys u) s = moved c (actual xs t) s := by
    unfold moved at zero ⊢
    rw [amount_append,zero,Nat.add_zero]
  have basis : evidence c (actual xs t ++ actual ys u) s = evidence c (actual xs t) s := by
    unfold evidence at nil ⊢
    rw [filter_append,nil,List.append_nil]
  rw [side_eq,side_eq,actual_append,same]
  simp only [column,succession,keep,basis,add,true_and]
  exact growth ok.law k _ _ s




def proposal (c : Pact) (k n currency : Nat) : Order.Pool.Proposal :=
  ⟨c.serial,c.junior.debtor,currency,n,
    [(c.senior,target c.terms k n .high),(c.junior,target c.terms k n .low)],false⟩

theorem pool_iff {c k ms xs t currency} (h : Facts c k ms xs t)
    (unit : c.junior.object = .money currency) (ss) :
    let n := total c (actual xs t)
    let p := proposal c k n currency
    Order.Pool.accepted p ss = true ↔
    0 < n ∧ target c.terms k n .high ≤ c.senior.units ∧
    target c.terms k n .low ≤ c.junior.units ∧
    (c.senior.creditor,p) ∈ ss ∧ (c.junior.creditor,p) ∈ ss := by
  obtain ⟨pair,_,_,j,l⟩ := h.2.1
  obtain ⟨_,_,_,_,_,a,b,_,_,_,e⟩ := h.1.1
  have v := conserved h.law k (total c (actual xs t)) .high
  simp only [other] at v
  dsimp only
  rw [Local.pool_iff c (proposal c k (total c (actual xs t)) currency) ss pair rfl rfl]
  have money : c.senior.object = .money currency := e.symm.trans unit
  simp [Order.Pool.budget,proposal,Order.Pool.claims,Order.Pool.exact,Order.Pool.SplitOf,
    a,b,money,unit,j,l,and_assoc]
  intro _
  exact ⟨fun ⟨_,x,_,y,_,sig⟩ => ⟨x,y,sig⟩,fun ⟨x,y,sig⟩ => ⟨by omega,x,by omega,y,by omega,sig⟩⟩




theorem prohibited_iff {c k ms xs t a z f} (h : run c k ms xs t (some a) = some (z,f))
    (r : Side) (byWhom : a.what.initiator = (loan c r).creditor) :
    f = true ↔ a.time.through t = true ∧ Obstructs c k (actual xs a.time) a r := by
  obtain ⟨ok,_,flagged⟩ := result h
  rw [flagged]
  constructor
  · rintro ⟨q,e,now,s,v⟩
    cases e
    have eq := v.2.1.symm.trans byWhom
    have unique : s = r := by
      cases s <;> cases r <;> first | rfl | exact False.elim (ok.1.1.2.2.1 eq) |
        exact False.elim (ok.1.1.2.2.1 eq.symm)
    subst s
    exact ⟨now,v⟩
  · exact fun ⟨now,v⟩ => ⟨a,rfl,now,r,v⟩

end Dogma.Rank.Tranche
