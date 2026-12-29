import Dogma.InterestReceiptsExchange

set_option autoImplicit false
namespace Dogma.Cession.Exchange.Bank.Receipts

def rows (b : Book) (ns : List Need) := ns.map fun n => (line b n).item

theorem distinct_rows {b f ns q} (a : Additional b f ns q) :
    Many.Distinct ((rows b ns).map Return.Cost.id) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,orderedLoan,_⟩ := a.2.1
  have ordered : Trace.Admissible (receipts b f) := Trace.ordered_subset orderedLoan _
  rw [← a.2.2.2.1] at ordered
  have uniq (es : Entries) (h : Trace.Admissible es) : Many.Distinct (es.map Item.uid) := by
    induction h with
    | nil => exact .nil
    | cons e es _ sep ih =>
      refine .cons (fun i => ?_) ih
      obtain ⟨p,j,eq⟩ := List.mem_map.mp i
      exact (sep p j).1 eq.symm
  simpa only [rows,List.map_map,Function.comp_def,line,cost,event] using uniq _ ordered

theorem row_facts {b n} (h : Checked b n) :
    denomination b.x = some n.account.currency ∧ attached b.x b.ps (line b n) = true ∧
    b.x.m.date.day ≤ (event n).time.day ∧ (event n).time.day ≤ n.account.known.day ∧
    (event n).time.day ≤ b.t.day ∧ n.account.known.day ≤ b.seen.day := by
  obtain ⟨⟨p,m⟩,_⟩ := h
  obtain ⟨_,_,_,currency,_,_,_,_,_,_,_,_,i,j,k,t,s,r,ids,_⟩ := (money_iff ..).mp m
  have dates : b.x.m.date.day ≤ (event n).time.day ∧ (event n).time.day ≤ n.account.known.day ∧
      (event n).time.day ≤ b.t.day ∧ n.account.known.day ≤ b.seen.day := by
    unfold event
    simp only [Moment.through_iff,Moment.before_iff] at i j k t s r
    omega
  refine ⟨currency,?_,dates⟩
  simp only [Bank.ids,List.cons_append,List.nil_append] at ids
  cases ids with
  | cons a tail =>
    cases tail with
    | cons _ tail =>
      cases tail with
      | cons c _ =>
        have neq : n.account.receipt.uid ≠ b.x.m.id := by
          intro e
          exact a (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl e.symm))))
        have fresh (p) (i : p ∈ b.ps) : p.uid ≠ n.account.receipt.uid := by
          intro e
          exact c (Joint.append.mpr (.inr (List.mem_map.mpr ⟨p,i,e⟩)))
        simp [attached,line,cost,currency,neq,List.all_eq_true]
        exact fresh

theorem ready {b f ns q} (a : Additional b f ns q) (pr : Prior b ns) :
    (denomination b.x).isSome = true ∧ cash b.x = true ∧
    bundle b.x b.ps (ns.map (line b)) = true := by
  have dd := distinct_rows a
  have nonempty := a.2.2.1
  have den : (denomination b.x).isSome = true := by
    cases ns with
    | nil => contradiction
    | cons n ns =>
      rw [(row_facts (pr.2.2.2 n (by simp))).1]; rfl
  refine ⟨den,?_,?_⟩
  · cases k : b.x.offer <;> simp [cash,denomination,k] at den ⊢
  · have d : Many.Distinct ((ns.map (line b)).map fun x => x.item.id) := by
      simpa only [rows,List.map_map,Function.comp_def] using dd
    simp only [bundle,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true]
    refine ⟨⟨den,d⟩,?_⟩
    intro e i
    obtain ⟨n,j,rfl⟩ := List.mem_map.mp i
    exact (row_facts (pr.2.2.2 n j)).2.1

def risk (b : Book) : Return.Risk := ⟨b.x.m,.foundational b.u.ground,[],true,true⟩

theorem grounds {b : Book} (h : answer b.x b.u b.seen = .yes) (day : Nat)
    (after : b.x.m.date.day ≤ day) :
    Return.basis b.x.m (risk b) day b.seen.day [found b.x b.u] = [.foundational b.u.ground] := by
  obtain ⟨_,_,i,j,_⟩ := (failure_iff ..).mp h
  simp only [Moment.through_iff] at i j
  have a : b.x.m.date.day ≤ b.u.known.day := by omega
  have c : b.u.known.day ≤ b.seen.day := by omega
  simp [Return.basis,risk,found,Warranty.defects,Warranty.reaches,Warranty.inTime,
    Warranty.matched,Warranty.shift,after,a,c]

def Reviewed (b : Book) (ns : List Need) :=
  answer b.x b.u b.seen = .yes ∧ ∀ n ∈ ns, Checked b n

theorem all_rows {b ns} (pr : Reviewed b ns) :
    (rows b ns).filter (Return.eligible b.x.m [.foundational b.u.ground] b.t.day b.seen.day)
      = rows b ns ∧
    (∀ x ∈ rows b ns,
       x.cause ∈ Return.basis b.x.m (risk b) x.incurred b.seen.day [found b.x b.u]) ∧
    ((∀ x ∈ rows b ns, b.x.m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧
       x.included ≤ x.expense - x.anyway) ↔
      ∀ n ∈ ns, n.included + n.anyway ≤ (event n).what.units) := by
  have time (n) (i : n ∈ ns) := (row_facts (pr.2 n i)).2.2
  have keep : (rows b ns).filter (Return.eligible b.x.m [.foundational b.u.ground]
      b.t.day b.seen.day) = rows b ns := by
    clear pr
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      obtain ⟨_,_,p,s⟩ := time n (by simp)
      have yes : Return.eligible b.x.m [.foundational b.u.ground] b.t.day b.seen.day
          (line b n).item = true := by
        unfold event at p
        simp [Return.eligible,line,cost,p,s]
      specialize ih (fun v i => time v (List.mem_cons.mpr (.inr i)))
      simp only [rows,List.map_cons,List.filter,yes,if_true] at ih ⊢
      rw [ih]
  have cause (x) (i : x ∈ rows b ns) :
      x.cause ∈ Return.basis b.x.m (risk b) x.incurred b.seen.day [found b.x b.u] := by
    obtain ⟨n,j,rfl⟩ := List.mem_map.mp i
    rw [grounds pr.1 (line b n).item.incurred (time n j).1]
    exact .head _
  rw [and_iff_right keep,and_iff_right cause]
  constructor
  · intro h n i
    have v := (h (line b n).item (List.mem_map.mpr ⟨n,i,rfl⟩)).2.2
    change n.included ≤ (event n).what.units - n.anyway at v
    have w := (pr.2 n i).2.2.2.2.2.2.2
    omega
  · intro h x i
    obtain ⟨n,j,rfl⟩ := List.mem_map.mp i
    exact ⟨(time n j).1,(time n j).2.1,Nat.le_sub_of_add_le (h n j)⟩

def outlay (ns : List Need) := Return.sum (fun n => (event n).what.units) ns

theorem totals {b ns} (pr : Reviewed b ns) :
    Return.sum Return.Cost.included (rows b ns) = Return.sum Need.included ns ∧
    Return.sum (fun c => c.expense - c.anyway) (rows b ns) + Return.sum Need.anyway ns =
      outlay ns := by
  induction ns with
  | nil => exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    have bound := (pr.2 n (by simp)).2.2.2.2.2.2.2
    specialize ih ⟨pr.1,fun v i => pr.2 v (List.mem_cons.mpr (.inr i))⟩
    simp only [rows,line,cost,event,outlay,List.map_cons,Return.sum] at ih bound ⊢
    constructor <;> omega

def Accounting (b : Book) (ns : List Need) (r d : Nat) :=
  (∀ n ∈ ns, n.included + n.anyway ≤ (event n).what.units) ∧
  Return.sum Need.included ns ≤ r ∧ r = paid b.x b.t b.ps ∧
  d + Return.sum Need.included ns + Return.sum Need.anyway ns = outlay ns

theorem request_iff {b ns} (pr : Reviewed b ns) (ok : valid b.x b.t b.ps = true)
    (time : b.t.through b.seen = true) (dd : Many.Distinct ((rows b ns).map Return.Cost.id))
    (v r d) :
    request b.x b.u v b.t b.seen b.ps (rows b ns) = .due r d ↔
      v = .list ∧ Accounting b ns r d := by
  obtain ⟨date,_,positive,_⟩ := (formed_iff ..).mp ((Bool.and_eq_true ..).mp ok).1
  simp only [Moment.through_iff] at date time
  have start : b.x.m.date.day ≤ b.t.day := by omega
  have stop : b.t.day ≤ b.seen.day := by omega
  obtain ⟨keep,cause,amounts⟩ := all_rows pr
  obtain ⟨included,net⟩ := totals pr
  have mode : Return.entitled v [.foundational b.u.ground] = true ↔ v = .list := by
    cases v <;> simp [Return.entitled,Return.applies]
  change Return.claim b.x.m (risk b) v .entire (paid b.x b.t b.ps) b.x.right.b.units
    b.x.right.b.units b.t.day b.seen.day [found b.x b.u] (rows b ns) = _ ↔ _
  refine (Return.due_iff ..).trans ?_
  rw [grounds pr.1 _ start,keep,mode,amounts,included]
  have eq : d + Return.sum Need.included ns =
      Return.sum (fun c => c.expense - c.anyway) (rows b ns) ↔
      d + Return.sum Need.included ns + Return.sum Need.anyway ns = outlay ns := by omega
  rw [eq]
  simp only [risk,dd,start,stop,positive,cause,Return.Value,Accounting,List.mem_cons,
    true_or,true_and,Nat.le_refl]
  exact ⟨fun ⟨i,_,j,k,m,l⟩ => ⟨i,k,m,j,l⟩,fun ⟨i,k,m,j,l⟩ => ⟨i,cause,j,k,m,l⟩⟩

theorem audit_iff {b ns} (pr : Reviewed b ns)
    (bun : bundle b.x b.ps (ns.map (line b)) = true) (sale : cash b.x = true)
    (dd : Many.Distinct ((rows b ns).map Return.Cost.id)) (v r d) :
    (auditCosts b.x b.u v b.t b.seen b.ps (ns.map (line b))).map Report.title =
      some (.invalid (.due r d)) ↔
    valid b.x b.t b.ps = true ∧ b.t.through b.seen = true ∧
    v = .list ∧ Accounting b ns r d := by
  have eq : (ns.map (line b)).map Expense.item = rows b ns := by
    simp only [rows,List.map_map,Function.comp_def]
  rw [auditCosts,if_pos bun,eq]
  constructor
  · intro h
    obtain ⟨l,k,w⟩ := Option.map_eq_some.mp h
    obtain ⟨ok,t,_⟩ := (report_iff ..).mp k
    exact ⟨ok,t,(request_iff pr ok t dd ..).mp (((invalid_iff _ _ _ _ _ _ _ _ _ k).mp w).2.2)⟩
  · rintro ⟨ok,t,w⟩
    have k := (report_iff b.x b.u v b.t b.seen b.ps (rows b ns) _).mpr ⟨ok,t,rfl⟩
    rw [k]
    exact congrArg some ((invalid_iff _ _ _ _ _ _ _ _ _ k).mpr
      ⟨pr.1,sale,(request_iff pr ok t dd ..).mpr w⟩)

def Facts (b : Book) (f : Finance) (ns : List Need) :=
  (∃ q, Additional b f ns q) ∧ Prior b ns ∧
  valid b.x b.t b.ps = true ∧ b.t.through b.seen = true

theorem due_iff (b f ns v r d) :
    (assess b f ns v).map Report.title = some (.invalid (.due r d)) ↔
    Facts b f ns ∧ v = .list ∧ Accounting b ns r d := by
  constructor
  · intro h
    obtain ⟨l,ok,w⟩ := Option.map_eq_some.mp h
    obtain ⟨⟨q,a⟩,pr,k⟩ := (assess_iff ..).mp ok
    obtain ⟨_,sale,bun⟩ := ready a pr
    obtain ⟨val,t,fig⟩ := (audit_iff pr.2.2 bun sale (distinct_rows a) v r d).mp
      (by rw [k]; exact congrArg some w)
    exact ⟨⟨⟨q,a⟩,pr,val,t⟩,fig⟩
  · rintro ⟨⟨⟨q,a⟩,pr,val,t⟩,fig⟩
    obtain ⟨_,sale,bun⟩ := ready a pr
    obtain ⟨l,k,w⟩ := Option.map_eq_some.mp
      ((audit_iff pr.2.2 bun sale (distinct_rows a) v r d).mpr ⟨val,t,fig⟩)
    rw [(assess_iff ..).mpr ⟨⟨q,a⟩,pr,k⟩]
    exact congrArg some w

theorem demand_iff (b f ns v who against r d) :
    demand b f ns v = some ⟨who,against,.invalid (.due r d)⟩ ↔
    who = b.x.m.next ∧ against = b.x.m.old ∧ Facts b f ns ∧
    v = .list ∧ Accounting b ns r d := by
  rw [← due_iff]
  cases k : assess b f ns v <;> simp [demand,k,addressed,eq_comm]



theorem base_iff {b : Book} (sale : (denomination b.x).isSome = true)
    (ground : answer b.x b.u b.seen = .yes) (v r d) :
    (base b v).map Report.title = some (.invalid (.due r d)) ↔
    priceSafe b = true ∧ valid b.x b.t b.ps = true ∧ b.t.through b.seen = true ∧
    v = .list ∧ r = paid b.x b.t b.ps ∧ d = 0 := by
  have nil : Reviewed b [] := ⟨ground,by simp⟩
  have bun : bundle b.x b.ps ([].map (line b)) = true := by
    simp [bundle,sale,Many.distinct]
  have moneySale : cash b.x = true := by
    cases k : b.x.offer <;> simp [cash,denomination,k] at sale ⊢
  by_cases good : priceSafe b = true
  · rw [base,if_pos good]
    exact (audit_iff nil bun moneySale .nil v r d).trans
      (by simp [Accounting,Return.sum,outlay,good])
  · simp [base,good]

theorem preserve {b f ns} (h : Facts b f ns) :
    (base b .list).map Report.title = some (.invalid (.due (paid b.x b.t b.ps) 0)) := by
  obtain ⟨⟨q,a⟩,pr,val,t⟩ := h
  exact (base_iff (ready a pr).1 pr.2.2.1 ..).mpr ⟨price_safe a pr,val,t,rfl,rfl,rfl⟩

theorem outlay_eq {b f ns q} (a : Additional b f ns q) :
    outlay ns = gross b f := by
  unfold gross
  rw [← a.2.2.2.1]
  clear a
  induction ns with
  | nil => rfl
  | cons n ns ih => exact congrArg (Nat.add (event n).what.units) ih


theorem statement_iff {b f ns} (h : Facts b f ns) (v r d) :
    (assess b f ns v).map Report.title = some (.invalid (.due r d)) ↔
    v = .list ∧ (∀ n ∈ ns, n.included + n.anyway ≤ (event n).what.units) ∧
    Return.sum Need.included ns ≤ r ∧ r = paid b.x b.t b.ps ∧
    d + Return.sum Need.included ns + Return.sum Need.anyway ns = gross b f := by
  obtain ⟨q,a⟩ := h.1
  rw [due_iff,and_iff_right h,Accounting,outlay_eq a]

theorem address {b f ns q n} (a : Additional b f ns q) (pr : Prior b ns) (i : n ∈ ns) :
    (event n).what.giver = b.x.m.next ∧ (event n).what.recipient = f.bank ∧
    f.loan.issue.what.giver = f.bank ∧ f.loan.issue.what.recipient = b.x.m.next ∧
    f.terms.bond.direct (event n) = false ∧ Qualifies q.charge (event n) := by
  obtain ⟨p,m⟩ := (pr.2.2.2 n i).1
  obtain ⟨_,payer,toBank,borrower⟩ := notPrincipal m
  obtain ⟨loan,_,_,_,_,fee⟩ := a.2.2.2.2.1 n i
  rw [loan] at toBank borrower
  obtain ⟨_,_,_,key,bank,diff,_⟩ := capital_link a
  have recipient : (event n).what.recipient = f.bank := fee.2.2.1.2.1.symm.trans bank
  have wrongKey : (event n).what.forKey ≠ f.terms.bond.key := by
    rw [fee.2.1,key]
    exact Ne.symm diff
  exact ⟨payer,recipient,toBank.symm.trans recipient,borrower,
    by simp [Bond.direct,wrongKey],fee⟩

theorem credit_iff {b f ns q} (a : Additional b f ns q) (e : Item Delivery) :
    (e ∈ b.s.entries ∧ e.time.through b.t = true ∧ Qualifies q.charge e) ↔
    ∃ n ∈ ns, event n = e := by
  constructor
  · rintro ⟨i,t,h⟩
    obtain ⟨_,_,deal,key,_⟩ := capital_link a
    exact (exact_rows a e).mpr ⟨i,h.1.trans deal,t,h.2.1.trans key⟩
  · rintro ⟨n,i,rfl⟩
    obtain ⟨j,_,t,_⟩ := (exact_rows a _).mp ⟨n,i,rfl⟩
    exact ⟨j,t,(a.2.2.2.2.1 n i).2.2.2.2.2⟩

theorem from_statement {b f ns q} (a : Additional b f ns q) :
    volume q.charge b.t b.s.entries = gross b f := by
  have eq (e) (i : e ∈ b.s.entries) :
      (e.time.through b.t = true ∧ q.charge.direct e = true) ↔
      ((e.deal == f.loan.issue.deal && e.time.through b.t) = true ∧
        (e.what.forKey == f.interest) = true) := by
    have w := (credit_iff a e).trans (exact_rows a e)
    simpa only [i,true_and,Bool.and_eq_true,beq_iff_eq,direct_iff,and_assoc] using w
  unfold gross receipts history Trace.snapshot
  generalize b.s.entries = es at eq ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    specialize ih (fun p i => eq p (List.mem_cons.mpr (.inr i)))
    rw [volume,ih]
    simp only [eq e (List.mem_cons.mpr (.inl rfl))]
    cases k : (e.deal == f.loan.issue.deal && e.time.through b.t) <;>
      cases j : (e.what.forKey == f.interest) <;>
      simp only [List.filter,k,j,if_true,Bool.false_eq_true,if_false,
        true_and,false_and,Return.sum,Nat.zero_add]



theorem balances {b f ns q} (a : Additional b f ns q) :
    let interest := Dogma.balance q.charge b.t b.s.entries
    let body := Dogma.balance f.terms.bond b.t b.s.entries
    Received q.charge b.t b.s.entries (gross b f) ∧
    interest.credited = gross b f ∧ interest.extra = 0 ∧
    interest.openAmount + gross b f = q.charge.units ∧
    body.credited + body.openAmount = f.terms.bond.units ∧ body.extra = 0 ∧
    (body.openAmount = 0 ↔ volume f.terms.bond b.t b.s.entries = f.terms.bond.units) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cap⟩ := a.2.1
  have limit := a.2.2.2.2.2.1
  have vol := from_statement a
  simp only [Dogma.balance,settle,← received_iff,vol,true_and,Nat.min_eq_right limit,Nat.min_eq_right cap]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem available_iff (b f ns v) : (assess b f ns v).isSome = true ↔ Facts b f ns := by
  constructor
  · intro h
    cases k : assess b f ns v with
    | none => simp [k] at h
    | some r =>
      obtain ⟨a,pr,au⟩ := (assess_iff ..).mp k
      obtain ⟨ok,t,_⟩ := (report_iff ..).mp (((auditCosts_iff ..).mp au).2.2.2)
      exact ⟨a,pr,ok,t⟩
  · rintro ⟨⟨q,a⟩,pr,ok,t⟩
    have bun := (ready a pr).2.2
    have w := (report_iff b.x b.u v b.t b.seen b.ps
      ((ns.map (line b)).map Expense.item) _).mpr ⟨ok,t,rfl⟩
    rw [(assess_iff b f ns v _).mpr ⟨⟨q,a⟩,pr,by rw [auditCosts,if_pos bun,w]⟩]
    rfl



theorem diverted {b f e} (j : e ∈ receipts b f) (wrong : e.what.recipient ≠ f.bank)
    (ns : List Need) (v : Return.Test) : assess b f ns v = none := by
  cases k : assess b f ns v with
  | none => rfl
  | some r =>
    obtain ⟨⟨q,a⟩,pr,_⟩ := (assess_iff ..).mp k
    rw [← a.2.2.2.1] at j
    obtain ⟨n,i,rfl⟩ := List.mem_map.mp j
    exact False.elim (wrong (address a pr i).2.1)



theorem closing {b f ns q} (a : Additional b f ns q) :
    let repaid := Return.sum (fun e => e.what.units) (repayments b f)
    q.capital.units + repaid = f.terms.bond.units ∧ repaid < f.terms.bond.units := by
  have direct (e) (i : e ∈ repayments b f) :
      e.time.through ⟨f.last,Interest.position (repayments b f)⟩ = true ∧
      f.terms.bond.direct e = true := by
    obtain ⟨j,neq,key,day⟩ := (repayment_iff ..).mp i
    refine ⟨(Interest.close_day _ _ _ i).mpr day,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,all,_⟩ := a.2.1
    rcases all e j with w | ⟨_,pay|fee⟩
    · exact False.elim (neq (congrArg Item.uid w))
    · exact (direct_iff ..).mpr pay
    · exact False.elim ((capital_link a).2.2.2.2.2.1 (key.symm.trans fee))
  have sum : volume f.terms.bond ⟨f.last,Interest.position (repayments b f)⟩ (repayments b f)
      = Return.sum (fun e => e.what.units) (repayments b f) := by
    generalize Interest.position (repayments b f) = pos at direct ⊢
    generalize repayments b f = es at direct ⊢
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [volume,if_pos (direct e (by simp)),Return.sum,
        ih (fun p i => direct p (List.mem_cons.mpr (.inr i)))]
  obtain ⟨m,_,_,out,_,_,_,_,positive,_,rfl⟩ := a.1
  obtain ⟨_,_,_,_,_,_,_,_,_,received,applied,eq⟩ := (Interest.capital_iff ..).mp out
  rw [← received_iff] at received
  simp only [period,Amount.Applied,Amount.Within,Amount.Debt.parts,Components.Parts.total,
    Interest.Bonds.two] at received applied eq ⊢
  rw [sum] at received
  omega

theorem figures_iff (z r d) : figures z = some (r,d) ↔ z = some (.invalid (.due r d)) := by
  cases z with
  | none => simp [figures]
  | some x =>
    cases x with
    | invalid w => cases w <;> simp [figures]
    | _ => simp [figures]

theorem refund_iff {b : Book} (sale : (denomination b.x).isSome = true)
    (ground : answer b.x b.u b.seen = .yes) (f ns v who against r l) :
    relief b f ns v = some ⟨who,against,r,l⟩ ↔
    who = b.x.m.next ∧ against = b.x.m.old ∧ priceSafe b = true ∧
    valid b.x b.t b.ps = true ∧ b.t.through b.seen = true ∧ v = .list ∧
    r = paid b.x b.t b.ps ∧ l = (figures ((assess b f ns v).map Report.title)).map Prod.snd := by
  simp only [relief,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨p,k⟩,h,w⟩
    obtain ⟨safe,ok,t,mode,eq,_⟩ := (base_iff sale ground ..).mp ((figures_iff ..).mp h)
    cases w
    exact ⟨rfl,rfl,safe,ok,t,mode,eq,rfl⟩
  · rintro ⟨rfl,rfl,safe,ok,t,mode,eq,rfl⟩
    exact ⟨(r,0),(figures_iff ..).mpr
      ((base_iff sale ground ..).mpr ⟨safe,ok,t,mode,eq,rfl⟩),rfl⟩

theorem relief_iff (b f ns v who against r d) :
    relief b f ns v = some ⟨who,against,r,some d⟩ ↔
      demand b f ns v = some ⟨who,against,.invalid (.due r d)⟩ := by
  rw [demand_iff]
  constructor
  · intro h
    simp only [relief,bind,Option.bind_eq_some] at h
    obtain ⟨⟨p,k⟩,baseOk,w⟩ := h
    change some (Relief.mk _ _ p _) = _ at w
    simp only [Option.some.injEq,Relief.mk.injEq] at w
    obtain ⟨i,j,fst,l⟩ := w
    obtain ⟨⟨r',d'⟩,fee,w⟩ := Option.map_eq_some.mp l
    change d' = d at w
    subst d'
    obtain ⟨facts,mode,account⟩ := (due_iff ..).mp ((figures_iff ..).mp fee)
    obtain ⟨⟨q,a⟩,pr,ok,t⟩ := facts
    have eq := ((base_iff (ready a pr).1 pr.2.2.1 ..).mp
      ((figures_iff ..).mp baseOk)).2.2.2.2.1
    have same : r = r' := fst.symm.trans (eq.trans account.2.2.1.symm)
    exact ⟨i.symm,j.symm,⟨⟨q,a⟩,pr,ok,t⟩,mode,same.symm ▸ account⟩
  · rintro ⟨rfl,rfl,facts,mode,account⟩
    obtain ⟨⟨q,a⟩,pr,ok,t⟩ := facts
    rw [refund_iff (ready a pr).1 pr.2.2.1]
    refine ⟨rfl,rfl,price_safe a pr,ok,t,mode,account.2.2.1,?_⟩
    rw [(due_iff ..).mpr ⟨⟨⟨q,a⟩,pr,ok,t⟩,mode,account⟩]
    rfl

end Dogma.Cession.Exchange.Bank.Receipts
