import Dogma.OriginalReceiptDuty



set_option autoImplicit false
namespace Dogma.Personal.OriginalReceipt.Order
open Promise Routes Routes.Choice Routes.Choice.Settled
open Secondary.Means (Reading Assessment)

abbrev Money := Item Delivery



def face (k : Packet) := {k with debt := {k.debt with due := k.debt.file.debt.units}}

theorem full {k : Packet} (h : k.debt.due = k.debt.file.debt.units) : face k = k := by
  simp [face,← h]



def balanceAt (k : Packet) (ps : List Money) :=
  {k with debt := {k.debt with due :=
    (balance k.debt.file.debt k.cut ps).openAmount}}

def earlier (k : Packet) (e : Money) (m : Money) :=
  unassigned k m.uid && m.uid != e.uid && m.time.earlier e.time &&
    m.time.earlier ((k.prior.map (fun h => h.request.time)).getD k.cut)

def check (o : PublicOrder) (id : Key) (k : Packet) (ps : List Money) (e : Money) :=
  (PublicPrice.run o id k.debt.file k.cut ps).any
    (fun w => w.account.openAmount == k.debt.due) && ps.all (earlier k e)

def Prior (o : PublicOrder) (id : Key) (k : Packet) (ps : List Money) (e : Money) :=
  (∃ w, PublicPrice.run o id k.debt.file k.cut ps = some w ∧
    w.account.openAmount = k.debt.due) ∧
  ∀ m ∈ ps, unassigned k m.uid = true ∧ m.uid ≠ e.uid ∧ m.time.earlier e.time = true ∧
    m.time.earlier ((k.prior.map (fun h => h.request.time)).getD k.cut) = true

theorem check_iff (o id k ps e) : check o id k ps e = true ↔ Prior o id k ps e := by
  cases p : PublicPrice.run o id k.debt.file k.cut ps <;>
    simp [check,Prior,p,Option.any,List.all_eq_true,earlier,and_assoc]

theorem statement {o id k ps e} (h : Prior o id k ps e) :
    k.debt.file.debt = Sale.fee o.purchase ∧ k.debt.file.born = o.purchase.concluded ∧
    Promise.Receipts.History k.debt.file o.purchase.currency k.cut ps ∧
    (∀ m ∈ ps, o.purchase.concluded.earlier m.time = true ∧ m.uid ≠ o.purchase.origin) ∧
    ∃ n, Received k.debt.file.debt k.cut ps n ∧ k.debt.due = o.purchase.price - n := by
  obtain ⟨⟨w,p,d⟩,_⟩ := h
  obtain ⟨⟨s,b,g⟩,ok⟩ := (PublicPrice.run_iff ..).mp p
  obtain ⟨hist,n,u,bal,_⟩ := (Promise.Receipts.evaluate_iff ..).mp ok
  have fee := ((price ..).mp s).2.2.2.2.2.2.1
  exact ⟨fee,b,hist,g,n,u,by rw [← d,← (settle_iff ..).mpr bal,fee]; rfl⟩

def currentDebt (c : Cover) (k : Packet) (s : Source) (u : Suit) :=
  let rel := relationship (Choice.selected c s) k.debt s u
  {rel with debt := {rel.debt with units := k.debt.due}}




def limit (c : Cover) (k : Packet) (v : Reading) (s : Source) : Option Nat := do
  if k.debt.due = k.debt.file.debt.units ∨ s = .regular then dueNow s v c k
  else
    let u ← recover c k.debt k.cut
    match k.prior with
    | none => some 0
    | some h =>
      (Secondary.Means.assess v (currentDebt c k s u) k.due k.cut
        (Secondary.Means.Instant.visibleHistory h k.cut) k.means).map Assessment.maySeek



theorem special_iff (c k v h n)
    (less : k.debt.due ≠ k.debt.file.debt.units) (asked : k.prior = some h) :
    limit c k v .statute = some n ↔
    ∃ u, recover c k.debt k.cut = some u ∧
      let rel := currentDebt c k .statute u
      let events := Secondary.Means.Instant.visibleHistory h k.cut
      let eligible := Secondary.schedule .receipt events k.cut
      Secondary.Established .citation rel k.cut ∧
      Secondary.addressed rel k.due k.cut h.request = true ∧
      (∀ e, events.answer = some e → Secondary.valid h.request e = true) ∧
      ∃ snap, k.means = some snap ∧ snap.requestId = h.request.uid ∧
        snap.asOf = k.cut ∧ snap.balance = k.debt.due ∧
        Secondary.Means.admissible snap.amounts = true ∧ eligible ≤ snap.balance ∧
        min u.qty (Secondary.Means.access v eligible (Secondary.Means.union snap.amounts)) = n := by
  simp only [limit,less,asked,false_or,if_false,bind,Option.bind_eq_some,Option.map_eq_some']
  refine exists_congr fun u => and_congr_right fun _ => ?_
  simp only [Secondary.Means.assess_iff,Secondary.Means.review_iff,Nat.add_zero]
  constructor
  · rintro ⟨_,⟨a,b,g,s,p,q,r,d,m,y,_,_,_,eq⟩,z⟩
    exact ⟨a,b,g,s,p,q,r,d,m,y,eq.symm.trans z⟩
  rintro ⟨a,b,g,s,p,q,r,d,m,y,num⟩
  exact ⟨⟨_,_,_,_⟩,⟨a,b,g,s,p,q,r,d,m,y,rfl,rfl,rfl,rfl⟩,num⟩

def modes (o id k ps v a e) :=
  if check o id k ps e then
    (legal o id (face k) v a).map fun xs =>
      xs.map fun x => (x.1,limit (PublicPrice.cover o id) k v x.1)
  else none

def orderCase (o id k ps v a d t e) :=
  if receipt o t e then
    (modes o id k ps v a e).map (List.map (Credit.consider (PublicPrice.cover o id) k d t e))
  else none

theorem modes_iff (o id k ps v a e s n) :
    (∃ xs, modes o id k ps v a e = some xs ∧ (s,n) ∈ xs) ↔
    Prior o id k ps e ∧ (∃ rs, legal o id (face k) v a = some rs) ∧
    ((s = .regular ∧ a.allows false = true) ∨ (s = .statute ∧ a.allows true = true)) ∧
    limit (PublicPrice.cover o id) k v s = n := by
  cases u : check o id k ps e
  · simp [modes,← check_iff,u]
  simp only [modes,u,← check_iff,if_true,eq_self,true_and,Option.map_eq_some',List.mem_map]
  constructor
  · rintro ⟨_,⟨rs,g,rfl⟩,b⟩
    obtain ⟨⟨s',n'⟩,m,q⟩ := List.mem_map.mp b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    exact ⟨⟨_,g⟩,((Choice.statutory _ _ _ _ _ _ _ _ g).mp m).1,rfl⟩
  rintro ⟨⟨rs,g⟩,j,rfl⟩
  exact ⟨_,⟨_,g,rfl⟩,List.mem_map.mpr ⟨(s,dueNow s v (PublicPrice.cover o id) (face k)),(Choice.statutory _ _ _ _ _ _ _ _ g).mpr ⟨j,rfl⟩,rfl⟩⟩

def Basis (o id k ps v a e s n) :=
  Prior o id k ps e ∧ (∃ rs, legal o id (face k) v a = some rs) ∧
  ((s = Source.regular ∧ a.allows false = true) ∨ (s = .statute ∧ a.allows true = true)) ∧
  limit (PublicPrice.cover o id) k v s = some n

theorem public_iff (o id k ps v a d t e s n j z) :
    (∃ xs, orderCase o id k ps v a d t e = some xs ∧
      Credit.Decision.mk s (some n) j (some z) ∈ xs) ↔
    receipt o t e = true ∧ Basis o id k ps v a e s n ∧ j = e ∧
      Credit.resolve (Choice.selected (PublicPrice.cover o id) s) k d t e n = some z := by
  unfold Basis
  rw [← modes_iff]
  cases g : receipt o t e
  · simp [orderCase,g]
  simp only [orderCase,g,if_true,eq_self,true_and,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨rs,h,rfl⟩,m⟩
    obtain ⟨p,q⟩ := (Credit.member ..).mp m
    exact ⟨⟨_,h,p⟩,q⟩
  rintro ⟨⟨_,h,m⟩,q⟩
  exact ⟨_,⟨_,h,rfl⟩,(Credit.member ..).mpr ⟨m,q⟩⟩

theorem noPayments (o id k e) :
    check o id k [] e = true ↔
      (PublicPrice.run o id k.debt.file k.cut []).isSome = true ∧
        k.debt.due = k.debt.file.debt.units := by
  rw [check_iff,Option.isSome_iff_exists]
  constructor
  · intro h
    obtain ⟨fee,_,_,_,n,paid,u⟩ := statement h
    have zero : 0 = n := (received_iff ..).mpr paid
    exact ⟨⟨_,h.1.choose_spec.1⟩,by rw [fee,u,← zero]; rfl⟩
  rintro ⟨⟨w,ok⟩,eq⟩
  obtain ⟨_,n,paid,bal,_⟩ := (Promise.Receipts.evaluate_iff ..).mp
    ((PublicPrice.run_iff ..).mp ok).2
  have zero : 0 = n := (received_iff ..).mpr paid
  exact ⟨⟨w,ok,by rw [← (settle_iff ..).mpr bal,← zero,eq]; rfl⟩,by simp⟩



theorem conservative (o id k v a d t e) :
    orderCase o id k [] v a d t e = Credit.orderCase o id k v a d t e := by
  have old : modes o id k [] v a e = legal o id k v a := by
    unfold modes
    split
    · rename_i g
      have eq := ((noPayments ..).mp g).2
      rw [full eq]
      cases q : legal o id k v a with
      | none => rfl
      | some rs =>
        have each (x : Source × Option Nat) (hx : x ∈ rs) :
            (x.1,limit (PublicPrice.cover o id) k v x.1) = x := by
          obtain ⟨s,n⟩ := x
          have ok := ((Choice.statutory _ _ _ _ _ _ _ _ q).mp hx).2
          simp [limit,eq,ok]
        suffices rs.map (fun x => (x.1,limit (PublicPrice.cover o id) k v x.1)) = rs by
          exact congrArg some this
        clear q
        induction rs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons,each x (List.mem_cons_self ..),ih]
          exact fun b m => each b (List.mem_cons_of_mem _ m)
    · rename_i g
      rw [noPayments] at g
      simp only [legal]
      split
      · rename_i u
        simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at u
        exact (g ⟨u.2.2.2.2.2.2.2,u.2.2.2.2.1⟩).elim
      rfl
  rw [orderCase,old]
  rfl



theorem bothDates {o id k ps e} (h : Prior o id k ps e) :
    ∃ n, Received k.debt.file.debt k.cut ps n ∧
      Received k.debt.file.debt e.time ps n ∧ k.debt.due = o.purchase.price - n := by
  obtain ⟨_,_,hist,_,n,kpaid,b⟩ := statement h
  refine ⟨n,kpaid,?_,b⟩
  have same (xs : List Money) (sub : ∀ m ∈ xs, m ∈ ps) :
      volume k.debt.file.debt k.cut xs = volume k.debt.file.debt e.time xs := by
    induction xs with
    | nil => rfl
    | cons m ms ih =>
      have mem := sub m (List.mem_cons_self ..)
      have first := (hist.2.2.2.2.2 m mem).2.2
      have later : m.time.through e.time = true := by
        simp [Moment.through,(h.2 m mem).2.2.1]
      simp only [volume,first,later,ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))]
  rw [← received_iff,← same ps (fun _ m => m)]
  exact (received_iff ..).mpr kpaid

theorem reconcile {o id k ps v a d t e s n j z}
    (h : ∃ xs, orderCase o id k ps v a d t e = some xs ∧
      Credit.Decision.mk s (some n) j (some z) ∈ xs) :
    j = e ∧ e.what.forKey = id ∧ e.what.forKey ≠ k.debt.principal.key ∧
    k.debt.principal = Sale.fee o.purchase ∧
    z.title.successor = {Sale.fee o.purchase with creditor := o.authority, units := min n e.what.units} ∧
    z.title.successor.units + z.excess = e.what.units ∧
    z.title.held + z.title.successor.units = k.debt.due ∧
    z.title.date = e.time ∧ z.title.terms = d ∧
    ∃ paid, Received k.debt.principal k.cut ps paid ∧ Received k.debt.principal e.time ps paid ∧
      paid + z.title.held + z.title.successor.units = o.purchase.price := by
  obtain ⟨_,⟨prior,_⟩,rfl,ok⟩ := (public_iff ..).mp h
  obtain ⟨u,r,_,b,_⟩ := (Credit.correct ..).mp ok
  have eq := ((recover_iff ..).mp r).1.2.2.2.2.2.1
  have fee := (statement prior).1
  obtain ⟨key,diff,_,_,_,sum,cash,time,terms,identity⟩ := Credit.precise _ _ _ _ _ _ _ ok
  obtain ⟨p,old,now,due⟩ := bothDates prior
  have pos : 0 < z.title.successor.units := by
    have tr := (Transfer.together ..).mpr b
    have law := ((Transfer.title ..).mp tr).1
    rw [(Transfer.extent _ _ _ tr).2.2.2.2.2.2.1]
    exact law.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  refine ⟨rfl,key,diff,eq.trans fee,?_,cash,sum,time,terms,p,eq.symm ▸ old,eq.symm ▸ now,by omega⟩
  rw [eq,fee] at identity
  exact identity


open Papers
open Transfer
open Transfer.Collateral (titleOf)



structure Documents where
  policy : Exceptions.Reading
  clauses : List Exceptions.Clause
  view : Listing.Viewpoint
  file : Listing.File
  events : List Listing.Bundle.Packet

def cover (c : Cover) (k : Packet) (d : Replacement.Attributes) (f : Documents) :
    Transfer.SuretyOutcome.Cover :=
  ⟨c.guaranty,k.debt.principal,d,.yes,.yes,f.policy,f.clauses⟩




def history (k : Packet) (ps : List Money) (t : Moment) (e : Money) : Transfer.SuretyOutcome.Joint :=
  ⟨k.debt.file.born,ps,(Single.record k.debt e 0).delivery,t,.yes,.yes⟩

def support (c k ps d t e f) (z : Credit.Effect) :=
  atAmount (cover c k d f) (history k ps t e) k.debt.due z.title.successor.units


theorem aligned {c k d t e n z} (r : Credit.resolve c k d t e n = some z)
    (first : c.spent = 0) (ps f) :
    Single.original (support c k ps d t e f z).payment.paid = e ∧
    (support c k ps d t e f z).payment.paid.attributed = z.title.successor.units ∧
    (support c k ps d t e f z).payment.secured = k.debt.principal ∧
    (∃ u, recover c k.debt k.cut = some u ∧
      (support c k ps d t e f z).payment = Credit.account c k d e n u) ∧
    Papers.bound (support c k ps d t e f z).payment (support c k ps d t e f z).claim
      (support c k ps d t e f z).paid = true ∧
    Transfer.result (support c k ps d t e f z).payment t = some z.title := by
  obtain ⟨u,recov,conf,ok,_⟩ := (Credit.correct ..).mp r
  have tr := (Transfer.together ..).mpr ok
  have key := (Credit.precise _ _ _ _ _ _ _ r).1
  have amount := (Transfer.extent _ _ _ tr).2.2.2.2.2.2.1
  change z.title.successor.units =
    k.debt.due - (k.debt.due - min n e.what.units) at amount
  have same : (support c k ps d t e f z).payment = Credit.account c k d e n u := by
    simp only [support,atAmount,Listing.Bundle.account,Transfer.SuretyOutcome.fund,
      cover,history,Credit.account,Single.fund,Single.record,after,Credit.portion,key,first,amount]
    rfl
  refine ⟨?_,rfl,rfl,⟨u,recov,same⟩,?_,by rw [same]; exact tr⟩
  · rw [same]
    exact Credit.original ..
  have cov := ((recover_iff ..).mp recov).1.2.2.2.2.2.2.2.1
  have comp : k.debt.component = .principal := by
    simp only [confirmed,Bool.and_eq_true,beq_iff_eq,and_assoc] at conf
    exact conf.1
  rw [comp] at cov
  rw [← same] at tr
  exact (parts_iff (cover c k d f) (history k ps t e) k.debt.due z.title.successor.units
    ((Transfer.title ..).mp tr).1).mpr cov

theorem sameTitle {c k d t e n z} (r : Credit.resolve c k d t e n = some z)
    (first : c.spent = 0) (ps f) :
    titleOf (support c k ps d t e f z) =
      if Exceptions.retains f.policy c.guaranty .title f.clauses = some true
      then some z.title else none := by
  obtain ⟨_,_,_,_,b,h⟩ := aligned r first ps f
  unfold titleOf Papers.convey
  change (if _ && Exceptions.retains f.policy c.guaranty .title f.clauses == some true then
    Transfer.result (support c k ps d t e f z).payment t else none) = _
  rw [h]
  simp only [b,Bool.true_and,beq_iff_eq]



theorem sameBook {c k d t e n z v} (r : Credit.resolve c k d t e n = some z)
    (first : c.spent = 0) (ordinary : dueNow .regular v c k = some n)
    (ps f) (debt : Listing.Bundle.unpaid (cover c k d f) (history k ps t e) = k.debt.due) :
    OriginalReceipt.record (cover c k d f) (history k ps t e) = support c k ps d t e f z := by
  obtain ⟨u,recov,rfl⟩ := (Choice.first ..).mp ordinary
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp recov
  have exactSize := (Credit.precise _ _ _ _ _ _ _ r).2.2.2.2.1
  unfold OriginalReceipt.record booked support
  rw [debt,exactSize]
  simp only [cap,cover,history,Single.record,Promise.amount,prepare,first,Nat.sub_zero]
  congr 1
  cases h : c.guaranty.totalPaymentLimit <;> simp [h] <;> omega



def inventoryFor (c : Cover) (k : Packet) (ps : List Money) (d : Replacement.Attributes)
    (t : Moment) (e : Money) (f : Documents) :=
  let es := Listing.Bundle.packages (cover c k d f) (history k ps t e) f.events
  if es.all (fun x => x.uid != k.debt.principal.source && unassigned k x.uid)
    then f.file else {f.file with complete := .unknown}

def examine (c k ps d t e f z) :=
  (titleOf (support c k ps d t e f z)).map
    (report (cover c k d f) (history k ps t e) f.view (inventoryFor c k ps d t e f) f.events)

theorem bridge {c k d t e n z v} (r : Credit.resolve c k d t e n = some z)
    (first : c.spent = 0) (ordinary : dueNow .regular v c k = some n)
    (ps f) (debt : Listing.Bundle.unpaid (cover c k d f) (history k ps t e) = k.debt.due)
    (valid : Admissible (cover c k d f) (history k ps t e)) :
    examine c k ps d t e f z =
      read (cover c k d f) (history k ps t e) f.view (inventoryFor c k ps d t e f) f.events := by
  rw [read,transfer,if_pos ((ready_iff ..).mpr valid),sameBook r first ordinary ps f debt]
  rfl

structure Row where
  source : Source
  bound : Option Nat
  document : Money
  answer : Option Report
  deriving Repr, DecidableEq

def plan (o id s) := Choice.selected (PublicPrice.cover o id) s

def attach (o : PublicOrder) (id : Key) (k : Packet) (ps : List Money)
    (d : Replacement.Attributes) (t : Moment) (f : Documents) (x : Credit.Decision) : Row :=
  ⟨x.source,x.bound,x.document,
    x.effect.bind (examine (plan o id x.source) k ps d t x.document f)⟩



def review (o id k ps v a d t e f) :=
  (orderCase o id k ps v a d t e).map (List.map (attach o id k ps d t f))

def restore (r : Report) : Credit.Effect := ⟨r.title,r.excess⟩

def outcome (c k ps d t e f z) :=
  report (cover c k d f) (history k ps t e) f.view (inventoryFor c k ps d t e f) f.events z

theorem effect {c k d t e n z} (ok : Credit.resolve c k d t e n = some z) (ps f) :
    restore (outcome c k ps d t e f z.title) = z := by
  have paid := (Credit.precise _ _ _ _ _ _ _ ok).2.2.2.2.2.2.1
  have x : e.what.units - z.title.successor.units = z.excess := by omega
  change Credit.Effect.mk z.title (e.what.units - z.title.successor.units) = z
  rw [x]

def Has (o id k ps v a d t e f s n j z r) :=
  (∃ rows, review o id k ps v a d t e f = some rows ∧
    Row.mk s (some n) j (some r) ∈ rows) ∧ restore r = z

theorem review_iff (o id k ps v a d t e f s n j z r) :
    Has o id k ps v a d t e f s n j z r ↔
    (∃ xs, orderCase o id k ps v a d t e = some xs ∧
      Credit.Decision.mk s (some n) j (some z) ∈ xs) ∧
    Exceptions.retains f.policy (plan o id s).guaranty .title f.clauses = some true ∧
    r = outcome (plan o id s) k ps d t j f z.title := by
  constructor
  · rintro ⟨⟨rows,g,m⟩,rfl⟩
    obtain ⟨xs,p,rfl⟩ := Option.map_eq_some'.mp g
    obtain ⟨⟨s',b,j',u⟩,mem,y⟩ := List.mem_map.mp m
    simp only [attach,Row.mk.injEq] at y
    obtain ⟨rfl,rfl,rfl,y⟩ := y
    cases u with
    | none => cases y
    | some w =>
      obtain ⟨_,_,eq,ok⟩ := (public_iff ..).mp ⟨xs,p,mem⟩
      subst e
      change examine _ _ _ _ _ _ _ _ = some r at y
      unfold examine plan at y
      rw [sameTitle ok rfl] at y
      split at y <;> try contradiction
      rename_i allowed
      injection y with y
      subst r
      have ex := effect ok ps f
      unfold outcome at ex
      rw [ex]
      exact ⟨⟨_,p,mem⟩,allowed,rfl⟩
  rintro ⟨⟨xs,p,m⟩,allowed,rfl⟩
  obtain ⟨_,_,eq,ok⟩ := (public_iff ..).mp ⟨_,p,m⟩
  subst e
  refine ⟨⟨_,Option.map_eq_some'.mpr ⟨_,p,rfl⟩,List.mem_map.mpr ⟨_,m,?_⟩⟩,effect ok ps f⟩
  simp only [attach,Option.bind,Row.mk.injEq,true_and,examine,plan,sameTitle ok rfl]
  unfold plan at allowed
  rw [if_pos allowed]
  rfl

theorem obligation_iff (o id k ps v a d t e f s n z u) :
    (∃ r, Has o id k ps v a d t e f s n e z r ∧ r.duty = some u) ↔
    (∃ xs, orderCase o id k ps v a d t e = some xs ∧
      Credit.Decision.mk s (some n) e (some z) ∈ xs) ∧
    Exceptions.retains f.policy (plan o id s).guaranty .title f.clauses = some true ∧
    Exceptions.retains f.policy (plan o id s).guaranty .documents f.clauses = some true ∧
    u = ⟨o.supplier,o.authority,Sale.fee o.purchase,id,e.uid,e.time,min n e.what.units,f.view⟩ := by
  simp only [review_iff]
  have key (p : ∃ xs, orderCase o id k ps v a d t e = some xs ∧
      Credit.Decision.mk s (some n) e (some z) ∈ xs) :
      (outcome (plan o id s) k ps d t e f z.title).duty = some u ↔
      Exceptions.retains f.policy (plan o id s).guaranty .documents f.clauses = some true ∧
      u = ⟨o.supplier,o.authority,Sale.fee o.purchase,id,e.uid,e.time,min n e.what.units,f.view⟩ := by
    obtain ⟨_,_,_,fee,succ,_,_,time,_⟩ := reconcile p
    simp only [outcome,report,obligation,rule,cover,history,Single.record,fee,succ,time]
    split <;> simp [*,eq_comm (a:=u)] <;> rfl
  constructor
  · rintro ⟨_,⟨p,b,rfl⟩,j⟩
    exact ⟨p,b,(key p).mp j⟩
  rintro ⟨p,b,j⟩
  exact ⟨_,⟨p,b,rfl⟩,(key p).mpr j⟩

theorem papers_iff (o id k ps v a d t e f s n z status) :
    (∃ r, Has o id k ps v a d t e f s n e z r ∧ r.papers = status) ↔
    (∃ xs, orderCase o id k ps v a d t e = some xs ∧
      Credit.Decision.mk s (some n) e (some z) ∈ xs) ∧
    Exceptions.retains f.policy (plan o id s).guaranty .title f.clauses = some true ∧
    StatusFacts (cover (plan o id s) k d f) (history k ps t e) f.view
      (inventoryFor (plan o id s) k ps d t e f) f.events status := by
  simp only [review_iff,← inventory_iff]
  constructor
  · rintro ⟨_,⟨p,b,rfl⟩,j⟩
    exact ⟨p,b,j⟩
  rintro ⟨p,b,j⟩
  exact ⟨_,⟨p,b,rfl⟩,j⟩



theorem regular {o id k ps v a d t e n z}
    (h : ∃ xs, orderCase o id k ps v a d t e = some xs ∧
      Credit.Decision.mk .regular (some n) e (some z) ∈ xs)
    (born : k.debt.file.born.through d.due = true) (f : Documents) :
    let c := plan o id .regular
    examine c k ps d t e f z =
      read (cover c k d f) (history k ps t e) f.view (inventoryFor c k ps d t e f) f.events := by
  obtain ⟨_,⟨prior,_,_,lim⟩,_,ok⟩ := (public_iff ..).mp h
  have ordinary : dueNow .regular v (plan o id .regular) k = some n := by
    simp only [limit,eq_self,or_true,if_true] at lim
    exact lim
  obtain ⟨_,_,hist,_,_⟩ := statement prior
  obtain ⟨u,r,confirmedCash,_⟩ := (Credit.correct ..).mp ok
  have within := ((recover_iff ..).mp r).1
  have same := within.2.2.2.2.2.1
  apply bridge ok rfl ordinary
  · obtain ⟨n,_,received,due⟩ := bothDates prior
    change k.debt.principal.units - volume k.debt.principal e.time ps = _
    rw [same,(received_iff ..).mpr received,(statement prior).1,due]
    rfl
  · have serials (xs : List Money) (tr : Trace.Admissible xs) :
        Many.Distinct (xs.map Item.uid) := by
      induction tr with
      | nil => exact .nil
      | cons m ms _ diff ih =>
        refine .cons ?_ ih
        intro again
        obtain ⟨x,mem,eq⟩ := List.mem_map.mp again
        exact (diff x mem).1 eq.symm
    have tr := hist.2.2.2.2.1
    refine ⟨⟨rfl,rfl,rfl,born,tr,.cons ?_ (serials ps tr),?_⟩,rfl,?_⟩
    · intro clash
      obtain ⟨x,mem,eq⟩ := List.mem_map.mp clash
      exact (prior.2 x mem).2.1 eq
    · intro m mem
      have facts := hist.2.2.2.2.2 m mem
      refine ⟨facts.2.1,(prior.2 m mem).2.2.1,?_⟩
      change Qualifies k.debt.principal m
      rw [same]
      exact facts.1
    · obtain ⟨whenLate,was,_,earlierCut⟩ := within.2.2.2.1
      simp only [confirmed,Bool.and_eq_true,and_assoc] at confirmedCash
      have time := confirmedCash.2.2.2.1
      have pay := confirmedCash.2.2.2.2.1
      simp only [Single.ordered,was,Option.any,Bool.and_eq_true] at time
      have due := time.2
      simp only [Tape.valid,Bool.and_eq_true,Single.post,Credit.portion] at pay
      have step := pay.1.1.2
      change d.due.through e.time = true
      simp only [Moment.through_iff,Moment.before_iff] at due earlierCut step ⊢
      omega

end Dogma.Personal.OriginalReceipt.Order
