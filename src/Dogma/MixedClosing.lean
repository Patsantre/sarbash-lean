import Dogma.WindupPropertyLedger





set_option autoImplicit false

namespace Dogma.Windup.MixedClosing
open Disposal

def isThing (q : Book) : Bool :=
  match q.obligation.object with
  | .thing _ => true
  | _ => false

theorem isThing_iff (q : Book) :
    isThing q = true ↔ ∃ i, q.obligation.object = .thing i := by
  cases e : q.obligation.object <;> simp [isThing,e]


def monetary (f : File) : File :=
  {f with claims := f.claims.filter fun q => !isThing q}

def single (f : File) (q : Book) : Bool :=
  q.entry == f.entry && q.obligation.debtor == f.entry.entity &&
  q.obligation.creditor != q.obligation.debtor && q.obligation.units == 1 &&
  match q.settled with
  | [d] => d.what.units == 1 && q.obligation.direct d && d.time.earlier f.entry.when
  | _ => false

def Transfer (f : File) (q : Book) : Prop :=
  q.entry = f.entry ∧ q.obligation.debtor = f.entry.entity ∧
  q.obligation.creditor ≠ q.obligation.debtor ∧ q.obligation.units = 1 ∧
  ∃ d, q.settled = [d] ∧ d.what.units = 1 ∧ Qualifies q.obligation d ∧
    d.time.earlier f.entry.when = true

theorem single_iff (f q) : single f q = true ↔ Transfer f q := by
  unfold single Transfer
  cases q.settled with
  | nil => simp
  | cons d ds =>
    cases ds <;> simp [direct_iff,and_assoc]

theorem Transfer.record {f q} (h : Transfer f q) : Record q := by
  obtain ⟨e,_,ne,_,d,a,_,g,t⟩ := h
  simp only [Record,a,e,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  exact ⟨ne,(Trace.ordered_iff _).mp rfl,g,t⟩

theorem Transfer.receipt {f q} (h : Transfer f q) :
    Received q.obligation q.entry.when q.settled 1 ∧
    (atClose q).openAmount = 0 ∧ (atClose q).extra = 0 := by
  obtain ⟨e,_,_,face,d,a,u,g,t⟩ := h
  have paid : volume q.obligation q.entry.when q.settled = 1 := by
    have time : d.time.through q.entry.when = true := by simp [e,Moment.through,t]
    rw [a,volume,if_pos ⟨time,(direct_iff ..).mpr g⟩,volume,u]
  exact ⟨(received_iff ..).mp paid,by simp [atClose,balance,settle,face,paid]⟩

def inspect (f : File) : Bool :=
  Many.distinct (debts f) && Many.distinct ((journal f).map Item.uid) &&
  Many.distinct ((journal f).map Item.time) && Many.distinct (sent (payments f)) &&
  f.claims.all fun q => !isThing q || single f q

def Combined (f : File) : Prop :=
  Many.Distinct (debts f) ∧ Many.Distinct ((journal f).map Item.uid) ∧
  Many.Distinct ((journal f).map Item.time) ∧ Many.Distinct (sent (payments f)) ∧
  ∀ q ∈ f.claims, isThing q = true → Transfer f q

theorem inspect_iff (f) : inspect f = true ↔ Combined f := by
  have step (q : Book) : (!isThing q || single f q) = true ↔
      (isThing q = true → Transfer f q) := by
    cases isThing q <;> simp [single_iff]
  simp only [inspect,Combined,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true,step,and_assoc]

def Checked (f : File) := Combined f ∧ Verified (monetary f)

def close (f : File) : Option (Nat × Nat) :=
  if inspect f then Disposal.close (monetary f) else none

theorem cashRow {f : File} {q : Book}
    (m : q ∈ f.claims) (k : isThing q = false) : q ∈ (monetary f).claims :=
  List.mem_filter.mpr ⟨m,by simp [k]⟩

theorem Checked.item {f : File} (h : Checked f) {q : Book}
    (m : q ∈ f.claims) (k : isThing q = true) : Transfer f q :=
  h.1.2.2.2.2 q m k

theorem Checked.each {f : File} (h : Checked f) {q : Book} (m : q ∈ f.claims) :
    Record q ∧ (atClose q).extra = 0 ∧
    writeOff q .debtor f.c f.s f.noOther = some (atClose q).openAmount ∧
    decideCase q f.c f.s (.noException .debtor f.noOther) =
      some (vacant (atClose q).openAmount) := by
  cases k : isThing q with
  | false =>
    obtain ⟨l,w,d⟩ := Disposal.each _ h.2 q (cashRow m k)
    exact ⟨l.2.1,l.2.2.2.2.2,w,d⟩
  | true =>
    have a := h.item m k
    have c : Closed f.entry f.c f.s := h.2.2.2.1
    have no : f.noOther = .yes := h.2.2.2.2.1
    have w : writeOff q .debtor f.c f.s f.noOther = some (atClose q).openAmount := by
      simp [writeOff,records,a.record,a.1,Mortal.party,a.2.1,normal,c,no,rest]
    exact ⟨a.record,a.receipt.2.2,w,(ordinaryCase ..).mpr ⟨_,w,rfl⟩⟩

theorem Transfer.freeOfCash {f q i} (h : Transfer f q) (o : q.obligation.object = .thing i) :
    spent q.settled = 0 ∧ i ∈ sent q.settled := by
  obtain ⟨_,_,_,_,d,e,_,g,_⟩ := h
  have v := g.2.2.1.2.2.2.1.symm.trans o
  rw [e]
  exact ⟨by simp [spent,money,v],(sent_iff ..).mpr ⟨d,List.mem_cons_self ..,v⟩⟩

private theorem cashAmount {f q} (l : Line f q) :
    spent q.settled = (atClose q).credited := by
  obtain ⟨_,rec,_,_,obj,extra⟩ := l
  have eq (xs : List Act) (all : ∀ d ∈ xs, Qualifies q.obligation d ∧
      d.time.earlier q.entry.when = true) :
      spent xs = volume q.obligation q.entry.when xs := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨g,t⟩ := all d (List.mem_cons_self ..)
      have b : d.time.through q.entry.when = true := by simp [Moment.through,t]
      change money d + spent ds = _
      rw [volume,if_pos ⟨b,(direct_iff ..).mpr g⟩,ih (fun x m => all x (List.mem_cons_of_mem _ m))]
      simp [money,g.2.2.1.2.2.2.1.symm.trans obj]
  have bal : (atClose q).credited + (atClose q).extra =
      volume q.obligation q.entry.when q.settled := ((settle_iff ..).mp rfl).2.1
  rw [eq _ rec.2.2,← bal,extra,Nat.add_zero]

private theorem cashList (f : File) (qs : List Book)
    (all : ∀ q ∈ qs, Line f q) : spent (qs.bind Book.settled) = Order.given qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change spent (q.settled ++ qs.bind Book.settled) = (atClose q).credited + Order.given qs
    rw [spent_append,cashAmount (all q (List.mem_cons_self ..)),
      ih (fun x m => all x (List.mem_cons_of_mem _ m))]



theorem Checked.cashCost {f : File} (h : Checked f) :
    cost (monetary f) = spent (payments f) + capital f := by
  have all : ∀ q ∈ books (monetary f), Line (monetary f) q := h.2.2.2.2.2.2.2.2.1
  have eq (qs : List Book) (u : ∀ q ∈ qs, q ∈ f.claims) :
      spent ((qs ++ f.shifts.map Shift.book).bind Book.settled) =
        spent (((qs.filter fun q => !isThing q) ++ f.shifts.map Shift.book).bind Book.settled) := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      have tail := ih (fun x m => u x (List.mem_cons_of_mem _ m))
      rw [List.cons_append,List.filter]
      cases k : isThing q with
      | false =>
        simp only [Bool.not_false,if_true,List.cons_append]
        have add := congrArg (fun n => spent q.settled + n) tail
        exact (spent_append q.settled _).trans (add.trans (spent_append q.settled _).symm)
      | true =>
        obtain ⟨i,o⟩ := (isThing_iff ..).mp k
        have z := ((h.item (u _ (List.mem_cons_self ..)) k).freeOfCash o).1
        simp only [Bool.not_true,Bool.false_eq_true,if_false]
        exact (spent_append q.settled _).trans (by rw [z,Nat.zero_add]; exact tail)
  unfold cost payments
  rw [← cashList _ _ all]
  unfold books
  rw [eq f.claims (fun _ m => m)]
  rfl

private theorem closeBridge (f n r) : close f = some (n,r) ↔
    Combined f ∧ Disposal.close (monetary f) = some (n,r) := by
  unfold close
  rw [← inspect_iff]
  split <;> simp_all

theorem close_iff (f n r) :
    close f = some (n,r) ↔ Checked f ∧
      Order.given (monetary f).claims + n = Order.requested (monetary f).claims ∧
      spent (payments f) + capital f + r = f.cash := by
  rw [closeBridge,Disposal.close_iff,← and_assoc]
  change Checked f ∧ _ ↔ _
  apply and_congr_right
  intro h
  rw [h.cashCost]
  rfl



theorem beforeIssue (f r) : close f = some (0,r) ↔ Checked f ∧
    (∀ q ∈ f.claims, Received q.obligation q.entry.when q.settled q.obligation.units) ∧
    spent (payments f) + capital f + r = f.cash := by
  rw [closeBridge,Disposal.beforeIssue]
  constructor
  · rintro ⟨a,⟨v,b⟩,eq⟩
    have h : Checked f := ⟨a,v⟩
    rw [h.cashCost] at eq
    refine ⟨h,?_,eq⟩
    intro q m
    cases k : isThing q with
    | false => exact b q (cashRow m k)
    | true =>
      have t := h.item m k
      rw [t.2.2.2.1]
      exact t.receipt.1
  · rintro ⟨h,b,eq⟩
    rw [← h.cashCost] at eq
    exact ⟨h.1,⟨h.2,fun q m => b q (List.mem_filter.mp m).1⟩,eq⟩

theorem settledThing {f n r q i} (h : close f = some (n,r)) (m : q ∈ f.claims)
    (o : q.obligation.object = .thing i) :
    Received q.obligation f.entry.when q.settled 1 ∧
    (atClose q).openAmount = 0 ∧
    decideCase q f.c f.s (.noException .debtor f.noOther) = some ⟨.settled,none,0⟩ ∧
    spent q.settled = 0 ∧ i ∈ sent (payments f) := by
  have a := ((close_iff ..).mp h).1
  have t := a.item m ((isThing_iff ..).mpr ⟨i,o⟩)
  obtain ⟨u,v,_⟩ := t.receipt
  obtain ⟨z,k⟩ := t.freeOfCash o
  obtain ⟨d,m',e⟩ := (sent_iff ..).mp k
  rw [t.1] at u
  have j := (a.each m).2.2.2
  rw [v] at j
  exact ⟨u,v,j,z,(sent_iff ..).mpr
    ⟨d,Joint.collect.mpr ⟨q,Joint.append.mpr (.inl m),m'⟩,e⟩⟩

def OldDomain (f : File) := ∀ q ∈ f.claims, isThing q = false

theorem projection {f} (h : OldDomain f) : monetary f = f := by
  have eq (qs : List Book) (all : ∀ q ∈ qs, isThing q = false) :
      (qs.filter fun q => !isThing q) = qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp [List.filter, all _ (List.mem_cons_self ..),
        ih (fun x m => all x (List.mem_cons_of_mem _ m))]
  simp [monetary,eq _ h]

theorem oldFacts {f} (v : Verified f) : OldDomain f ∧ sent (payments f) = [] := by
  have all : ∀ q ∈ books f, Line f q := v.2.2.2.2.2.2.2.1
  constructor
  · intro q m
    have o := (all q (Joint.append.mpr (.inl m))).2.2.2.2.1
    simp [isThing,o]
  · cases eq : sent (payments f) with
    | nil => rfl
    | cons i ks =>
      have mem : i ∈ sent (payments f) := by rw [eq]; exact List.mem_cons_self ..
      obtain ⟨d,u,o⟩ := (sent_iff ..).mp mem
      obtain ⟨q,m,k⟩ := Joint.collect.mp u
      have l := all q m
      have g := (l.2.1.2.2 d k).1.2.2.1.2.2.2.1
      rw [l.2.2.2.2.1,o] at g
      cases g

theorem oldCombined {f} (v : Verified f) : Combined f := by
  obtain ⟨dom,nil⟩ := oldFacts v
  obtain ⟨_,_,_,_,a,b,c,_⟩ := v
  exact ⟨a,b,c,by rw [nil]; exact .nil,fun q m bad => by rw [dom q m] at bad; cases bad⟩

theorem oldClose {f} (domain : OldDomain f) : close f = Disposal.close f := by
  unfold close
  rw [projection domain]
  split
  · rfl
  · rename_i fail
    cases e : Disposal.close f with
    | none => rfl
    | some z =>
      obtain ⟨n,r⟩ := z
      exact False.elim (fail ((inspect_iff ..).mpr (oldCombined ((Disposal.close_iff ..).mp e).1)))

end Dogma.Windup.MixedClosing
