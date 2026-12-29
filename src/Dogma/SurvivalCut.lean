import Dogma.SurvivingLossReview



set_option autoImplicit false
namespace Dogma.Accepted.SurvivalCut
open SurvivingLoss Redress



def window (q : Request) (t : Moment) (m : Terms) (e : Wire) :=
  e.what.name == .damages && e.what.debt == q.file.order.claim.key &&
  q.record.damage.atTime.earlier e.time && (cutoff q t m).all (fun c => e.time.earlier c.time)

def pays (q : Request) (t : Moment) (m : Terms) (e : Wire) :=
  let b := q.file.order.claim
  window q t m e && e.deal == b.deal && e.what.payer == b.debtor &&
    e.what.recipient == b.creditor && (m.mark e.uid).claim == q.record.damage.id &&
    (m.mark e.uid).currency == q.record.damage.currency && e.time.through t &&
    decide (0 < e.what.paid)

def Payment (q : Request) (t : Moment) (m : Terms) (e : Wire) : Prop :=
  destination m e = address q ∧ e.what.name = .damages ∧
  e.what.payer = q.file.order.claim.debtor ∧ e.what.recipient = q.file.order.claim.creditor ∧
  (m.mark e.uid).currency = q.record.damage.currency ∧ 0 < e.what.paid ∧
  q.record.damage.atTime.earlier e.time = true ∧ e.time.through t = true ∧
  ∀ c, Effective q t m c → e.time.earlier c.time = true

theorem pays_iff (q t m e) : pays q t m e = true ↔ Payment q t m e := by
  have stop : (cutoff q t m).all (fun c => e.time.earlier c.time) = true ↔
      ∀ c, Effective q t m c → e.time.earlier c.time = true := by
    simp only [← cutoff_iff]
    cases cutoff q t m <;> simp [Option.all]
  simp only [pays,window,Payment,destination,address,Prod.mk.injEq,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,stop,and_assoc,and_left_comm,and_comm]

theorem old_iff (q t m e) : counts q t m e = true ↔
    Payment q t m e ∧ q.file.goods.act.time.earlier e.time = true := by
  rw [counts_iff]
  simp only [Counts,Payment,and_assoc,and_left_comm,and_comm]

def receipts (q : Request) (t : Moment) (m : Terms) :=
  q.file.awards.filter (pays q t m)

inductive PaidIn (q : Request) (t : Moment) (m : Terms) : List Wire → Nat → Prop
  | nil : PaidIn q t m [] 0
  | add {e es n} : Payment q t m e → PaidIn q t m es n →
      PaidIn q t m (e :: es) (e.what.paid + n)
  | omit {e es n} : ¬ Payment q t m e → PaidIn q t m es n → PaidIn q t m (e :: es) n

theorem paidIn_iff (q t m es n) :
    total (es.filter (pays q t m)) = n ↔ PaidIn q t m es n := by
  induction es generalizing n with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons e es ih =>
    rw [List.filter_cons]
    by_cases h : Payment q t m e
    · rw [if_pos ((pays_iff ..).mpr h),total]
      constructor
      · rintro rfl; exact .add h ((ih _).mp rfl)
      · intro u
        cases u with
        | add _ k => rw [(ih _).mpr k]
        | omit j _ => exact (j h).elim
    · rw [if_neg (mt (pays_iff ..).mp h),ih]
      constructor
      · exact .omit h
      · intro u
        cases u with
        | add j _ => exact (h j).elim
        | omit _ k => exact k

def allocation (face paid : Nat) (stop : Bool) : Position :=
  let a := settle face paid
  if stop then ⟨a,a.openAmount,0⟩ else ⟨a,0,a.openAmount⟩

def ledger (q : Request) (t : Moment) (m : Terms) (b : Bond) : Option Position :=
  let es := receipts q t m
  if clean q m && es.all (fun e => e.what.fullAmount == b.units) then
    some (allocation b.units (total es) (cutoff q t m).isSome)
  else none

def Verified (q : Request) (t : Moment) (m : Terms) (b : Bond) : Prop :=
  Clean q m ∧ ∀ e ∈ q.file.awards, Payment q t m e → e.what.fullAmount = b.units

def Statement (q : Request) (t : Moment) (m : Terms) (b : Bond) (p : Position) : Prop :=
  (∃ n, PaidIn q t m q.file.awards n ∧ Balances b.units n p.cash) ∧
  p.released + p.outstanding = p.cash.openAmount ∧
  ((∃ c, Effective q t m c) → p.outstanding = 0) ∧
  ((¬ ∃ c, Effective q t m c) → p.released = 0)

theorem ledger_iff (q t m b p) : ledger q t m b = some p ↔
    Verified q t m b ∧ Statement q t m b p := by
  have alloc : allocation b.units (total (receipts q t m)) (cutoff q t m).isSome = p ↔
      Statement q t m b p := by
    simp only [Statement,← paidIn_iff,← settle_iff,← cutoff_iff,exists_eq_left',receipts]
    cases p
    cases cutoff q t m <;> simp [allocation] <;> intro h <;> rw [h] <;> omega
  unfold receipts at alloc
  simp [ledger,alloc,Verified,clean_iff,receipts,List.all_eq_true,List.mem_filter,pays_iff,and_assoc]



def review (q : Request) (t : Moment) (m : Terms) : Option Answer :=
  (assess q t).map fun (s,v,o) => (s,v,o.map fun b => (b,ledger q t m b))

theorem projection (q t m) : (review q t m).map forget = assess q t := by
  unfold review
  cases assess q t with
  | none => rfl
  | some z => obtain ⟨s,v,_|b⟩ := z <;> rfl

theorem outside (q t m) : review q t m = none ↔ ¬Scope q t := by
  simp [review,SurvivingLoss.outside_iff]

theorem unproved (q t m s v) : review q t m = some (s,v,none) ↔
    s = .ended ∧ Scope q t ∧ Verdict q t v ∧ ¬∃ b, Title q t v b := by
  rw [← noAward_iff,review]
  cases assess q t with
  | none => simp
  | some z => obtain ⟨a,w,_|b⟩ := z <;> simp

theorem issued (q t m s v b r) : review q t m = some (s,v,some (b,r)) ↔
    assess q t = some (s,v,some b) ∧ ledger q t m b = r := by
  constructor
  · intro h
    have k := projection q t m
    rw [h] at k
    have g : assess q t = some (s,v,some b) := k.symm
    rw [review,g] at h
    exact ⟨g,by simpa using h⟩
  · rintro ⟨h,rfl⟩
    rw [review,h]
    rfl

theorem disputed (q t m s v b) : review q t m = some (s,v,some (b,none)) ↔
    s = .ended ∧ Scope q t ∧ Title q t v b ∧ ¬Verified q t m b := by
  rw [issued,award_iff]
  simp [ledger,Verified,receipts,clean_iff,List.all_eq_true,List.mem_filter,pays_iff,and_assoc]

theorem review_iff (q t m s v b p) : review q t m = some (s,v,some (b,some p)) ↔
    s = .ended ∧ Scope q t ∧ Title q t v b ∧ Verified q t m b ∧ Statement q t m b p := by
  rw [issued,award_iff,ledger_iff,and_assoc,and_assoc]

theorem cash {q t m s v b p} (h : review q t m = some (s,v,some (b,some p))) :
    p = allocation b.units (total (receipts q t m)) (cutoff q t m).isSome ∧
    p.cash.credited + p.cash.extra = total (receipts q t m) ∧
    p.cash.credited + p.released + p.outstanding = b.units ∧
    p.released + p.outstanding = b.units - total (receipts q t m) := by
  have a := ((issued ..).mp h).2
  simp only [ledger] at a
  split at a
  · cases a
    refine ⟨rfl,?_⟩
    cases (cutoff q t m).isSome <;> simp [allocation,settle] <;> omega
  · cases a

theorem live_iff {q t m s v b p} (h : review q t m = some (s,v,some (b,some p))) (c) :
    current b p = some c ↔ total (receipts q t m) < b.units ∧
      (¬∃ a, Effective q t m a) ∧ {b with units := b.units - total (receipts q t m)} = c := by
  rw [(cash h).1]
  simp only [← cutoff_iff]
  have pos (x y : Nat) : 0 < x - y ↔ y < x := by omega
  cases cutoff q t m <;> simp [allocation,current,settle,pos]

theorem closed_iff {q t m s v b p} (h : review q t m = some (s,v,some (b,some p))) :
    current b p = none ↔ b.units ≤ total (receipts q t m) ∨ ∃ c, Effective q t m c := by
  rw [(cash h).1]
  simp only [← cutoff_iff]
  cases cutoff q t m <;> simp [allocation,current,settle] <;> omega


theorem agrees {q : Request} {t m}
    (after : ∀ e ∈ q.file.awards, Payment q t m e → q.file.goods.act.time.earlier e.time = true) :
    review q t m = evaluate q t m := by
  have same (es : List Wire) (sub : ∀ e ∈ es, e ∈ q.file.awards) :
      es.filter (pays q t m) = es.filter (counts q t m) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have eq : pays q t m e = counts q t m e := by
        apply Bool.eq_iff_iff.mpr
        rw [pays_iff,old_iff]
        exact ⟨fun h => ⟨h,after e (sub e (by simp)) h⟩,And.left⟩
      rw [List.filter_cons,List.filter_cons,eq,ih (fun w hw => sub w (by simp [hw]))]
  have eq : receipts q t m = rows q t m := same _ (fun _ u => u)
  have a (b) : ledger q t m b = account q t m b := by
    unfold ledger
    rw [eq]
    rfl
  simp only [review,evaluate,a]



def tape (q : Request) (t : Moment) (m : Terms) :=
  (q.file.awards.filter (window q t m)).map (transfer m)

theorem exactRow {q t s v b} (a : SurvivingLoss.assess q t = some (s,v,some b)) (m e) :
    pays q t m e = true ↔ window q t m e = true ∧
      e.time.through t = true ∧ b.direct (transfer m e) = true := by
  obtain ⟨_,_,d,c,obj,_,_,deal,_,id⟩ := distinctRight a
  have mode : b.conduct = .doAct := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ((award_iff ..).mp a).2.2
    rfl
  simp only [pays,Bond.direct,transfer,mode,d,c,obj,deal,id,Bool.and_eq_true,beq_iff_eq,
    Object.money.injEq,true_and,and_assoc,and_left_comm,and_comm]

private theorem mapped (m : Terms) {xs : List Wire} (h : Trace.Admissible xs) :
    Trace.Admissible (xs.map (transfer m)) := by
  induction h with
  | nil => exact .nil
  | cons e es _ sep ih =>
    refine .cons _ _ ih ?_
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact sep w hw




def Compatible (q : Request) (t : Moment) (m : Terms) (b : Bond) (keep : Wire → Bool) :=
  ∀ e ∈ q.file.awards, e.time.through t = true → b.direct (transfer m e) = true →
    ((keep e = true ∧ q.record.damage.atTime.through e.time = true) ↔ window q t m e = true)

theorem demandWith {q t m s v b p} (h : review q t m = some (s,v,some (b,some p)))
    {keep} (ok : Compatible q t m b keep) :
    Redress.demand q.fault.breach t q.record.damage true
      ((q.file.awards.filter keep).map (transfer m)) = some (p.released + p.outstanding) := by
  have a := ((issued ..).mp h).1
  obtain ⟨_,scope,title,cert,_⟩ := (review_iff ..).mp h
  obtain ⟨_,_,_,_,i,k,eq⟩ := title
  have fresh : q.record.damage.id ≠ q.fault.breach.debt.key := by rw [scope.2.2.1]; exact k
  have g := (Redress.cause _ _ _ true b).mpr ⟨i,rfl,fresh,eq⟩
  have amount (es : List Wire) (sub : ∀ e ∈ es, e ∈ q.file.awards) :
      volume b t (((es.filter keep).map (transfer m)).filter
        (fun e => q.record.damage.atTime.through e.time)) = total (es.filter (pays q t m)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have row : pays q t m e = true ↔ keep e = true ∧
          q.record.damage.atTime.through (transfer m e).time = true ∧
          (transfer m e).time.through t = true ∧ b.direct (transfer m e) = true := by
        rw [exactRow a]
        constructor
        · rintro ⟨w,u,j⟩
          obtain ⟨x,y⟩ := (ok e (sub _ (by simp)) u j).mpr w
          exact ⟨x,y,u,j⟩
        · rintro ⟨x,y,u,j⟩
          exact ⟨(ok e (sub _ (by simp)) u j).mp ⟨x,y⟩,u,j⟩
      specialize ih (fun w hw => sub w (by simp [hw]))
      simp only [List.filter_cons,row]
      by_cases u : keep e = true
      · rw [if_pos u,List.map_cons,List.filter_cons]
        by_cases j : q.record.damage.atTime.through (transfer m e).time = true
        · rw [if_pos j,volume,ih]
          by_cases x : (transfer m e).time.through t = true ∧ b.direct (transfer m e) = true
          · rw [if_pos x,if_pos ⟨u,j,x⟩,total]; rfl
          · rw [if_neg x,if_neg (fun r => x r.2.2),Nat.zero_add]
        · rw [if_neg j,if_neg (fun r => j r.2.1),ih]
      · rw [if_neg u,if_neg (fun r => u r.1),ih]
  exact (Redress.demand_iff ..).mpr ⟨b,g,mapped m (Trace.ordered_subset cert.1.1 keep),
    _,(received_iff ..).mp (amount _ (fun _ w => w)),(cash h).2.2.2.symm⟩

theorem demandBridge {q t m s v b p} (h : review q t m = some (s,v,some (b,some p))) :
    Redress.demand q.fault.breach t q.record.damage true (tape q t m) =
      some (p.released + p.outstanding) := by
  apply demandWith h
  intro e _ _ _
  refine ⟨And.left,fun w => ⟨w,?_⟩⟩
  simp only [window,Bool.and_eq_true] at w
  simp [Moment.through,w.1.2]

theorem rawDemand {q t m s v b p} (h : review q t m = some (s,v,some (b,some p)))
    (ok : ∀ e ∈ q.file.awards, q.record.damage.atTime.through e.time = true →
      e.time.through t = true → b.direct (transfer m e) = true → window q t m e = true) :
    Redress.demand q.fault.breach t q.record.damage true (q.file.awards.map (transfer m)) =
      some (p.released + p.outstanding) := by
  have idFilter (xs : List Wire) : xs.filter (fun _ => true) = xs := by
    induction xs <;> simp_all only [List.filter_cons,true_and,if_true,List.filter_nil]
  rw [← idFilter q.file.awards]
  apply demandWith h
  intro e he u z
  refine ⟨fun w => ok e he w.2 u z,fun w => ⟨rfl,?_⟩⟩
  simp only [window,Bool.and_eq_true] at w
  simp [Moment.through,w.1.2]

theorem separateGoods {q t m s v b p} (h : review q t m = some (s,v,some (b,some p)))
    {k} (thing : q.file.order.claim.object = .thing k) :
    b.direct q.file.goods.act = false ∧
    volume q.file.order.claim t (q.file.awards.map (transfer m)) = 0 := by
  have g := ((review_iff ..).mp h).2.1.1.1.2.1
  have j := (distinctRight ((issued ..).mp h).1).1
  refine ⟨by simp [Bond.direct,g,Ne.symm j],?_⟩
  generalize q.file.awards = xs
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,volume,if_neg,Nat.zero_add,ih]
    simp [Bond.direct,thing,transfer]




theorem demand_iff (q t m s v b n) (live : ¬ ∃ c, Effective q t m c) :
    (∃ p, review q t m = some (s,v,some (b,some p)) ∧ p.outstanding = n) ↔
      s = .ended ∧ Scope q t ∧ Title q t v b ∧ Verified q t m b ∧
      Redress.demand q.fault.breach t q.record.damage true (tape q t m) = some n := by
  have same (p) (h : review q t m = some (s,v,some (b,some p))) :
      Redress.demand q.fault.breach t q.record.damage true (tape q t m) = some p.outstanding := by
    have z := ((review_iff ..).mp h).2.2.2.2.2.2.2 live
    rw [demandBridge h,z,Nat.zero_add]
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨u,w,g,a,_⟩ := (review_iff ..).mp h
    exact ⟨u,w,g,a,same p h⟩
  · rintro ⟨u,w,g,a,d⟩
    have j := (award_iff ..).mpr ⟨u,w,g⟩
    cases k : ledger q t m b with
    | none =>
      have bad := (disputed ..).mp ((issued ..).mpr ⟨j,k⟩)
      exact (bad.2.2.2 a).elim
    | some p =>
      have h := (issued ..).mpr ⟨j,k⟩
      exact ⟨p,h,Option.some.inj ((same p h).symm.trans d)⟩




theorem oneCut {q t m s v b p e}
    (h : review q t m = some (s,v,some (b,some p)))
    (one : q.file.awards = [e]) (paid : Payment q t m e)
    (live : ¬ ∃ c, Effective q t m c)
    (u : Moment) (after : q.record.damage.atTime.through u = true) :
    Redress.demand q.fault.breach u q.record.damage true [transfer m e] =
      some (if e.time.through u then p.outstanding else b.units) := by
  have yes := (pays_iff ..).mpr paid
  obtain ⟨_,_,pay⟩ := (exactRow ((issued ..).mp h).1 m e).mp yes
  obtain ⟨_,sc,g,_,st⟩ := (review_iff ..).mp h
  obtain ⟨_,_,_,_,⟨kind,dates,j⟩,k,eq⟩ := g
  have time := (Bool.and_eq_true ..).mp dates
  have fresh : q.record.damage.id ≠ q.fault.breach.debt.key := by rw [sc.2.2.1]; exact k
  have causeAt : Redress.consequence q.fault.breach u q.record.damage true = some b :=
    (Redress.cause ..).mpr ⟨⟨kind,(Bool.and_eq_true ..).mpr ⟨time.1,after⟩,j⟩,rfl,fresh,eq⟩
  have link := paid.2.2.2.2.2.2.1
  have seen : q.record.damage.atTime.through (transfer m e).time = true := by
    change q.record.damage.atTime.through e.time = true
    simp [Moment.through,link]
  have val := (cash h).2.2.2
  simp [receipts,one,yes,total,st.2.2.2 live] at val
  have tr : Trace.ordered [transfer m e] = true := rfl
  simp only [Redress.demand,causeAt,bind,Option.bind, tr,if_true,List.filter_cons,
    seen,List.filter_nil,volume,pay,and_true,val]
  by_cases a : e.time.through u = true <;> simp [transfer,a]

end Dogma.Accepted.SurvivalCut
