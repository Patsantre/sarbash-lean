import Dogma.GuaranteeTrigger



set_option autoImplicit false

namespace Dogma.Guarantee.Call.Trigger.Fault





structure History where
  c : Context
  lot : Key
  found : Moment
  fixes : List (Item Key)
  fixesComplete : Evidence
  free : Evidence
  other : Other

def slice (c : Context) (u : Moment) := before {c with due := u}

def count (c : Context) (u : Moment) : Option Account :=
  if c.complete == Evidence.yes && Trace.ordered (slice c u)
  then some (balance c.debt u c.receipts) else none

theorem count_iff (c u a) : count c u = some a ↔
    c.complete = .yes ∧ Trace.Admissible (slice c u) ∧
    ∃ n, Received c.debt u c.receipts n ∧ Balances c.debt.units n a := by
  simp only [count, ← balance_iff, ← Trace.ordered_iff, ← and_assoc]
  split <;> simp_all


theorem at_cut (b : Bond) (u : Moment) (xs : List (Item Dogma.Delivery)) :
    volume b u (xs.filter (fun e => e.time.through u)) = volume b u xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases h : e.time.through u <;> simp [volume,h,ih]

theorem gap_iff (c : Context) (u t : Moment) :
    missing {c with due := u} t = .yes ↔ u.through t = true ∧
    ∃ a, count c u = some a ∧ 0 < a.openAmount := by
  rw [short]
  simp only [count_iff, ← balance_iff, ← received_iff, before, slice, at_cut]
  simp [← settle_iff,and_assoc]
  intros
  simp [settle]
  omega



inductive Phase where | deadline | current deriving DecidableEq, Repr

def pivot (c : Context) (t : Moment) : Phase → Moment
  | .deadline => c.due
  | .current => t

def delay (h : History) (t : Moment) (p : Phase) : Evidence :=
  if h.c.due.earlier t then
    match missing {h.c with due := pivot h.c t p} t with
    | .yes => h.free
    | e => e
  else .no

def Late (h : History) (t : Moment) (p : Phase) :=
  h.c.due.earlier t = true ∧ h.free = .yes ∧
  ∃ a, count h.c (pivot h.c t p) = some a ∧ 0 < a.openAmount

theorem delay_iff (h t p) : delay h t p = .yes ↔ Late h t p := by
  unfold delay Late
  cases v : h.c.due.earlier t with
  | false => simp
  | true =>
    have w : (pivot h.c t p).through t = true := by
      cases p <;> simp [pivot,Moment.through,v]
    have g := gap_iff h.c (pivot h.c t p) t
    simp only [w, true_and] at g
    rw [← g]
    cases missing {h.c with due := pivot h.c t p} t <;> simp

theorem caught_up (h : History) (t : Moment) (a b : Account)
    (d : h.c.due.earlier t = true) (f : h.free = .yes)
    (x : count h.c h.c.due = some a) (y : count h.c t = some b)
    (old : 0 < a.openAmount) (now : b.openAmount = 0) :
    delay h t .deadline = .yes ∧ delay h t .current = .no := by
  refine ⟨(delay_iff ..).mpr ⟨d,f,a,x,old⟩, ?_⟩
  obtain ⟨k,o,n,r,z⟩ := (count_iff ..).mp y
  have ord := (Trace.ordered_iff _).mpr o
  have e : h.c.debt.units ≤ volume h.c.debt t h.c.receipts := by
    rw [(received_iff ..).mpr r]
    unfold Balances at z
    omega
  change Trace.ordered (before {h.c with due := t}) = true at ord
  have eq : paid {h.c with due := t} = volume h.c.debt t h.c.receipts := at_cut ..
  simp only [delay,d,if_true,pivot,missing,ord,eq]
  simp [Moment.through,k,Nat.not_lt_of_ge e]

def points (h : History) (t : Moment) :=
  (slice h.c t).any fun e =>
    e.uid == h.lot && h.c.debt.direct e && h.found.inside e.time t

def Observed (h : History) (t : Moment) :=
  ∃ e ∈ h.c.receipts, e.uid = h.lot ∧ Qualifies h.c.debt e ∧
    e.time.through h.found = true ∧ h.found.through t = true

theorem points_iff (h t) : points h t = true ↔ Observed h t := by
  simp only [points,slice,before,List.any_eq_true,List.mem_filter,Bool.and_eq_true,
    beq_iff_eq,direct_iff,Moment.inside,Observed,and_assoc]
  constructor
  · rintro ⟨e,i,_,a⟩
    exact ⟨e,i,a⟩
  · rintro ⟨e,i,a,q,u,v⟩
    refine ⟨e,i,?_,a,q,u,v⟩
    simp only [Moment.through_iff] at u v ⊢
    omega

private theorem positive (b : Bond) (t : Moment) (xs : List (Item Dogma.Delivery))
    (e : Item Dogma.Delivery) (i : e ∈ xs) (d : b.direct e = true)
    (u : e.time.through t = true) : 0 < volume b t xs := by
  induction xs with
  | nil => cases i
  | cons a xs ih =>
    rw [volume]
    rcases List.mem_cons.mp i with rfl | j
    · have n := ((direct_iff ..).mp d).2.2.2
      rw [if_pos ⟨u,d⟩]
      omega
    · have := ih j
      omega



def quality (h : History) (t : Moment) :=
  bad {h.c with due := t, qualityDefect := if points h t then h.c.qualityDefect else .unknown} t

def Defective (h : History) (t : Moment) :=
  h.c.complete ≠ .conflict ∧ Trace.Admissible (slice h.c t) ∧
  Observed h t ∧ h.c.qualityDefect = .yes

theorem quality_iff (h t) : quality h t = .yes ↔ Defective h t := by
  rw [quality,bad_iff]
  have refl : t.through t = true := by simp [Moment.through]
  simp only [refl,true_and,Defective,← points_iff,slice,paid,before,at_cut]
  cases a : points h t with
  | false => simp
  | true =>
    obtain ⟨e,i,_,q,u,v⟩ := (points_iff ..).mp a
    have k : e.time.through t = true := by
      simp only [Moment.through_iff] at u v ⊢
      omega
    have pos := positive _ _ _ _ i ((direct_iff ..).mpr q) k
    simp [pos]

theorem deadline_bridge (h : History) (t : Moment) (d : h.c.due.through t = true)
    (a : Observed h h.c.due) : quality h h.c.due = bad h.c t := by
  simp only [quality,(points_iff ..).mpr a,if_true]
  change bad h.c h.c.due = _
  simp [bad,d,show h.c.due.through h.c.due = true by simp [Moment.through]]

theorem too_early (h : History) (t : Moment) (e : Item Dogma.Delivery)
    (ord : Trace.Admissible (slice h.c t)) (i : e ∈ slice h.c t)
    (id : e.uid = h.lot) (early : h.found.earlier e.time = true) :
    quality h t ≠ .yes := by
  intro y
  have a := (quality_iff ..).mp y
  obtain ⟨b,m,v,q,u,w⟩ := a.2.2.1
  have j : b ∈ slice h.c t := by
    refine List.mem_filter.mpr ⟨m,?_⟩
    change b.time.through t = true
    simp only [Moment.through_iff] at u w ⊢
    omega
  have s := Trace.unique_id ord j i (v.trans id.symm)
  subst b
  simp only [Moment.before_iff,Moment.through_iff] at early u
  omega



theorem single_quality (h : History) (e : Item Dogma.Delivery) (t : Moment)
    (full : h.c.complete = .yes) (one : h.c.receipts = [e])
    (id : e.uid = h.lot) (q : Qualifies h.c.debt e) :
    quality h t = if e.time.through t then
        (if h.found.inside e.time t then h.c.qualityDefect else .unknown)
      else .no := by
  have d := (direct_iff ..).mpr q
  have n := q.2.2.2
  have tt : t.through t = true := by simp [Moment.through]
  cases tm : e.time.through t <;>
    simp [quality,bad,paid,points,slice,before,one,full,tm,tt,Trace.ordered,id,volume,d,n]



theorem late_shipment (h : History) (e : Item Dogma.Delivery) (t : Moment)
    (full : h.c.complete = .yes) (one : h.c.receipts = [e])
    (id : e.uid = h.lot) (q : Qualifies h.c.debt e) (all : e.what.units = h.c.debt.units)
    (late : h.c.due.earlier e.time = true) (byCall : e.time.through t = true)
    (free : h.free = .yes) :
    count h.c h.c.due = some ⟨0,h.c.debt.units,0⟩ ∧
    count h.c t = some ⟨h.c.debt.units,0,0⟩ ∧
    delay h t .deadline = .yes ∧ delay h t .current = .no ∧
    bad h.c t = .no ∧ quality h h.c.due = .no ∧
    quality h t = (if h.found.inside e.time t then h.c.qualityDefect else .unknown) := by
  have d := (direct_iff ..).mpr q
  have n : 0 < h.c.debt.units := all ▸ q.2.2.2
  have passed : h.c.due.earlier t = true := by
    simp only [Moment.through_iff,Moment.before_iff] at late byCall ⊢
    omega
  have absent : e.time.through h.c.due = false := by
    cases a : e.time.through h.c.due with
    | false => rfl
    | true =>
      simp only [Moment.through_iff,Moment.before_iff] at late a
      omega
  have x : count h.c h.c.due = some ⟨0,h.c.debt.units,0⟩ := by
    simp [count,full,slice,before,one,absent,Trace.ordered,balance,volume,settle]
  have y : count h.c t = some ⟨h.c.debt.units,0,0⟩ := by
    simp [count,full,slice,before,one,byCall,Trace.ordered,balance,volume,settle,d,all]
  obtain ⟨u,v⟩ := caught_up h t _ _ passed free x y n rfl
  refine ⟨x,y,u,v,?_,?_,?_⟩
  · have ok : h.c.due.through t = true := by simp [Moment.through,passed]
    simp [bad,ok,full,before,one,absent,paid,Trace.ordered,volume]
  · rw [single_quality h e _ full one id q,absent]; rfl
  · rw [single_quality h e _ full one id q,byCall]; rfl

end Dogma.Guarantee.Call.Trigger.Fault
