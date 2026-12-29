import Dogma.PlaceReleaseAgreement
import Dogma.EventKeys
import Dogma.FaultyReturn

set_option autoImplicit false




namespace Dogma.Redress.Release.Later
open Accepted (TypeOfSum entries parts total)
abbrev Wire := Item Accepted.Sum

structure Bill where
  id : Key
  kind : TypeOfSum
  face : Nat
  deriving DecidableEq, Repr

structure Sheet where
  bills : List Bill
  tag : Key → TypeOfSum → Key

def owns (s : Sheet) (b : Bill) (w : Wire) :=
  s.tag w.uid w.what.name == b.id && w.what.name == b.kind

def rows (s : Sheet) (f : Accepted.File) (t : Moment) (b : Bill) :=
  (parts f t b.kind).filter fun e => s.tag e.uid b.kind == b.id

theorem row_iff (s f t b e) : e ∈ rows s f t b ↔
    e ∈ entries f t ∧ s.tag e.uid e.what.name = b.id ∧ e.what.name = b.kind := by
  simp only [rows,Accepted.parts,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨m,k⟩,a⟩
    exact ⟨m,k.symm ▸ a,k⟩
  · rintro ⟨m,a,k⟩
    exact ⟨⟨m,k⟩,k ▸ a⟩

def matched (s : Sheet) (f : Accepted.File) (t : Moment) :=
  !s.bills.isEmpty && EventKeys.distinct (s.bills.map Bill.id) &&
  (entries f t).all fun w => s.bills.any fun b =>
    owns s b w && w.what.fullAmount == b.face && decide (0 < b.face)

def Assigned (s : Sheet) (f : Accepted.File) (t : Moment) :=
  s.bills ≠ [] ∧ EventKeys.Unique (s.bills.map Bill.id) ∧
  ∀ e ∈ entries f t, ∃ b ∈ s.bills, e ∈ rows s f t b ∧
    e.what.fullAmount = b.face ∧ 0 < b.face

theorem matched_iff (s f t) : matched s f t = true ↔ Assigned s f t := by
  have ne (xs : List Bill) : xs.isEmpty = false ↔ xs ≠ [] := by cases xs <;> simp [List.isEmpty]
  simp only [matched,Assigned,Bool.and_eq_true,Bool.not_eq_true',ne,EventKeys.distinct_iff,
    List.all_eq_true,List.any_eq_true,owns,beq_iff_eq,decide_eq_true_eq,row_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun w => ?_
  exact forall_congr' fun hw => by simp only [hw,true_and]

theorem uniqueBill {bs : List Bill} (u : EventKeys.Unique (bs.map Bill.id))
    {b c : Bill} (hb : b ∈ bs) (hc : c ∈ bs) (eq : b.id = c.id) : b = c := by
  induction bs with
  | nil => cases hb
  | cons a bs ih =>
    cases u with
    | add fresh tail =>
      rcases List.mem_cons.mp hb with rfl|m
      · rcases List.mem_cons.mp hc with rfl|n
        · rfl
        · exact False.elim (fresh (List.mem_map.mpr ⟨_,n,eq.symm⟩))
      rcases List.mem_cons.mp hc with rfl|n
      · exact False.elim (fresh (List.mem_map.mpr ⟨_,m,eq⟩))
      exact ih tail m n



theorem onePayment {s : Sheet} {f : Accepted.File} {t u : Moment}
    (ok : Assigned s f t) (tr : Trace.Admissible f.awards)
    {b c : Bill} {w z : Wire} (hb : b ∈ s.bills) (hc : c ∈ s.bills)
    (hw : w ∈ rows s f t b) (hz : z ∈ rows s f u c) (eq : w.uid = z.uid) :
    w = z ∧ b = c := by
  obtain ⟨a,k,_⟩ := (row_iff ..).mp hw
  obtain ⟨d,l,_⟩ := (row_iff ..).mp hz
  have same := Trace.unique_id tr (List.mem_filter.mp a).1 (List.mem_filter.mp d).1 eq
  subst z
  exact ⟨rfl,uniqueBill ok.2.1 hb hc (k.symm.trans l)⟩

def receivedOn (s : Sheet) (f : Accepted.File) (t : Moment) (b : Bill) :=
  total (rows s f t b)

def later (s : Sheet) (f : Accepted.File) (t : Moment) (b : Bill) :=
  (rows s f t b).filter fun e => f.decision.time.earlier e.time

theorem later_iff (s f t b w) : w ∈ later s f t b ↔
    w ∈ f.awards ∧ w.deal = f.order.claim.deal ∧ w.what.debt = f.order.claim.key ∧
    w.what.payer = f.order.claim.debtor ∧ w.what.recipient = f.order.claim.creditor ∧
    f.goods.act.time.earlier w.time = true ∧ w.time.through t = true ∧
    w.what.name = b.kind ∧ s.tag w.uid b.kind = b.id ∧ f.decision.time.earlier w.time = true := by
  simp only [later,rows,List.mem_filter,beq_iff_eq,Accepted.part_iff,and_assoc]

private theorem divide (d : Moment) (xs : List Wire) :
    total xs = total (xs.filter fun e => e.time.through d) +
      total (xs.filter fun e => d.earlier e.time) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have splitTime : d.earlier e.time = !e.time.through d := by
      rw [Bool.eq_iff_iff,Bool.not_eq_true',Bool.eq_false_iff,Moment.before_iff,Ne,Moment.through_iff]
      omega
    cases h : e.time.through d <;>
      simp only [total,List.filter_cons,splitTime,h,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true] <;> omega

private theorem filters (xs : List Wire) (p q : Wire → Bool) :
    (xs.filter p).filter q = xs.filter (fun x => p x && q x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons,h,ih]

theorem splitMoney (s f t b) (h : f.decision.time.through t = true) :
    receivedOn s f t b = receivedOn s f f.decision.time b + total (later s f t b) := by
  unfold receivedOn later
  rw [divide f.decision.time (rows s f t b)]
  have eq : ((rows s f t b).filter fun e => e.time.through f.decision.time) =
      rows s f f.decision.time b := by
    simp only [rows,Accepted.parts,Accepted.entries,filters]
    apply congrArg (fun p => List.filter p f.awards)
    funext e
    have g : e.time.through f.decision.time = true → e.time.through t = true := by
      simp only [Moment.through_iff] at h ⊢
      omega
    by_cases k : e.time.through f.decision.time = true
    · simp [Accepted.relevant,k,g k]
    · simp [Accepted.relevant,Bool.eq_false_iff.mpr k]
  rw [eq]

structure Line where
  bill : Bill
  initial : Account
  added : Nat
  current : Account
  deriving DecidableEq, Repr

def statement (s : Sheet) (f : Accepted.File) (t : Moment) :=
  s.bills.map fun b => Line.mk b
    (settle b.face (receivedOn s f f.decision.time b)) (total (later s f t b))
    (settle b.face (receivedOn s f t b))

theorem statement_iff (s f t z) : z ∈ statement s f t ↔
    z.bill ∈ s.bills ∧ Balances z.bill.face (receivedOn s f f.decision.time z.bill) z.initial ∧
    z.added = total (later s f t z.bill) ∧ Balances z.bill.face (receivedOn s f t z.bill) z.current := by
  cases z
  simp only [statement,List.mem_map,Line.mk.injEq,← settle_iff]
  constructor
  · rintro ⟨b,m,rfl,rfl,rfl,rfl⟩
    exact ⟨m,rfl,rfl,rfl⟩
  · rintro ⟨m,a,b,c⟩
    exact ⟨_,m,rfl,a,b.symm,c⟩

theorem conserved (s f t z) (h : f.decision.time.through t = true) (m : z ∈ statement s f t) :
    z.initial.credited + z.initial.extra + z.added = z.current.credited + z.current.extra ∧
    z.current.openAmount = z.initial.openAmount - z.added := by
  obtain ⟨_,⟨a,b,c⟩,d,⟨i,j,k⟩⟩ := (statement_iff ..).mp m
  have := splitMoney s f t z.bill h
  omega

def settled (s : Sheet) (f : Accepted.File) (t : Moment) :=
  s.bills.any (fun b => decide (0 < b.face)) &&
  s.bills.all fun b => (settle b.face (receivedOn s f t b)).openAmount == 0

def Full (s : Sheet) (f : Accepted.File) (t : Moment) :=
  (∃ b ∈ s.bills, 0 < b.face) ∧ ∀ b ∈ s.bills, b.face ≤ receivedOn s f t b

theorem settled_iff (s f t) : settled s f t = true ↔ Full s f t := by
  simp [settled,Full,List.any_eq_true,List.all_eq_true,exhausted_iff]

def positiveKind (s : Sheet) (k : TypeOfSum) :=
  s.bills.any fun b => b.kind == k && decide (0 < b.face)

def both (s : Sheet) (f : Accepted.File) (t : Moment) :=
  positiveKind s .penalty && positiveKind s .damages && settled s f t

def BothPaid (s : Sheet) (f : Accepted.File) (t : Moment) :=
  (∃ b ∈ s.bills, b.kind = .penalty ∧ 0 < b.face) ∧
  (∃ b ∈ s.bills, b.kind = .damages ∧ 0 < b.face) ∧ Full s f t

theorem both_iff (s f t) : both s f t = true ↔ BothPaid s f t := by
  simp only [both,positiveKind,BothPaid,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,
    decide_eq_true_eq,settled_iff,and_assoc]

theorem carried (s f t) (h : f.decision.time.through t = true) (a : Full s f f.decision.time) :
    Full s f t := by
  refine ⟨a.1,fun b m => ?_⟩
  rw [splitMoney s f t b h]
  exact Nat.le_trans (a.2 b m) (Nat.le_add_right ..)

end Dogma.Redress.Release.Later
