import Dogma.SurvivingLoss





set_option autoImplicit false

namespace Dogma.Accepted.SurvivingLoss

structure Purpose where
  claim : Key
  currency : Key
  deriving Repr, DecidableEq

structure Agreement where
  source : Key
  claim : Key
  debtor : Person
  creditor : Person
  deriving Repr, DecidableEq

structure Terms where
  mark : Key → Purpose
  stop : Option (Item Agreement)

abbrev Address := Deal × Key × Key
def address (q : Request) : Address :=
  (q.file.order.claim.deal,q.file.order.claim.key,q.record.damage.id)

def destination (m : Terms) (e : Wire) : Address :=
  (e.deal,e.what.debt,(m.mark e.uid).claim)

def applies (q : Request) (t : Moment) (c : Item Agreement) :=
  (c.deal,c.what.source,c.what.claim) == address q &&
  c.what.debtor == q.file.order.claim.debtor && c.what.creditor == q.file.order.claim.creditor &&
  q.record.damage.atTime.earlier c.time && c.time.through t

def Effective (q : Request) (t : Moment) (m : Terms) (c : Item Agreement) : Prop :=
  m.stop = some c ∧ (c.deal,c.what.source,c.what.claim) = address q ∧
  c.what.debtor = q.file.order.claim.debtor ∧ c.what.creditor = q.file.order.claim.creditor ∧
  q.record.damage.atTime.earlier c.time = true ∧ c.time.through t = true

def cutoff (q : Request) (t : Moment) (m : Terms) := m.stop.filter (applies q t)

theorem cutoff_iff (q t m c) : cutoff q t m = some c ↔ Effective q t m c := by
  unfold cutoff Effective
  cases m.stop <;> simp [Option.filter,applies,and_assoc]
  constructor
  · rintro ⟨a,b,d,h,j,rfl⟩
    exact ⟨rfl,a,b,d,h,j⟩
  · rintro ⟨rfl,a,b,d,h,j⟩
    exact ⟨a,b,d,h,j,rfl⟩



def counts (q : Request) (t : Moment) (m : Terms) (e : Wire) :=
  Accepted.relevant q.file t e && e.what.name == TypeOfSum.damages &&
  (m.mark e.uid).claim == q.record.damage.id &&
  (m.mark e.uid).currency == q.record.damage.currency &&
  q.record.damage.atTime.earlier e.time && decide (0 < e.what.paid) &&
  (cutoff q t m).all (fun c => e.time.earlier c.time)

def Counts (q : Request) (t : Moment) (m : Terms) (e : Wire) : Prop :=
  destination m e = address q ∧
  e.what.payer = q.file.order.claim.debtor ∧ e.what.recipient = q.file.order.claim.creditor ∧
  e.what.name = .damages ∧ (m.mark e.uid).currency = q.record.damage.currency ∧
  q.file.goods.act.time.earlier e.time = true ∧ q.record.damage.atTime.earlier e.time = true ∧
  e.time.through t = true ∧ 0 < e.what.paid ∧
  ∀ c, Effective q t m c → e.time.earlier c.time = true

theorem counts_iff (q t m e) : counts q t m e = true ↔ Counts q t m e := by
  have stop : (cutoff q t m).all (fun c => e.time.earlier c.time) = true ↔
      ∀ c, Effective q t m c → e.time.earlier c.time = true := by
    simp only [← cutoff_iff]
    cases cutoff q t m <;> simp [Option.all]
  simp only [counts,Counts,Accepted.relevant,address,destination,Bool.and_eq_true,
    beq_iff_eq,Prod.mk.injEq,decide_eq_true_eq,stop,and_assoc,and_left_comm,and_comm]

def rows (q : Request) (t : Moment) (m : Terms) :=
  q.file.awards.filter (counts q t m)

theorem row_iff (q t m e) : e ∈ rows q t m ↔ e ∈ q.file.awards ∧ Counts q t m e := by
  rw [rows,List.mem_filter,counts_iff]


inductive Collected (q : Request) (t : Moment) (m : Terms) : List Wire → Nat → Prop
  | nil : Collected q t m [] 0
  | take {e es n} : Counts q t m e → Collected q t m es n →
      Collected q t m (e::es) (e.what.paid + n)
  | skip {e es n} : ¬Counts q t m e → Collected q t m es n →
      Collected q t m (e::es) n

theorem collected_iff (q t m es n) :
    total (es.filter (counts q t m)) = n ↔ Collected q t m es n := by
  constructor
  · rintro rfl
    induction es with
    | nil => exact .nil
    | cons e es ih =>
      rw [List.filter_cons]
      split
      · next h => exact .take ((counts_iff ..).mp h) ih
      · next h => exact .skip (mt (counts_iff ..).mpr h) ih
  · intro h
    induction h with
    | nil => rfl
    | take h _ ih => rw [List.filter_cons,if_pos ((counts_iff ..).mpr h),total,ih]
    | skip h _ ih => rw [List.filter_cons,if_neg (mt (counts_iff ..).mp h),ih]



def clean (q : Request) (m : Terms) :=
  let f := q.file
  Trace.ordered f.awards && f.awards.all (fun e => e.uid != f.order.claim.source) &&
    m.stop.all fun c => c.uid != f.order.claim.source && c.uid != f.goods.act.uid &&
      c.uid != f.decision.uid && c.time != f.goods.act.time && c.time != f.decision.time &&
      f.awards.all (fun e => c.uid != e.uid && c.time != e.time)

def Clean (q : Request) (m : Terms) : Prop :=
  let f := q.file
  Trace.Admissible f.awards ∧ (∀ e ∈ f.awards, e.uid ≠ f.order.claim.source) ∧
    ∀ c, m.stop = some c → c.uid ≠ f.order.claim.source ∧ c.uid ≠ f.goods.act.uid ∧
      c.uid ≠ f.decision.uid ∧ c.time ≠ f.goods.act.time ∧ c.time ≠ f.decision.time ∧
      ∀ e ∈ f.awards, c.uid ≠ e.uid ∧ c.time ≠ e.time

theorem clean_iff (q m) : clean q m = true ↔ Clean q m := by
  unfold clean Clean
  cases m.stop <;> simp [Trace.ordered_iff,Option.all,List.all_eq_true,and_assoc]

def certified (q : Request) (t : Moment) (m : Terms) (b : Bond) :=
  clean q m && (rows q t m).all (fun e => e.what.fullAmount == b.units)

def Certified (q : Request) (t : Moment) (m : Terms) (b : Bond) : Prop :=
  Clean q m ∧ ∀ e ∈ q.file.awards, Counts q t m e → e.what.fullAmount = b.units

theorem certified_iff (q t m b) : certified q t m b = true ↔ Certified q t m b := by
  simp [certified,Certified,clean_iff,List.all_eq_true,row_iff]

structure Position where
  cash : Account
  released : Nat
  outstanding : Nat
  deriving Repr, DecidableEq

def position (q : Request) (t : Moment) (m : Terms) (b : Bond) : Position :=
  let a := settle b.units (total (rows q t m))
  if (cutoff q t m).isSome then ⟨a,a.openAmount,0⟩ else ⟨a,0,a.openAmount⟩

def Stated (q : Request) (t : Moment) (m : Terms) (b : Bond) (p : Position) : Prop :=
  (∃ n, Collected q t m q.file.awards n ∧ Balances b.units n p.cash) ∧
  p.released + p.outstanding = p.cash.openAmount ∧
  ((∃ c, Effective q t m c) → p.outstanding = 0) ∧
  ((¬∃ c, Effective q t m c) → p.released = 0)

theorem position_iff (q t m b p) : position q t m b = p ↔ Stated q t m b p := by
  have exactCash : (∃ n, Collected q t m q.file.awards n ∧ Balances b.units n p.cash) ↔
      settle b.units (total (rows q t m)) = p.cash := by
    simp only [← collected_iff,settle_iff,rows]
    exact ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩
  unfold Stated position
  rw [exactCash]
  simp only [← cutoff_iff]
  cases p with
  | mk a r u =>
    cases cutoff q t m <;> simp <;> intro h <;> rw [h] <;> omega

def account (q : Request) (t : Moment) (m : Terms) (b : Bond) : Option Position :=
  if certified q t m b then some (position q t m b) else none

theorem account_iff (q t m b p) :
    account q t m b = some p ↔ Certified q t m b ∧ Stated q t m b p := by
  simp [account,certified_iff,position_iff]

end Dogma.Accepted.SurvivingLoss
