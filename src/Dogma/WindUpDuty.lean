import Dogma.WindupReach





set_option autoImplicit false
namespace Dogma.Windup.Duty

structure Sheet where
  opening : Entry
  finish : Option Entry
  currency : Key
  assets : Nat
  debts : List Bond
  acts : List (Item Delivery)
  complete : Evidence

def visible (f : Sheet) (c : Moment) := f.acts.filter (fun x => x.time.through c)

def closing (f : Sheet) (c : Moment) : Option Entry :=
  f.finish.bind fun e => if e.when.through c then some e else none

theorem closing_iff (f c e) :
    closing f c = some e ↔ f.finish = some e ∧ e.when.through c = true := by
  cases h : f.finish <;> simp [closing,h]
  next a => cases k : a.when.through c <;> simp [k] <;> rintro rfl <;> simp_all

theorem open_iff (f c) :
    closing f c = none ↔ ∀ e, f.finish = some e → c.earlier e.when = true := by
  cases h : f.finish with
  | none => simp [closing,h]
  | some e =>
    simp [closing,h,← Bool.not_eq_true,Moment.through_iff,Moment.before_iff]
    omega

def cost (xs : List (Item Delivery)) := xs.foldr (fun x n => x.what.units + n) 0

def startOK (f : Sheet) (c s : Moment) :=
  let a := f.opening
  a.kind == .starting && a.proof == .yes && a.when.through c &&
    a.when.through a.known && a.known.through s && c.through s && f.complete == .yes &&
    Many.distinct (f.debts.map Bond.key) &&
    f.debts.all fun b => b.debtor == a.entity && b.creditor != b.debtor &&
      b.object == .money f.currency && b.conduct == .doAct && decide (0 < b.units)

def Started (f : Sheet) (c s : Moment) :=
  let a := f.opening
  a.kind = .starting ∧ a.proof = .yes ∧ a.when.through c = true ∧
    a.when.through a.known = true ∧ a.known.through s = true ∧ c.through s = true ∧
    f.complete = .yes ∧ Many.Distinct (f.debts.map Bond.key) ∧
    ∀ b ∈ f.debts, b.debtor = a.entity ∧ b.creditor ≠ b.debtor ∧
      b.object = .money f.currency ∧ b.conduct = .doAct ∧ 0 < b.units

theorem start_iff (f c s) : startOK f c s = true ↔ Started f c s := by
  simp [startOK,Started,Many.distinct_iff,List.all_eq_true,and_assoc]

def finishOK (f : Sheet) (c s : Moment) :=
  match closing f c with
  | none => true
  | some e =>
    e.kind == Kind.liquidation && e.entity == f.opening.entity && e.id != f.opening.id &&
    f.opening.when.earlier e.when && status e c s == Step.ended &&
    (visible f c).all fun x => x.time.earlier e.when && x.uid != e.id

def Finished (f : Sheet) (c s : Moment) :=
  ∀ e, closing f c = some e →
    e.kind = .liquidation ∧ e.entity = f.opening.entity ∧ e.id ≠ f.opening.id ∧
    f.opening.when.earlier e.when = true ∧ Closed e c s ∧
    ∀ x ∈ visible f c, x.time.earlier e.when = true ∧ x.uid ≠ e.id

theorem finish_iff (f c s) : finishOK f c s = true ↔ Finished f c s := by
  cases h : closing f c <;> simp [finishOK,Finished,h,completed,List.all_eq_true,and_assoc]

def check (f : Sheet) (c s : Moment) :=
  let xs := visible f c
  startOK f c s && finishOK f c s && Trace.ordered xs &&
    xs.all (fun x => f.opening.when.through x.time && x.uid != f.opening.id &&
      f.debts.any (fun b => b.direct x)) &&
    decide (cost xs ≤ f.assets) &&
    f.debts.all (fun b => decide (volume b c f.acts ≤ b.units))

structure Facts (f : Sheet) (c s : Moment) : Prop where
  started : Started f c s
  finish : Finished f c s
  order : Trace.Admissible (visible f c)
  proper : ∀ x ∈ visible f c, f.opening.when.through x.time = true ∧
    x.uid ≠ f.opening.id ∧ ∃ b ∈ f.debts, Qualifies b x
  budget : cost (visible f c) ≤ f.assets
  limit : ∀ b ∈ f.debts, ∃ n, Received b c f.acts n ∧ n ≤ b.units

theorem check_iff (f c s) : check f c s = true ↔ Facts f c s := by
  simp only [check,Bool.and_eq_true,start_iff,finish_iff,Trace.ordered_iff,
    List.all_eq_true,List.any_eq_true,direct_iff,bne_iff_ne,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,z,o,p,b,h⟩
    exact ⟨a,z,o,p,b,fun d m => ⟨_,(received_iff ..).mp rfl,h d m⟩⟩
  intro h
  refine ⟨h.started,h.finish,h.order,h.proper,h.budget,?_⟩
  intro d m
  obtain ⟨n,r,k⟩ := h.limit d m
  rwa [(received_iff ..).mpr r]

variable {f : Sheet} {c s : Moment} {b : Bond}

theorem Started.debt (a : Started f c s) (m : b ∈ f.debts) :
    b.debtor = f.opening.entity ∧ b.creditor ≠ b.debtor ∧
    b.object = .money f.currency ∧ b.conduct = .doAct ∧ 0 < b.units :=
  a.2.2.2.2.2.2.2.2 b m

theorem Facts.bound (a : Facts f c s) (m : b ∈ f.debts) : volume b c f.acts ≤ b.units := by
  obtain ⟨n,r,k⟩ := a.limit b m
  rwa [(received_iff ..).mpr r]

theorem withinCash (b : Bond) (c : Moment) (xs : List (Item Delivery)) :
    volume b c xs ≤ cost (xs.filter fun x => x.time.through c) := by
  unfold cost
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases h : x.time.through c <;> simp [volume,List.filter,h]
    · exact ih
    split <;> omega



structure Row where
  paid : Nat
  gap : Nat
  duty : Option Bond
  deriving Repr, DecidableEq

def Row.satisfied (r : Row) := r.gap == 0

def row (f : Sheet) (c : Moment) (b : Bond) : Row :=
  let a := balance b c f.acts
  ⟨a.credited, a.openAmount,
    if (closing f c).isNone && decide (0 < a.openAmount)
    then some {b with units := a.openAmount} else none⟩

def inspect (f : Sheet) (c s : Moment) (b : Bond) :=
  if check f c s && decide (b ∈ f.debts) then some (row f c b) else none



def Accounted (f : Sheet) (c : Moment) (b : Bond) (r : Row) :=
  Received b c f.acts r.paid ∧ r.paid + r.gap = b.units ∧
  (if closing f c = none ∧ r.paid < b.units
   then r.duty = some {b with units := r.gap} else r.duty = none)

theorem row_eq (a : Facts f c s) (m : b ∈ f.debts) (r : Row) :
    row f c b = r ↔ Accounted f c b r := by
  have k := a.bound m
  have lt : 0 < b.units - volume b c f.acts ↔ volume b c f.acts < b.units := by omega
  cases r with
  | mk p g d =>
    simp only [row,balance,settle,Nat.min_eq_right k,Row.mk.injEq,Accounted,
      ← received_iff,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq,lt]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      refine ⟨rfl,by omega,?_⟩
      split <;> simp_all only [if_pos,if_neg]
    rintro ⟨rfl,h,u⟩
    have hg : g = b.units - volume b c f.acts := by omega
    subst g
    refine ⟨rfl,rfl,?_⟩
    split at u <;> rename_i v <;> simp [v,u]

theorem inspect_iff (f c s b r) :
    inspect f c s b = some r ↔ Facts f c s ∧ b ∈ f.debts ∧ Accounted f c b r := by
  simp [inspect,check_iff,and_assoc]
  exact fun a m => row_eq a m r

theorem duty_iff (a : Facts f c s) (m : b ∈ f.debts) (d : Bond) :
    (row f c b).duty = some d ↔
    (∀ e, f.finish = some e → c.earlier e.when = true) ∧
      ∃ n, Received b c f.acts n ∧ n < b.units ∧ d = {b with units := b.units - n} := by
  have k := a.bound m
  simp only [row,balance,settle,← open_iff,← received_iff,exists_eq_left,
    Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq]
  by_cases p : volume b c f.acts < b.units
  · have g : 0 < b.units - volume b c f.acts := by omega
    cases closing f c <;> simp [p,g,eq_comm]
  have g : b.units - volume b c f.acts = 0 := by omega
  simp [g,p]

theorem satisfaction_iff (a : Facts f c s) (m : b ∈ f.debts) :
    (row f c b).satisfied = true ↔ Received b c f.acts b.units := by
  have k := a.bound m
  simp only [Row.satisfied,row,balance,settle,beq_iff_eq,← received_iff]
  omega



theorem beforeFirst (a : Started f c s) (o : closing f c = none)
    (empty : visible f c = []) :
    ∀ b ∈ f.debts, inspect f c s b = some ⟨0,b.units,some b⟩ := by
  have zero (b : Bond) : volume b c f.acts = 0 := by
    have v := withinCash b c f.acts
    change _ ≤ cost (visible f c) at v
    rw [empty] at v
    exact Nat.eq_zero_of_le_zero v
  have ok : Facts f c s := by
    refine ⟨a,by simp [Finished,o],by rw [empty]; exact .nil,by simp [empty],
      by rw [empty]; exact Nat.zero_le _,fun b _ => ⟨0,(received_iff ..).mp (zero b),Nat.zero_le _⟩⟩
  intro b m
  refine (inspect_iff ..).mpr ⟨ok,m,(received_iff ..).mp (zero b),Nat.zero_add _,?_⟩
  simp [o,(a.debt m).2.2.2.2]

theorem deficit (a : Facts f c s) (m : b ∈ f.debts) (short : f.assets < b.units) :
    (row f c b).satisfied = false ∧ b.units - f.assets ≤ (row f c b).gap := by
  have spent : volume b c f.acts ≤ f.assets := Nat.le_trans (withinCash ..) a.budget
  rw [← Bool.not_eq_true,satisfaction_iff a m,← received_iff]
  simp only [row,balance,settle]
  omega

end Dogma.Windup.Duty
