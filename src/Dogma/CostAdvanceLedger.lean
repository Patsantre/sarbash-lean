import Dogma.CostAdvanceStage
import Dogma.Demand
set_option autoImplicit false

namespace Dogma.Cession.Cost.Advance




inductive Mode where | solidary | shares | sole | debtor
  deriving DecidableEq, Repr

structure Ask where
  stage : Stage
  claimant : Person
  targets : List Person
  unit : Key
  units : Nat
  mode : Mode
  deriving DecidableEq, Repr

inductive Act where
  | request (q : Ask)
  | receipt (d : Delivery)
  deriving DecidableEq, Repr
structure Note where
  sale : Move
  line : Key
  act : Act
  deriving DecidableEq, Repr
abbrev Row := Item Note
abbrev Journal := List Row



def attributed (f : Facts) (k : Key) (t : Moment) (e : Row) (d : Delivery) :=
  let m := f.event.move
  e.what.line == k && m.date.earlier e.time && e.time.through t &&
    matchesPay f ⟨e.uid,e.deal,e.time,.paid e.what.sale d⟩ e.what.sale d &&
    (d.giver == m.old || d.giver == m.next) && decide (0 < d.units)

def ReceiptFor (f : Facts) (k : Key) (t : Moment) (e : Row) (d : Delivery) :=
  let m := f.event.move
  e.what.act = .receipt d ∧ e.what.line = k ∧ m.date.earlier e.time = true ∧
    e.time.through t = true ∧ e.deal = m.deal ∧ e.what.sale = m ∧
    d.forKey = m.id ∧ d.recipient = m.debtor ∧ d.object = .money f.unit ∧
    (d.giver = m.old ∨ d.giver = m.next) ∧ 0 < d.units

def contribution (f : Facts) (k : Key) (t : Moment) (e : Row) :=
  match e.what.act with
  | .request _ => 0
  | .receipt d => if attributed f k t e d then d.units else 0

theorem contribution_iff (f k t e n) :
    (contribution f k t e = n ∧ 0 < n) ↔ ∃ d, ReceiptFor f k t e d ∧ d.units = n := by
  cases h : e.what.act with
  | request q => simp [contribution,h,ReceiptFor]; omega
  | receipt d =>
    have ok : attributed f k t e d = true ↔ ReceiptFor f k t e d := by
      simp [attributed,ReceiptFor,h,matchesPay,and_assoc]
      intro _ _ _ _ v _ _ _ _
      rw [v]
    simp only [contribution,h]
    constructor
    · rintro ⟨a,b⟩
      split at a
      · rename_i z
        exact ⟨d,ok.mp z,a⟩
      · omega
    · rintro ⟨d',g,rfl⟩
      have eq := Act.receipt.inj (h.symm.trans g.1)
      subst d'
      rw [if_pos (ok.mpr g)]
      exact ⟨rfl,g.2.2.2.2.2.2.2.2.2.2⟩

def received (f : Facts) (k : Key) (t : Moment) : Journal → Nat
  | [] => 0
  | e::es => contribution f k t e + received f k t es



inductive Accounts (f : Facts) (k : Key) (t : Moment) : Journal → Nat → Prop
  | nil : Accounts f k t [] 0
  | paid {e es n d} (h : ReceiptFor f k t e d) (tail : Accounts f k t es n) :
      Accounts f k t (e::es) (d.units + n)
  | skip {e es n} (h : ¬ ∃ d, ReceiptFor f k t e d) (tail : Accounts f k t es n) :
      Accounts f k t (e::es) n

theorem uncredited (f k t e) : contribution f k t e = 0 ↔ ¬ ∃ d, ReceiptFor f k t e d := by
  constructor
  · rintro h ⟨d,a⟩
    have b := (contribution_iff ..).mpr ⟨d,a,rfl⟩
    omega
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨d,a,_⟩ := (contribution_iff ..).mp ⟨rfl,p⟩
    exact h ⟨d,a⟩

theorem received_iff (f k t es n) :
    received f k t es = n ↔ Accounts f k t es n := by
  constructor
  · rintro rfl
    induction es with
    | nil => exact .nil
    | cons e es ih =>
      by_cases h : ∃ d, ReceiptFor f k t e d
      · obtain ⟨d,a⟩ := h
        rw [received,((contribution_iff ..).mpr ⟨d,a,rfl⟩).1]
        exact .paid a ih
      · rw [received,(uncredited ..).mpr h,Nat.zero_add]
        exact .skip h ih
  · intro g
    induction g with
    | nil => rfl
    | paid a _ ih =>
      rw [received,((contribution_iff ..).mpr ⟨_,a,rfl⟩).1,ih]
    | skip h _ ih => rw [received,(uncredited ..).mpr h,Nat.zero_add,ih]

theorem append (f k t) (xs ys : Journal) :
    received f k t (xs ++ ys) = received f k t xs + received f k t ys := by
  induction xs with
  | nil => simp [received]
  | cons e xs ih => simp [received,ih,Nat.add_assoc]

theorem onlyLetter (f k t xs e ys q) (h : e.what.act = Act.request q) :
    received f k t (xs ++ e::ys) = received f k t (xs ++ ys) := by
  simp [append,received,contribution,h]

theorem exclusive {f k j t u xs e r} (ordered : Trace.Admissible xs)
    (a : e ∈ xs) (b : r ∈ xs) (same : e.uid = r.uid)
    (x : 0 < contribution f k t e) (y : 0 < contribution f j u r) :
    k = j ∧ e = r := by
  have eq := Trace.unique_id ordered a b same
  obtain ⟨_,p,_⟩ := (contribution_iff ..).mp ⟨rfl,x⟩
  obtain ⟨_,q,_⟩ := (contribution_iff ..).mp ⟨rfl,y⟩
  exact ⟨p.2.1.symm.trans (eq ▸ q.2.1),eq⟩



def settle (f : Facts) (k : Key) (t : Moment) (xs : Journal) (n : Nat) :=
  pay f.event.move f.unit n (received f k t xs) 0

def Reconciled (f : Facts) (k : Key) (t : Moment) (xs : Journal) (n : Nat) (z : Balance) :=
  z.move = f.event.move ∧ z.unit = f.unit ∧ z.base = n ∧ z.offset + z.openSum = n ∧
  Accounts f k t xs (z.offset + z.excess) ∧ (z.openSum = 0 ∨ z.excess = 0)

theorem settle_iff (f k t xs n z) :
    settle f k t xs n = z ↔ Reconciled f k t xs n z := by
  simp only [settle,pay_iff,Calculated,Reconciled,Nat.add_zero,← received_iff,
    eq_comm (a:=received f k t xs)]



def joint (k : Key) (z : Balance) : Plural.Passive.Debt :=
  ⟨⟨⟨⟨z.move.old,[z.move.next]⟩,⟨z.move.debtor,[]⟩,.another⟩,k,
    z.move.deal,z.move.id,.assignment,.money z.unit,z.base⟩,{statutory := true}⟩

def addressed (k : Key) (z : Balance) (q : Ask) :=
  q.mode == .solidary && q.claimant == z.move.debtor && q.unit == z.unit &&
  Plural.Passive.demand (joint k z) z.openSum q.targets q.units

def PartiesFor (m : Move) (unit : Key) (q : Ask) :=
  q.mode = .solidary ∧ q.claimant = m.debtor ∧ q.unit = unit ∧
  q.targets ≠ [] ∧ Many.Distinct q.targets ∧
  (∀ p ∈ q.targets, p = m.old ∨ p = m.next)

theorem addressed_iff (k z q) (sep : z.move.old ≠ z.move.next)
    (one : z.move.old ≠ z.move.debtor) (two : z.move.next ≠ z.move.debtor)
    (bound : z.openSum ≤ z.base) :
    addressed k z q = true ↔ PartiesFor z.move z.unit q ∧ 0 < q.units ∧ q.units ≤ z.openSum := by
  have ready (pos : 0 < z.base) : Plural.Passive.Ready (joint k z) := by
    rw [← Plural.Passive.ready_iff]
    simp [Plural.Passive.ready,Plural.JointDuty.determined,Plural.JointDuty.applies,
      Plural.JointDuty.direct,Plural.wellFormed,joint,Plural.File.side,
      Parties.Side.plural,Parties.Side.ids,Parties.Side.member,Many.distinct,sep,
      Ne.symm sep,Ne.symm one,Ne.symm two,pos,List.isEmpty]
  simp only [addressed,Bool.and_eq_true,beq_iff_eq,Plural.Passive.demand_iff,
    Plural.Passive.Available,PartiesFor]
  have ids (p : Person) : p ∈ (joint k z).file.group.payers.ids ↔
      p = z.move.old ∨ p = z.move.next := by simp [joint,Parties.Side.ids]
  simp only [ids,and_assoc]
  constructor
  · rintro ⟨a,b,c,_,d,e,h,p,u⟩
    exact ⟨a,b,c,d,e,h,p,u⟩
  · rintro ⟨a,b,c,d,e,h,p,u⟩
    exact ⟨a,b,c,ready (by omega),d,e,h,p,u⟩

theorem cap_iff (v f t k xs n q) (c : Covers v f t) :
    addressed k (settle f k t xs n) q = true ↔
      PartiesFor f.event.move f.unit q ∧ 0 < q.units ∧ received f k t xs + q.units ≤ n := by
  obtain ⟨⟨_,d⟩,_⟩ := c
  obtain ⟨_,_,⟨_,_,_,_,a,b,g⟩,_⟩ := d
  rw [addressed_iff k (settle f k t xs n) q a g (Ne.symm b) (by simp [settle,pay]; omega)]
  simp only [settle,pay,Nat.add_zero]
  constructor
  · rintro ⟨r,p,u⟩; exact ⟨r,p,by omega⟩
  · rintro ⟨r,p,u⟩; exact ⟨r,p,by omega⟩

theorem singleton (v f t k xs n q p) (c : Covers v f t)
    (s : q.targets = [p]) (mode : q.mode = Mode.solidary) :
    addressed k (settle f k t xs n) q =
    demand (settle f k t xs n) q.claimant p q.unit q.units := by
  apply Bool.eq_iff_iff.mpr
  rw [cap_iff v _ _ _ _ _ _ c,demand_iff]
  simp [PartiesFor,s,mode,← Many.distinct_iff,Many.distinct,settle,pay]
  constructor
  · rintro ⟨⟨a,b,d⟩,g,h⟩; exact ⟨a,d,b,g,by omega⟩
  · rintro ⟨a,d,b,g,h⟩; exact ⟨⟨a,b,d⟩,g,by omega⟩



theorem afterOne (v f t k xs n q e d) (c : Covers v f t) (got : ReceiptFor f k t e d) :
    addressed k (settle f k t (xs ++ [e]) n) q = true ↔
    PartiesFor f.event.move f.unit q ∧ 0 < q.units ∧
      received f k t xs + d.units + q.units ≤ n := by
  have h := ((contribution_iff ..).mpr ⟨d,got,rfl⟩).1
  simp [cap_iff v _ _ _ _ _ _ c,append,received,h]

theorem released (v f t k xs n e d) (c : Covers v f t) (got : ReceiptFor f k t e d)
    (full : n ≤ received f k t xs + d.units) :
    ∀ q, addressed k (settle f k t (xs ++ [e]) n) q = false := by
  intro q
  rw [← Bool.not_eq_true,afterOne v _ _ _ _ _ _ _ _ c got]
  rintro ⟨_,p,g⟩
  omega

theorem monotone (f k t u xs) (later : t.through u = true) :
    received f k t xs ≤ received f k u xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons e xs ih =>
    apply Nat.add_le_add _ ih
    by_cases h : 0 < contribution f k t e
    · obtain ⟨d,r,a⟩ := (contribution_iff ..).mp ⟨rfl,h⟩
      obtain ⟨i,j,g,y,p⟩ := r
      have seen : e.time.through u = true := by
        simp only [Moment.through_iff] at y later ⊢
        omega
      have b := ((contribution_iff f k u e d.units).mpr ⟨d,⟨i,j,g,seen,p⟩,rfl⟩).1
      exact Nat.le_of_eq (a.symm.trans b.symm)
    · omega



theorem rebase (f l t u xs v w a n)
    (early : amountAt v w f l t .advance = some a)
    (late : amountAt v w f l u .incurred = some n) :
    t.earlier u = true ∧ amountAt v w f l u .advance = none ∧
    (settle f l.key u xs n).openSum = n - received f l.key u xs ∧
    (settle f l.key u xs n).excess = received f l.key u xs - n ∧
    ∀ q, addressed l.key (settle f l.key u xs n) q = true →
      received f l.key t xs + q.units ≤ n := by
  have a' := beforeSpending early
  obtain ⟨_,_,c,_,b,h,_⟩ := (amount_iff ..).mp late
  have time : t.earlier u = true := by
    obtain ⟨_,_,_,_,_,i,j⟩ := h
    simp only [Moment.before_iff,Moment.through_iff] at a' i j ⊢
    omega
  refine ⟨time,noOverlap ((confirmed_iff ..).mpr h) v w,rfl,rfl,?_⟩
  intro q ok
  have bound := ((cap_iff _ _ _ _ _ _ _ c).mp ok).2.2
  have le := monotone f l.key t u xs (by simp [Moment.through,time])
  omega

end Dogma.Cession.Cost.Advance
