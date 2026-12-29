import Dogma.SuretyFeeExchange





set_option autoImplicit false
namespace Dogma.SuretyFee
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)
open PactMotive (Reward External Ready Outcome)

abbrev Tape := List (Item Delivery)



def others (f : File) (p : Plan) (xs : Tape) :=
  xs.filter (fun e => e.deal != f.lender.deal && e.deal != p.price.deal)

theorem others_iff (f p xs e) :
    e ∈ others f p xs ↔ e ∈ xs ∧ e.deal ≠ f.lender.deal ∧ e.deal ≠ p.price.deal := by
  simp [others,List.mem_filter]

def relevant (f : File) (e : Item Delivery) :=
  (date f.doc).through e.time &&
  f.lender.rows.any (fun r => decide (0 < r.duty.units) && r.duty.direct e)

def aligned (f : File) (p : Plan) (t : Moment) (xs : Tape) :=
  Trace.ordered xs && xs.filter p.price.direct == p.paid &&
  xs.all fun e =>
    e.uid != p.delivered.uid && e.time != p.delivered.time && e.time.through t &&
    (e.deal != p.price.deal || p.price.direct e) &&
    (e.deal != f.lender.deal || relevant f e)

def Aligned (f : File) (p : Plan) (t : Moment) (xs : Tape) : Prop :=
  Trace.Admissible xs ∧ xs.filter p.price.direct = p.paid ∧
  ∀ e ∈ xs, e.uid ≠ p.delivered.uid ∧ e.time ≠ p.delivered.time ∧ e.time.through t = true ∧
    (e.deal ≠ p.price.deal ∨ Qualifies p.price e) ∧
    (e.deal ≠ f.lender.deal ∨ (date f.doc).through e.time = true ∧
      ∃ r ∈ f.lender.rows, 0 < r.duty.units ∧ Qualifies r.duty e)

theorem aligned_iff (f p t xs) : aligned f p t xs = true ↔ Aligned f p t xs := by
  simp [aligned,Aligned,relevant,Trace.ordered_iff,List.all_eq_true,List.any_eq_true,
    direct_iff,and_assoc]

theorem debt_projection (b : Bond) (t : Moment) (xs : Tape) :
    volume b t (xs.filter b.direct) = volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases k : b.direct e <;> simp [List.filter,k,volume,ih]

theorem principal (f p t xs) (h : Aligned f p t xs) :
    volume p.price t xs = volume p.price t p.paid := by
  rw [← h.2.1,debt_projection]



theorem disjoint (f p) (h : Consistent f p) (r) (m : r ∈ f.lender.rows)
    (e) (k : Qualifies r.duty e) : ¬ Qualifies p.price e := by
  intro u
  have deal := (h.2.2.2.1 r m).1
  exact h.2.1 (deal.symm.trans (k.1.symm.trans u.1))

theorem skip_reward (f p) (h : Consistent f p) (r) (m : r ∈ f.lender.rows)
    (e) (k : Qualifies r.duty e) (t xs) :
    volume p.price t (e :: xs) = volume p.price t xs := by
  simp [volume,direct_iff,disjoint f p h r m e k]



def received (f : File) (t : Moment) (xs : Tape) : Nat :=
  match f.lender.cash with
  | none => 0
  | some r => volume r.duty t xs

def Paid (f : File) (t : Moment) (xs : Tape) (n : Nat) : Prop :=
  match f.lender.cash with
  | none => n = 0
  | some r => Received r.duty t xs n

theorem received_iff (f t xs n) : received f t xs = n ↔ Paid f t xs n := by
  cases k : f.lender.cash <;> simp [received,Paid,k,Dogma.received_iff,eq_comm (a := n)]



def separate (f : File) (p : Plan) (t : Moment) (xs : Tape) (x : Option Reward) :=
  (PactMotive.outside f.doc p t x).filter (fun u => decide (u.payment ∈ others f p xs))

def OtherReward (f : File) (p : Plan) (t : Moment) (xs : Tape)
    (x : Option Reward) (u : Reward) :=
  x = some u ∧ External f.doc p t u ∧ u.payment ∈ xs ∧
  u.payment.deal ≠ f.lender.deal ∧ u.payment.deal ≠ p.price.deal

theorem separate_iff (f p t xs x u) :
    separate f p t xs x = some u ↔ OtherReward f p t xs x u := by
  unfold separate OtherReward
  rw [← and_assoc,← PactMotive.outside_iff,← others_iff]
  cases k : PactMotive.outside f.doc p t x with
  | none => simp [Option.filter]
  | some v =>
    by_cases eq : v = u
    · subst v; simp [Option.filter]
    · simp [Option.filter,eq]

structure Report where
  terms : Findings
  side : Option (List Nat)
  cashReceived : Nat
  otherTransfers : Tape
  externalReward : Option Reward
  balance : Bool × Receipts.View
  deriving Repr, DecidableEq



def run (f : File) (p : Plan) (t : Moment) (xs : Tape) (x : Option Reward := none) :
    Option Report :=
  if consistent f p && aligned f p t xs then
    (PactMotive.creditor f.doc p t).map fun v =>
      ⟨findings f p,fee f.doc,received f t xs,others f p xs,separate f p t xs x,v⟩
  else none

def Admissible (f : File) (p : Plan) (t : Moment) (xs : Tape) :=
  Ready f.doc p t ∧ Consistent f p ∧ Aligned f p t xs

def Facts (f : File) (p : Plan) (t : Moment) (xs : Tape) (x : Option Reward) (z : Report) : Prop :=
  Admissible f p t xs ∧ Reading f p z.terms ∧ fee f.doc = z.side ∧
  Paid f t xs z.cashReceived ∧ others f p xs = z.otherTransfers ∧
  (∀ u, z.externalReward = some u ↔ OtherReward f p t xs x u) ∧
  Outcome f.doc p t z.balance.1 z.balance.2

theorem run_iff (f p t xs x z) : run f p t xs x = some z ↔ Facts f p t xs x z := by
  obtain ⟨a,s,n,other,u,b,v⟩ := z
  simp only [run,Facts,Admissible,Option.map_eq_some',Report.mk.injEq,← received_iff,
    ← separate_iff]
  have ext : (∀ y, u = some y ↔ separate f p t xs x = some y) ↔
      separate f p t xs x = u := by
    cases u <;> cases separate f p t xs x <;> simp [eq_comm]
    constructor
    · intro h
      exact (h _).mpr rfl
    · intro e; rw [e]; simp
  rw [ext]
  split
  · rename_i h
    obtain ⟨c,l⟩ := (Bool.and_eq_true ..).mp h
    rw [consistent_iff] at c
    rw [aligned_iff] at l
    simp only [Option.map_eq_some',Report.mk.injEq]
    constructor
    · rintro ⟨_,old,rfl,rfl,rfl,rfl,rfl,rfl⟩
      obtain ⟨r,o⟩ := (PactMotive.creditor_iff ..).mp old
      exact ⟨⟨r,c,l⟩,(findings_iff f p t ⟨r.1,c⟩ _).mp rfl,rfl,rfl,rfl,rfl,o⟩
    · rintro ⟨⟨r,_,_⟩,a',s',n',other',u',o⟩
      exact ⟨_,(PactMotive.creditor_iff ..).mpr ⟨r,o⟩,
        (findings_iff f p t ⟨r.1,c⟩ _).mpr a',s',n',other',u',rfl⟩
  · rename_i h
    exact iff_of_false (fun e => nomatch e)
      (fun y => h ((Bool.and_eq_true ..).mpr
        ⟨(consistent_iff ..).mpr y.1.2.1,(aligned_iff ..).mpr y.1.2.2⟩))

theorem runnable_iff (f p t xs x) :
    (∃ z, run f p t xs x = some z) ↔ Admissible f p t xs := by
  constructor
  · rintro ⟨z,e⟩
    exact ((run_iff ..).mp e).1
  · rintro ⟨r,c,l⟩
    obtain ⟨b,v,k⟩ := (PactMotive.ready_iff ..).mpr r
    simp [run,consistent_iff,aligned_iff,c,l,k]

theorem side_iff (f p t xs x z) (h : run f p t xs x = some z) (n) :
    (∃ ns, z.side = some ns ∧ n ∈ ns) ↔
      ∃ a, f.doc.side = some a ∧ PactMotive.Share f.doc p a n := by
  obtain ⟨⟨r,_,_⟩,_,s,_⟩ := (run_iff ..).mp h
  rw [← s]
  cases k : f.doc.side <;> simp [fee,k,PactMotive.side_iff _ _ _ r.1]




def activated (f : File) (p : Plan) (t : Moment) (xs : Tape) (b : Bool) (r : Row) :=
  check f p t && aligned f p t xs && decide (r ∈ f.lender.rows) &&
  Exchange.Dependency.opens r.duty (undertaking f p) r.gate xs t b

theorem activated_iff (f p t xs b r) :
    activated f p t xs b r = true ↔
      Agreed f p t ∧ Aligned f p t xs ∧ r ∈ f.lender.rows ∧ Varies r ∧
      ∃ n, Received r.duty t xs n ∧
        Exchange.Dependency.test b (min r.duty.units n) r.gate = true := by
  simp only [activated,Exchange.Dependency.opens,Bool.and_eq_true,check_iff,aligned_iff,
    decide_eq_true_eq,Trace.ordered_iff,← Dogma.received_iff,and_assoc]
  apply and_congr_right
  intro ok
  apply and_congr_right
  intro tape
  apply and_congr_right
  intro mem
  simp only [← influenced_iff f p t ok r mem,influenced,tape.1,true_and,exists_eq_left']



theorem claim_iff (f p t xs x q) :
    (∃ z, run f p t xs x = some z ∧ z.balance.2.request = some q) ↔
       Admissible f p t xs ∧ OwesUnder f.doc p t q := by
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨a,_,_,_,_,_,out⟩ := (run_iff ..).mp h
    exact ⟨a,(out.2.2 q).mp k⟩
  · rintro ⟨a,d⟩
    obtain ⟨z,h⟩ := (runnable_iff f p t xs x).mpr a
    obtain ⟨_,_,_,_,_,_,out⟩ := (run_iff ..).mp h
    exact ⟨z,h,(out.2.2 q).mpr d⟩

theorem motive_only (f : File) (p t xs x m) :
    run {f with doc := {f.doc with motive := m}} p t xs x = run f p t xs x := rfl

end Dogma.SuretyFee
