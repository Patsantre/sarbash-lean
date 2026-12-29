import Dogma.RankLocalSeries



set_option autoImplicit false
namespace Dogma.Rank.Local
open Series (Entry Measure Book Report visible exposed addDue)
open Series.Movement (distinct)

def blocks (v : Measure) (c : Pact) (es : List Entry) (t : Moment) (a : Pursuit) :=
  (read v c es t).map fun b =>
    a.initiator == c.junior.creditor && a.requestedFrom == c.junior.debtor &&
    a.underKey == c.junior.key && decide (0 < exposed v c b a.keep)

def violation (v : Measure) (c : Pact) (es : List Entry) (t : Moment) :
    Option (Item Pursuit) → Option Bool
  | none => some false
  | some a =>
    if a.time.through t then
      if distinct es t a then
        (blocks v c es a.time a.what).map (fun f => a.deal == c.junior.deal && f)
      else none
    else some false

def review (v : Measure) (c : Pact) (es : List Entry) (t : Moment) (a : Option (Item Pursuit)) := do
  let z ← result v c es t
  let f ← violation v c es t a
  pure (z,f)



def Affects (v : Measure) (c : Pact) (b : Book) (a : Item Pursuit) :=
  (a.deal,a.what.underKey) = (c.junior.deal,c.junior.key) ∧
  a.what.initiator = c.junior.creditor ∧ a.what.requestedFrom = c.junior.debtor ∧
  b.reserved < c.senior.units ∧
  let n := min (c.junior.units - b.paid) a.what.keep
  match v with
  | .account => c.terms.owed b.paid < c.terms.owed (b.paid+n)
  | .payment => 0 < c.terms.owed n

theorem affects_iff (v c b a) : Affects v c b a ↔
    a.deal = c.junior.deal ∧ a.what.initiator = c.junior.creditor ∧
    a.what.requestedFrom = c.junior.debtor ∧ a.what.underKey = c.junior.key ∧
    0 < exposed v c b a.what.keep := by
  cases v <;> simp only [Affects,Prod.mk.injEq,exposed,addDue]
  all_goals
    constructor
    · rintro ⟨⟨d,k⟩,i,r,p,n⟩
      exact ⟨d,i,r,k,by omega⟩
    · rintro ⟨d,i,r,k,n⟩
      exact ⟨⟨d,k⟩,i,r,by omega,by omega⟩



theorem priority_iff (v c b a n) (rule : c.terms = .priority n) :
    Affects v c b a ↔ (a.deal,a.what.underKey) = (c.junior.deal,c.junior.key) ∧
      a.what.initiator = c.junior.creditor ∧ a.what.requestedFrom = c.junior.debtor ∧
      b.reserved < c.senior.units ∧ b.paid < c.junior.units ∧ 0 < a.what.keep ∧
      (match v with | .account => b.paid < n | .payment => 0 < n) := by
  cases v <;> simp only [Affects,rule,Split.owed]
  all_goals
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    omega

theorem initial (v c t a) (h : Current c) :
    blocks v c [] t a = some (forbidden c a) := by
  have start : read v c [] t = some Series.zero := by
    simp [read,visible,(live_iff ..).mpr h,Trace.ordered,Series.consume]
  have added : addDue v c.terms 0 (min c.junior.units a.keep) =
      c.terms.owed (min c.junior.units a.keep) := by
    cases v <;> cases c.terms <;> simp [addDue,Split.owed]
  obtain ⟨p,_,_,j,s⟩ := h
  rw [blocks,start]
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  have pos (n : Nat) : 0 < min c.senior.units n ↔ 0 < n := by omega
  simp [exposed,Series.zero,action_iff,p,j,s,added,pos,and_assoc]

theorem exhausted {v c es t b} (h : read v c es t = some b) (a : Pursuit)
    (endOfShare : c.senior.units ≤ b.reserved ∨ c.junior.units ≤ b.paid ∨
      (v = .account ∧ ∃ limit, c.terms = .priority limit ∧ limit ≤ b.paid)) :
    blocks v c es t a = some false := by
  rcases endOfShare with r|p|⟨rfl,n,k,l⟩
  · simp [blocks,h,exposed,Nat.sub_eq_zero_of_le r]
  · have nil : addDue v c.terms b.paid 0 = 0 := by
      cases v <;> cases c.terms <;> simp [addDue,Split.owed]
    simp [blocks,h,exposed,Nat.sub_eq_zero_of_le p,nil]
  · have z : exposed .account c b a.keep = 0 := by
      simp only [exposed,addDue,k,Split.owed]; omega
    simp [blocks,h,z]

theorem agent (v c es t a x) : violation v c es t
    (some {a with what:={a.what with actingThrough:=x}}) = violation v c es t (some a) := rfl

def Apart (es : List Entry) (t : Moment) (a : Item Pursuit) :=
  ∀ e ∈ visible es t, e.cash.uid ≠ a.uid ∧ e.cash.time ≠ a.time

theorem apart_iff (es t a) : distinct es t a = true ↔ Apart es t a := by
  simp [distinct,Apart,List.all_eq_true]

def Finding (v : Measure) (c : Pact) (es : List Entry) (t : Moment)
    (a : Option (Item Pursuit)) (f : Bool) : Prop :=
  match a with
  | none => f = false
  | some x =>
    if x.time.through t then Apart es t x ∧
      ∃ b, Recorded v c (visible es x.time) b ∧ (f = true ↔ Affects v c b x)
    else f = false

theorem violation_iff (v c es t a f) : violation v c es t a = some f ↔ Finding v c es t a f := by
  cases a with
  | none => simp [violation,Finding,eq_comm]
  | some x =>
    cases time : x.time.through t with
    | false => simp [violation,Finding,time,eq_comm]
    | true =>
      simp only [violation,Finding,time,if_true,guarded,apart_iff,blocks,Option.map_map,
        Option.map_eq_some',Function.comp_apply,read_iff]
      apply and_congr_right
      intro _
      apply exists_congr
      intro b
      apply and_congr_right
      intro _
      rw [eq_comm,Bool.eq_iff_iff,affects_iff]
      simp [and_assoc]

theorem parallel (v c es t a z f) : review v c es t a = some (z,f) ↔
    result v c es t = some z ∧ violation v c es t a = some f := by
  simp [review,Option.bind_eq_some]

theorem review_iff (v c es t a z f) : review v c es t a = some (z,f) ↔
    (∃ b, Recorded v c (visible es t) b) ∧ Specifies v c (visible es t) z ∧ Finding v c es t a f := by
  rw [parallel,result_iff,violation_iff,and_assoc]

theorem independent {v c es t a z f a' z' f'}
    (h : review v c es t a = some (z,f)) (k : review v c es t a' = some (z',f')) : z = z' :=
  Option.some.inj (((parallel ..).mp h).1.symm.trans ((parallel ..).mp k).1)



structure Row where
  entry : Entry
  received : Bool
  deriving Repr, DecidableEq

def row (e : Quality.Event) (source : Option Key) : Row :=
  ⟨⟨e.act,source⟩,e.received⟩

def actual (xs : List Row) := (xs.filter Row.received).map Row.entry

theorem actual_iff (xs t e) : e ∈ visible (actual xs) t ↔
    (∃ x ∈ xs, x.received = true ∧ x.entry = e) ∧ e.cash.time.through t = true := by
  simp [visible,actual,List.mem_filter,List.mem_map,and_assoc]

def clearAction (xs : List Entry) (t : Moment) : Option (Item Pursuit) → Bool
  | none => true
  | some a => !a.time.through t || distinct xs t a

theorem clear_iff (xs t a) : clearAction xs t a = true ↔
    ∀ q, a = some q → q.time.through t = true → Apart xs t q := by
  cases a with
  | none => simp [clearAction]
  | some x => cases k : x.time.through t <;> simp [clearAction,k,apart_iff]



def run (v : Measure) (c : Pact) (ss : Order.Acts) (xs : List Row) (t : Moment)
    (a : Option (Item Pursuit)) :=
  let allRows := xs.map Row.entry
  if approve c ss && Trace.ordered ((visible allRows t).map Entry.cash) &&
      clearAction allRows t a then review v c (actual xs) t a
  else none

def Decision (v : Measure) (c : Pact) (ss : Order.Acts) (xs : List Row) (t : Moment)
    (a : Option (Item Pursuit)) (z : Report) (f : Bool) :=
  Signed c ss ∧ Trace.Admissible ((visible (xs.map Row.entry) t).map Entry.cash) ∧
  (∀ q, a = some q → q.time.through t = true → Apart (xs.map Row.entry) t q) ∧
  (∃ b, Recorded v c (visible (actual xs) t) b) ∧
  Specifies v c (visible (actual xs) t) z ∧ Finding v c (actual xs) t a f

theorem run_iff (v c ss xs t a z f) :
    run v c ss xs t a = some (z,f) ↔ Decision v c ss xs t a z f := by
  simp only [run,Decision,guarded,Bool.and_eq_true,approve_iff,Trace.ordered_iff,
    clear_iff,review_iff,and_assoc]

theorem refusal_iff (v c ss xs t a) :
    run v c ss xs t a = none ↔ ¬ ∃ z f, Decision v c ss xs t a z f := by
  simp only [← run_iff]
  cases run v c ss xs t a with
  | none => simp
  | some p => cases p; simp

theorem run_result {v c ss xs t a z f} (h : run v c ss xs t a = some (z,f)) :
    result v c (actual xs) t = some z := by
  obtain ⟨_,_,_,b,q,_⟩ := (run_iff ..).mp h
  exact (result_iff ..).mpr ⟨b,q⟩

theorem checked_entry {v c ss xs t a z f} (h : run v c ss xs t a = some (z,f))
    (x : Row) (m : x ∈ xs) (received : x.received = true)
    (time : x.entry.cash.time.through t = true) :
    (x.entry.fromReceipt = none → Qualifies c.junior x.entry.cash) ∧
    ∀ i, x.entry.fromReceipt = some i → Qualifies (Series.bank c i) x.entry.cash := by
  obtain ⟨⟨_,_,_,seq⟩,_⟩ := (result_iff ..).mp (run_result h)
  have q := within seq x.entry ((actual_iff ..).mpr ⟨⟨x,m,received,rfl⟩,time⟩)
  cases u : x.entry.fromReceipt <;> simp [Series.Within,u] at q ⊢ <;> exact q

theorem joined (v c ss xs t a) (h : c.debtorAssent = true) :
    run v c ss xs t a = none := by
  rw [refusal_iff]
  rintro ⟨_,_,_,_,_,⟨_,⟨_,d,_⟩,_⟩,_⟩
  rw [h] at d
  contradiction

def confirmed (es : List Entry) : List Row := es.map (fun e => ⟨e,true⟩)

theorem all_confirmed (es : List Entry) :
    (confirmed es).map Row.entry = es ∧ actual (confirmed es) = es := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    change e :: (confirmed es).map Row.entry = e :: es ∧
      e :: actual (confirmed es) = e :: es
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem run_confirmed (v c ss es t a) : run v c ss (confirmed es) t a =
    if approve c ss then review v c es t a else none := by
  simp only [run,(all_confirmed es).1,(all_confirmed es).2]
  cases h : review v c es t a with
  | none => simp
  | some p =>
    obtain ⟨z,f⟩ := p
    obtain ⟨⟨_,_,ord,_⟩,_,k⟩ := (review_iff ..).mp h
    have clear : clearAction es t a = true := by
      rw [clear_iff]
      rintro q rfl g
      simp only [Finding,g,if_true] at k
      exact k.1
    simp [clear,(Trace.ordered_iff ..).mpr ord]

theorem blocks_eq {c : Pact} (h : c.junior.key ≠ c.senior.key) (v es t a) :
    blocks v c es t a = Series.blocks v c es t a := by rw [blocks,read_eq h]; rfl

theorem violation_eq {c : Pact} (h : c.junior.key ≠ c.senior.key) (v es t a) :
    violation v c es t a = Series.Movement.violation v c es t a := by
  cases a <;> simp only [violation,Series.Movement.violation,blocks_eq h]

theorem review_eq {c : Pact} (h : c.junior.key ≠ c.senior.key) (v es t a) :
    review v c es t a = Series.Movement.review v c es t a := by
  simp only [review,Series.Movement.review,result_eq h,violation_eq h]

theorem run_legacy {c : Pact} (h : c.junior.key ≠ c.senior.key) (v ss es t a) :
    run v c ss (confirmed es) t a =
    if Order.approve c ss then Series.Movement.review v c es t a else none := by
  rw [run_confirmed,approve_eq h,review_eq h]



private theorem only_transfers (c : Pact) (x : Item Delivery) (ys : List Entry) (t : Moment)
    (later : ∀ y ∈ ys, y.fromReceipt ≠ none)
    (valid : ∀ y ∈ ys, Series.Within c y ∧ y.cash.time.through t = true) :
    Series.total Option.isNone ys = 0 ∧ separate c.terms ys = 0 ∧
    Received (duty c x) t (ys.map Entry.cash) (Series.total Option.isSome ys) := by
  induction ys with
  | nil => exact ⟨rfl,rfl,.start⟩
  | cons y ys ih =>
    obtain ⟨u,g⟩ := valid y (List.mem_cons_self ..)
    obtain ⟨i,m,p⟩ := u.resolve_left (fun k => later y (List.mem_cons_self ..) k.1)
    obtain ⟨a,b,f⟩ := ih (fun e h => later e (List.mem_cons_of_mem y h))
      (fun e h => valid e (List.mem_cons_of_mem y h))
    have q : Qualifies (duty c x) y.cash := by
      rw [← direct_iff]
      exact (direct_iff (Series.bank c i) _).mpr p
    simpa [Series.total,separate,m,a,b] using
      Received.includeEvent f g q

theorem passage {v c ss xs t a z f} (h : run v c ss xs t a = some (z,f))
    (e : Quality.Event) (ys : List Entry) (got : e.received = true)
    (head : visible (actual xs) t = (row e none).entry :: ys)
    (later : ∀ y ∈ ys, y.fromReceipt ≠ none)
    (deadline : Moment) (rules : List Standard.Rule) (place : Standard.Reading) :
    (assess c deadline rules place e (ys.map Entry.cash) t).2 = some z.ledger ∧
    (transferRequired c e.act = true ↔ 0 < z.ledger.toForward + z.ledger.titleMoved) := by
  have res := run_result h
  have seen (u : Entry) (k : u ∈ (row e none).entry :: ys) : u.cash.time.through t = true :=
    ((actual_iff ..).mp (head.symm ▸ k)).2
  obtain ⟨⟨book,⟨p,d,_,_,sen⟩,ord,seq⟩,spec⟩ := (result_iff ..).mp res
  rw [head] at ord seq spec
  have atHead := List.mem_cons_self (row e none).entry ys
  have j : Qualifies c.junior e.act := by
    simpa [Series.Within,row] using within seq _ atHead
  obtain ⟨paid,byPart,recv⟩ := only_transfers c e.act ys t later
    (fun y m => ⟨within seq _ (List.mem_cons_of_mem _ m),seen _ (List.mem_cons_of_mem _ m)⟩)
  have bal := spec.1
  have quota : due v c.terms ((row e none).entry :: ys) = c.terms.owed e.act.what.units := by
    cases v <;> simp [due,separate,Series.total,row,paid,byPart]
  rw [quota] at bal
  simp only [Series.total,row,Option.isNone,Option.isSome,paid,if_true,
    Bool.false_eq_true,if_false,Nat.zero_add,Nat.add_zero] at bal
  have caused : Cause c e.act := ⟨p,d,j,by have g := bal.2.1; omega⟩
  refine ⟨(assess_iff ..).mpr ⟨got,caused,ord,seen _ atHead,_,recv,bal⟩,?_⟩
  rw [required_iff,bal.2.2.2.2,bal.2.2.1]
  simp [caused,sen]

end Dogma.Rank.Local
