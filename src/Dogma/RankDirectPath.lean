import Dogma.RankDirect



set_option autoImplicit false
namespace Dogma.Rank.Direct
open Series (Book Report visible)



structure Outcome where
  allocation : Report
  direct : Nat
  collected : Nat
  gross : Nat
  deriving Repr, DecidableEq

def Outcome.held (z : Outcome) : Option Bond :=
  if z.collected < z.allocation.ledger.titleMoved then
    z.allocation.successor.map fun k => {k with units:=k.units-z.collected}
  else none

def Outcome.originals (z : Outcome) (c : Pact) : Bond × Bond :=
  ({c.junior with units:=z.allocation.ledger.juniorOpen},
   {c.senior with units:=z.allocation.ledger.seniorOpen})

def Outcome.duty (z : Outcome) (c : Pact) : Bond :=
  {Series.bank c c.serial with units:=z.allocation.ledger.toForward}



def atAmount (c : Pact) (n : Nat) := {c with senior:={c.senior with units:=n}}

def display (r : Rule) (c : Pact) (xs : List Row) (b : Book) : Outcome :=
  let d := sumBy senior xs
  let q := plan r c d b.reserved b.moved
  ⟨Series.showBook (atAmount c (c.senior.units-d)) {b with reserved:=q},
    d,sumBy redeemed xs,b.reserved⟩

def result (r : Rule) (c : Pact) (xs : List Row) (t : Moment) :=
  (read r c (actual xs t)).map (display r c (actual xs t))

def issue (c : Pact) (m : Nat) : Option Bond :=
  if m = 0 then none else some (acquired c m)



def Specifies (r : Rule) (c : Pact) (xs : List Row) (z : Outcome) :=
  let d := sumBy senior xs
  let m := sumBy sent xs
  let q := quota r c xs
  let a := z.allocation
  z.direct = d ∧ z.collected = sumBy redeemed xs ∧ z.gross = q ∧
  Balanced c.junior.units (c.senior.units-d) (sumBy junior xs) (plan r c d q m) m a.ledger ∧
  a.transferable = min a.ledger.seniorOpen a.ledger.toForward ∧
  (∀ n, a.feasible = some n ↔ d + plan r c d q m + n = c.senior.units) ∧
  a.successor = issue c m

theorem plan_bounds {r c xs b} (h : Checked r c xs b) :
    let q := quota r c xs
    let m := sumBy sent xs
    let g := plan r c (sumBy senior xs) q m
    m ≤ g ∧ g ≤ q := by
  have k := (amounts h).2.2.1
  dsimp only [plan]
  cases r.cap <;> simp only <;> omega

private theorem sameOption {a b : Option Nat} (h : ∀ n, a = some n ↔ b = some n) :
    a = b := by
  cases a with
  | some n => exact ((h n).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some n => exact (h n).mpr rfl

theorem display_iff {r c xs b} (h : Checked r c xs b) (z : Outcome) :
    display r c xs b = z ↔ Specifies r c xs z := by
  obtain ⟨j,m,q,_⟩ := counted h
  obtain ⟨jl,qj,_,d,_⟩ := amounts h
  obtain ⟨mg,gq⟩ := plan_bounds h
  let u := sumBy senior xs
  let t := sumBy sent xs
  let g := plan r c u (quota r c xs) t
  let s := (display r c xs b).allocation.ledger
  have law : Balanced c.junior.units (c.senior.units-u) (sumBy junior xs) g t s := by
    simp only [Balanced,s,display,Series.showBook,Series.state,atAmount,j,m,q,g,u,t]
    exact ⟨Nat.le_trans gq qj,Nat.sub_add_cancel jl,Nat.sub_add_cancel mg,
      Nat.sub_add_cancel (by omega),trivial⟩
  have feasible (n : Nat) : completion s = some n ↔ u + g + n = c.senior.units := by
    rw [completion_iff]
    unfold Balanced at law
    dsimp [u,t] at law ⊢
    omega
  have title : (display r c xs b).allocation.successor = issue c t := by
    change (if b.moved = 0 then none else some (acquired c b.moved)) = _
    rw [m]; rfl
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,q,law,rfl,feasible,title⟩
  · rcases z with ⟨⟨a,k,f,w⟩,d',v',q'⟩
    rintro ⟨rfl,rfl,rfl,bal,kk,ff,ww⟩
    have eq : s = a :=
      Option.some.inj (((allocation_iff ..).mpr law).symm.trans ((allocation_iff ..).mpr bal))
    have eqf : completion s = f := sameOption (fun n => (feasible n).trans (ff n).symm)
    subst a
    dsimp only at kk ww
    rw [kk,← eqf,ww,← title,← q]
    rfl

theorem result_iff (r c xs t z) : result r c xs t = some z ↔
    (∃ b, Checked r c (actual xs t) b) ∧ Specifies r c (actual xs t) z := by
  simp only [result,Option.map_eq_some',read_iff]
  exact ⟨fun ⟨b,h,e⟩ => ⟨⟨b,h⟩,(display_iff h _).mp e⟩,
    fun ⟨⟨b,h⟩,k⟩ => ⟨b,h,(display_iff h _).mpr k⟩⟩

private theorem maxPay (m q d hi n : Nat) :
    n ≤ min (q-m) (hi-d-m) ↔ n = 0 ∨ m+n ≤ q ∧ d+m+n ≤ hi := by
  rw [Nat.le_min,Nat.sub_sub]
  omega

private theorem bounded (m q d lim hi openDue openRight : Nat) (le : lim ≤ hi)
    (afford : d + m ≤ hi)
    (x : openDue + m = max m (min q (lim-d)))
    (y : openRight + m = hi - d) :
    openDue = min (q-m) (lim-d-m) ∧ openDue ≤ openRight := by
  by_cases low : q ≤ lim-d
  · rw [Nat.min_eq_left low] at x
    rw [Nat.min_eq_left (Nat.sub_le_sub_right low m)]
    omega
  · have e := Nat.le_of_not_ge low
    rw [Nat.min_eq_right e] at x
    rw [Nat.min_eq_right (Nat.sub_le_sub_right e m)]
    omega



theorem payable {r c xs t z} (h : result r c xs t = some z) :
    let ys := actual xs t
    let m := sumBy sent ys
    let d := sumBy senior ys
    let q := quota r c ys
    let a := z.allocation
    a.transferable = min (q-m) (ceiling r c - d - m) ∧
    (∀ n, n ≤ a.transferable ↔ n = 0 ∨ (m+n ≤ q ∧ d+m+n ≤ ceiling r c)) ∧
    (r.cap = .nominal → a.ledger.toForward + m = q) ∧
    (r.cap ≠ .nominal → a.ledger.toForward = a.transferable) ∧
    (a.feasible = none ↔ r.cap = .nominal ∧ c.senior.units < d + q) := by
  obtain ⟨⟨b,g⟩,_,_,_,bal,k,f,_⟩ := (result_iff ..).mp h
  obtain ⟨_,_,_,u,_⟩ := amounts g
  have l := ceiling_le r c
  dsimp only
  have bad : z.allocation.feasible = none ↔
      z.allocation.ledger.seniorOpen < z.allocation.ledger.toForward := by
    have eq : z.allocation.feasible = completion z.allocation.ledger := by
      apply sameOption
      intro n
      rw [f,completion_iff]
      unfold Balanced at bal
      omega
    rw [eq,completion]
    split <;> simp <;> omega
  rw [bad]
  obtain ⟨_,_,due,sen,move⟩ := bal
  rw [move] at sen
  by_cases tag : r.cap = .nominal
  · have s : ceiling r c = c.senior.units := by simp [ceiling,tag]
    simp only [plan,tag] at due
    rw [s]
    rw [k,Nat.min_comm,← Nat.sub_eq_of_eq_add due.symm,← Nat.sub_eq_of_eq_add sen.symm]
    refine ⟨rfl,fun _ => maxPay ..,fun _ => by omega,fun e => False.elim (e tag),?_⟩
    · simp only [tag,true_and]; omega
  · have eq : z.allocation.ledger.toForward + sumBy sent (actual xs t) =
        max (sumBy sent (actual xs t)) (min (quota r c (actual xs t))
          (ceiling r c - sumBy senior (actual xs t))) := by
      cases a : r.cap with
      | nominal => exact False.elim (tag a)
      | _ => simpa only [plan,a] using due
    obtain ⟨e,p⟩ := bounded _ _ _ _ _ _ _ l u eq sen
    rw [k,Nat.min_eq_right p]
    exact ⟨e,fun n => by rw [e,maxPay],fun a => False.elim (tag a),fun _ => rfl,
      ⟨fun a => False.elim (Nat.not_lt_of_le p a),fun a => False.elim (tag a.1)⟩⟩

theorem settlement {r c xs t z} (h : result r c xs t = some z) :
    let ys := actual xs t
    let m := sumBy sent ys
    let d := sumBy senior ys
    let j := sumBy junior ys
    let u := sumBy redeemed ys
    let s := z.allocation.ledger
    (z.originals c).1 = {c.junior with units:=c.junior.units-j} ∧
    (z.originals c).2 = {c.senior with units:=c.senior.units-d-m} ∧
    s.juniorOpen + j = c.junior.units ∧ s.seniorOpen + d + m = c.senior.units ∧
    s.titleMoved = m ∧ u ≤ m ∧
    (z.allocation.successor = none ↔ m = 0) ∧
    (∀ k, z.allocation.successor = some k ↔ 0 < m ∧
      k = {c.senior with creditor:=c.junior.creditor,units:=m,source:=c.serial,basis:=.assignment}) ∧
    z.held = issue c (m-u) ∧
    s.juniorOpen + s.seniorOpen + (m-u) + j + d + u = c.junior.units + c.senior.units := by
  obtain ⟨⟨b,g⟩,_,red,_,bal,_,_,title⟩ := (result_iff ..).mp h
  obtain ⟨_,_,_,d,u⟩ := amounts g
  obtain ⟨_,j,_,s,m⟩ := bal
  dsimp only
  refine ⟨?_,?_,j,by omega,m,u,?_,?_,?_,by omega⟩
  · simp only [Outcome.originals,Nat.sub_eq_of_eq_add j.symm]
  · have e : z.allocation.ledger.seniorOpen =
        c.senior.units - sumBy senior (actual xs t) - sumBy sent (actual xs t) := by omega
    simp only [Outcome.originals,e]
  · rw [title,issue]; split <;> simp [*]
  · intro k
    rw [title,issue]
    split
    · next e => simp [e]
    · next e => simp [acquired,resulting,Nat.pos_of_ne_zero e,eq_comm]
  · rw [Outcome.held,red,m,title]
    by_cases e : sumBy redeemed (actual xs t) < sumBy sent (actual xs t)
    · have a : sumBy sent (actual xs t) ≠ 0 := by omega
      have w : sumBy sent (actual xs t) - sumBy redeemed (actual xs t) ≠ 0 := by omega
      simp [issue,e,a,w,acquired,resulting]
    · simp [issue,e,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt e)]



inductive Clause where
  | allocation (r : Rule)
  | first (floor : Nat)
  deriving DecidableEq, Repr

abbrev Marks := List ((Person × Order.Text) × Clause)

def signatures (cl : Clause) (ms : Marks) : Order.Acts :=
  (ms.filter (fun p => p.2 == cl)).map Prod.fst

theorem signature_iff (cl ms p doc) : (p,doc) ∈ signatures cl ms ↔ ((p,doc),cl) ∈ ms := by
  simp only [signatures,List.mem_map,List.mem_filter,beq_iff_eq]
  exact ⟨fun ⟨⟨k,a⟩,⟨m,e⟩,g⟩ => by dsimp at e g; subst k a; exact m,
    fun h => ⟨((p,doc),cl),⟨h,rfl⟩,rfl⟩⟩

def Signed (c : Pact) (cl : Clause) (ms : Marks) :=
  Local.BankPair c ∧ ((c.senior.creditor,Order.version c),cl) ∈ ms ∧
    ((c.junior.creditor,Order.version c),cl) ∈ ms

theorem signed_iff (c cl ms) :
    Local.approve c (signatures cl ms) = true ↔ Signed c cl ms := by
  simp only [Local.approve_iff,Local.Signed,Signed,signature_iff]



def shadow (x : Row) : Series.Entry :=
  ⟨x.cash,match x.route with | .forward [p] => some p.1 | _ => none⟩

def evidence (xs : List Row) := (xs.filter Row.received).map shadow

def conflict (r : Rule) (c : Pact) (xs : List Row) (b : Book) (a : Item Pursuit) :=
  let base := atAmount c (ceiling r c - sumBy senior xs)
  a.deal == c.junior.deal && (a.what.initiator == c.junior.creditor &&
    a.what.requestedFrom == c.junior.debtor && a.what.underKey == c.junior.key &&
    decide (0 < Series.exposed r.measure base b a.what.keep))



def Affects (r : Rule) (c : Pact) (xs : List Row) (a : Item Pursuit) :=
  let j := sumBy junior xs
  let n := min (c.junior.units-j) a.what.keep
  (a.deal,a.what.underKey) = (c.junior.deal,c.junior.key) ∧
  a.what.initiator = c.junior.creditor ∧ a.what.requestedFrom = c.junior.debtor ∧
  sumBy senior xs + quota r c xs < ceiling r c ∧
  match r.measure with
  | .account => c.terms.owed j < c.terms.owed (j+n)
  | .payment => 0 < c.terms.owed n

theorem conflict_iff {r c xs b} (h : Checked r c xs b) (a) :
    conflict r c xs b a = true ↔ Affects r c xs a := by
  obtain ⟨j,_,q,_⟩ := counted h
  let base := atAmount c (ceiling r c - sumBy senior xs)
  have link : conflict r c xs b a = true ↔ Local.Affects r.measure base b a := by
    rw [Local.affects_iff]
    simp only [conflict,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,base,atAmount]
  rw [link]
  simp only [Local.Affects,base,atAmount,j,q,Affects]
  have lt : quota r c xs < ceiling r c - sumBy senior xs ↔
      sumBy senior xs + quota r c xs < ceiling r c := by omega
  rw [lt]
  cases r.measure <;> rfl

theorem priority_iff (r c xs a n) (term : c.terms = .priority n) :
    Affects r c xs a ↔
    (a.deal,a.what.underKey) = (c.junior.deal,c.junior.key) ∧
    a.what.initiator = c.junior.creditor ∧ a.what.requestedFrom = c.junior.debtor ∧
    sumBy senior xs + quota r c xs < ceiling r c ∧
    sumBy junior xs < c.junior.units ∧ 0 < a.what.keep ∧
    (match r.measure with | .account => sumBy junior xs < n | .payment => 0 < n) := by
  unfold Affects
  dsimp only
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  cases r.measure <;> simp only [term,Split.owed] <;> omega

def violation (r : Rule) (c : Pact) (xs : List Row) (t : Moment) :
    Option (Item Pursuit) → Option Bool
  | none => some false
  | some a =>
    if a.time.through t then
      if Series.Movement.distinct (evidence xs) t a then
        let ys := actual xs a.time
        (read r c ys).map fun b => conflict r c ys b a
      else none
    else some false

def Finding (r : Rule) (c : Pact) (xs : List Row) (t : Moment)
    (a : Option (Item Pursuit)) (f : Bool) : Prop :=
  match a with
  | none => f = false
  | some x =>
    if x.time.through t then
      Local.Apart (evidence xs) t x ∧ (∃ b, Checked r c (actual xs x.time) b) ∧
        (f = true ↔ Affects r c (actual xs x.time) x)
    else f = false

theorem violation_iff (r c xs t a f) : violation r c xs t a = some f ↔ Finding r c xs t a f := by
  cases a with
  | none => simp [violation,Finding,eq_comm]
  | some x =>
    cases time : x.time.through t with
    | false => simp [violation,Finding,time,eq_comm]
    | true =>
      simp only [violation,Finding,time,if_true,Local.guarded,Local.apart_iff,
        Option.map_eq_some',read_iff]
      apply and_congr_right; intro _
      constructor
      · rintro ⟨b,h,rfl⟩
        exact ⟨⟨b,h⟩,conflict_iff h x⟩
      · rintro ⟨⟨b,h⟩,k⟩
        exact ⟨b,h,Bool.eq_iff_iff.mpr ((conflict_iff h x).trans k.symm)⟩

def run (r : Rule) (c : Pact) (ms : Marks) (xs : List Row) (t : Moment)
    (a : Option (Item Pursuit)) : Option (Outcome × Bool) :=
  let allRows := xs.map shadow
  if Local.approve c (signatures (.allocation r) ms) &&
      Trace.ordered ((visible allRows t).map Series.Entry.cash) && Local.clearAction allRows t a
  then do
    let z ← result r c xs t
    let f ← violation r c xs t a
    pure (z,f)
  else none

def Decision (r : Rule) (c : Pact) (ms : Marks) (xs : List Row) (t : Moment)
    (a : Option (Item Pursuit)) (z : Outcome) (f : Bool) :=
  Signed c (.allocation r) ms ∧
  Trace.Admissible ((visible (xs.map shadow) t).map Series.Entry.cash) ∧
  (∀ q, a = some q → q.time.through t = true → Local.Apart (xs.map shadow) t q) ∧
  (∃ b, Checked r c (actual xs t) b) ∧ Specifies r c (actual xs t) z ∧ Finding r c xs t a f

theorem run_iff (r c ms xs t a z f) :
    run r c ms xs t a = some (z,f) ↔ Decision r c ms xs t a z f := by
  simp [run,Local.guarded,Option.bind_eq_some,Decision,signed_iff,Trace.ordered_iff,
    Local.clear_iff,result_iff,violation_iff,and_assoc]

theorem refusal_iff (r c ms xs t a) :
    run r c ms xs t a = none ↔ ¬ ∃ z f, Decision r c ms xs t a z f := by
  simp only [← run_iff]
  cases run r c ms xs t a with
  | none => simp
  | some p => cases p; simp

theorem run_result {r c ms xs t a z f} (h : run r c ms xs t a = some (z,f)) :
    result r c xs t = some z := by
  obtain ⟨_,_,_,g,s,_⟩ := (run_iff ..).mp h
  exact (result_iff ..).mpr ⟨g,s⟩

theorem independent {r c ms xs t a z f a' z' f'}
    (h : run r c ms xs t a = some (z,f)) (k : run r c ms xs t a' = some (z',f')) : z = z' :=
  Option.some.inj ((run_result h).symm.trans (run_result k))

theorem agent (r c ms xs t a x) : run r c ms xs t
    (some {a with what:={a.what with actingThrough:=x}}) = run r c ms xs t (some a) := rfl

theorem joined (r c ms xs t a) (h : c.debtorAssent = true) : run r c ms xs t a = none := by
  rw [refusal_iff]
  rintro ⟨_,_,_,_,_,⟨_,⟨_,d,_⟩,_⟩,_⟩
  rw [h] at d
  contradiction

theorem knowledge (r c ms xs t a k) :
    run r {c with knows:=k} ms xs t a = run r c ms xs t a := by
  have check (ys) : read r {c with knows:=k} ys = read r c ys := by
    have step (pre ys) : scan r {c with knows:=k} pre ys = scan r c pre ys := by
      induction ys generalizing pre with
      | nil => rfl
      | cons x ys ih =>
        have eq : extra r {c with knows:=k} pre x = extra r c pre x := by
          cases g : x.route <;> simp only [extra,g,ceiling,acquired,resulting]
        rw [scan,scan,eq,ih]
    have seq (b ys) : Series.consume r.measure {c with knows:=k} b ys =
        Series.consume r.measure c b ys := by
      induction ys generalizing b with
      | nil => rfl
      | cons e es ih =>
        rw [Series.consume,Series.consume,ih]
        have good : Series.good {c with knows:=k} e = Series.good c e := by
          cases u : e.fromReceipt <;> simp only [Series.good,u,Series.bank]
        have enough : Series.enough {c with knows:=k} b e = Series.enough c b e := by
          cases u : e.fromReceipt <;> simp only [Series.enough,u]
        have enter : Series.enter r.measure {c with knows:=k} b e = Series.enter r.measure c b e := by
          cases u : e.fromReceipt <;> simp only [Series.enter,u]
        rw [good,enough,enter]
    rw [read,read,step,seq]
    rfl
  have v : violation r {c with knows:=k} xs t a = violation r c xs t a := by
    cases a with
    | none => rfl
    | some x =>
      simp only [violation,check]
      rfl
  simp only [run,result,check,v]
  rfl

end Dogma.Rank.Direct
