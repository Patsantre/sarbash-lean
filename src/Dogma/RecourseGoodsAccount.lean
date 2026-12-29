import Dogma.RecourseGoodsReading




set_option autoImplicit false
namespace Dogma.Plural.RecourseGoods
open External.Schedule.Expense (duty names othersDue)
open BurdenSeveral.Portions (sumOf equalSum)

def postings (t : Moment) : List Passive.Step → Table
  | [] => []
  | e :: es =>
    let tail := postings t es
    match e.what.act with
    | .paid p _ _ n => if e.time.through t then (p,n) :: tail else tail
    | _ => tail

def paid (t : Moment) (p : Person) (es : List Passive.Step) :=
  ShareBack.byPerson p (postings t es)



def Arrival (t : Moment) (p : Person) (e : Passive.Step) (n : Nat) :=
  e.time.through t = true ∧ ∃ k o, e.what.act = .paid p k o n

inductive Tally (t : Moment) (p : Person) : List Passive.Step → Nat → Prop
  | empty : Tally t p [] 0
  | includeRow {e es n b} : Arrival t p e n → Tally t p es b → Tally t p (e::es) (n+b)
  | omitRow {e es b} : (∀ n, ¬ Arrival t p e n) → Tally t p es b → Tally t p (e::es) b

theorem tally_iff (t p es n) : paid t p es = n ↔ Tally t p es n := by
  constructor
  · rintro rfl
    induction es with
    | nil => exact .empty
    | cons e es ih =>
      cases x : e.what.act with
      | paid j k o b =>
        by_cases h : e.time.through t = true ∧ j = p
        · obtain ⟨u,rfl⟩ := h
          have d : paid t j (e::es) = b + paid t j es := by
            simp [paid,postings,x,u,ShareBack.byPerson]
          rw [d]
          exact .includeRow ⟨u,_,_,x⟩ ih
        have d : paid t p (e::es) = paid t p es := by
          by_cases u : e.time.through t = true
          · have ne : p ≠ j := fun a => h ⟨u,a.symm⟩
            simp [paid,postings,x,u,ShareBack.byPerson,ne]
          simp [paid,postings,x,u]
        rw [d]
        apply Tally.omitRow _ ih
        rintro n ⟨u,_,_,z⟩
        cases x.symm.trans z
        exact h ⟨u,rfl⟩
      | demand | judgment =>
        simpa only [paid,postings,x] using
          (Tally.omitRow (e:=e) (by simp [Arrival,x]) ih)
  intro h
  induction h with
  | empty => rfl
  | @includeRow e es n b g _ ih =>
    obtain ⟨u,_,_,x⟩ := g
    simp [paid,postings,x,u,ShareBack.byPerson] at ih ⊢
    exact congrArg (n + ·) ih
  | @omitRow e es b k _ ih =>
    rw [← ih]
    cases x : e.what.act with
    | paid j l o c =>
      by_cases u : e.time.through t = true
      · have ne : p ≠ j := by
          rintro rfl
          exact k c ⟨u,_,_,x⟩
        simp [paid,postings,x,u,ne,ShareBack.byPerson]
      simp [paid,postings,x,u]
    | demand | judgment => simp [paid,postings,x]

structure Line where
  object : Object
  share : Ratio
  account : Account
  deriving Repr, DecidableEq

def nominal (a : Review) (v : Measure) : Ratio :=
  ⟨(duty a.r).face * v.factor,(names a.r).length⟩

def row (a : Review) (v : Measure) (p : Person) :=
  let q := nominal a v
  Line.mk v.object q (settle q.total (paid a.cut p a.r.internal * q.count))

def account (a : Review) (m : Reading) (p : Person) :=
  (select a m).bind fun v =>
    if p ∈ othersDue a.r then some (row a v p) else none

theorem account_iff (a m p o q z) : account a m p = some ⟨o,q,z⟩ ↔
    p ∈ names a.r ∧ p ≠ a.r.payer ∧
    ∃ v, Applies a m v ∧ o = v.object ∧ q.total = (duty a.r).face * v.factor ∧
      q.count = (names a.r).length ∧
      ∃ n, Tally a.cut p a.r.internal n ∧ Balances q.total (n*q.count) z := by
  simp only [account,Option.bind_eq_some,select_iff,ite_some_none_eq_some,
    External.Schedule.Expense.othersDue,List.mem_filter,bne_iff_ne,← tally_iff,← settle_iff]
  constructor
  · rintro ⟨v,h,⟨i,j⟩,e⟩
    cases e
    exact ⟨i,j,v,h,rfl,rfl,rfl,_,rfl,rfl⟩
  rintro ⟨i,j,v,h,rfl,f,c,n,rfl,rfl⟩
  have b : q = nominal a v := BurdenSeveral.ratio f c
  subst q
  exact ⟨v,h,⟨i,j⟩,rfl⟩


def claim (a : Review) (m : Reading) (p : Person) :=
  (account a m p).bind fun l =>
    if 0 < l.account.openAmount then
      some (l.object,Ratio.mk l.account.openAmount l.share.count)
    else none

theorem recourse_iff (a m p o q) : claim a m p = some (o,q) ↔
    p ∈ names a.r ∧ p ≠ a.r.payer ∧ 0 < q.total ∧ q.count = (names a.r).length ∧
    ∃ v, Applies a m v ∧ o = v.object ∧ ∃ n, Tally a.cut p a.r.internal n ∧
      q.total + n*q.count = (duty a.r).face * v.factor := by
  simp only [claim,Option.bind_eq_some,ite_some_none_eq_some,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨o',u,z⟩,h,k,rfl,rfl⟩
    obtain ⟨i,j,v,g,e,f,c,n,b,d⟩ := (account_iff ..).mp h
    obtain ⟨d₁,d₂,d₃⟩ := d
    change 0 < z.openAmount at k
    refine ⟨i,j,k,c,v,g,e,n,b,?_⟩
    change z.openAmount + n*u.count = _
    omega
  rintro ⟨i,j,k,c,v,g,rfl,n,b,d⟩
  let u := nominal a v
  have t : Balances u.total (n*u.count) ⟨n*u.count,q.total,0⟩ := by
    have e : u.count = q.count := c.symm
    rw [e]
    exact ⟨(Nat.add_comm ..).trans d,Nat.add_zero _,.inr rfl⟩
  exact ⟨⟨v.object,u,⟨n*u.count,q.total,0⟩⟩,
    (account_iff ..).mpr ⟨i,j,v,g,rfl,rfl,rfl,n,b,t⟩,k,rfl,BurdenSeveral.ratio rfl c.symm⟩



def demand (a : Review) (m : Reading) (p : Person) :=
  (claim a m p).bind fun z =>
    z.2.integer.map fun n => Demand.mk a.r.payer p .doAct z.1 n

theorem demand_iff (a m p d) : demand a m p = some d ↔
    d.byWhom = a.r.payer ∧ d.against = p ∧ d.conduct = .doAct ∧
    ∃ q, claim a m p = some (d.object,q) ∧ d.quantity*q.count = q.total := by
  simp only [demand,Option.bind_eq_some,Option.map_eq_some',Plural.integer_iff]
  constructor
  · rintro ⟨⟨o,q⟩,h,n,⟨_,g⟩,rfl⟩
    exact ⟨rfl,rfl,rfl,q,h,g⟩
  rintro ⟨g,k,z,q,h,e⟩
  have c := ((recourse_iff ..).mp h).2.2.2.1
  refine ⟨(d.object,q),h,d.quantity,⟨by dsimp; rw [c]; exact Nat.zero_lt_succ _,e⟩,?_⟩
  cases d
  simp_all

theorem exhausted {a m p o q z} (e : account a m p = some ⟨o,q,z⟩) :
    (claim a m p = none ↔ q.total ≤ paid a.cut p a.r.internal * q.count) ∧
    z.credited + z.openAmount = q.total ∧
    z.credited + z.extra = paid a.cut p a.r.internal * q.count := by
  obtain ⟨_,_,_,_,_,_,_,n,h,t⟩ := (account_iff ..).mp e
  rw [← (tally_iff ..).mpr h] at t
  refine ⟨?_,t.1,t.2.1⟩
  obtain ⟨_,_,_⟩ := t
  simp [claim,e]
  omega

theorem sumSplit (f g : Person → Nat) (xs) :
    sumOf (fun i => f i + g i) xs = sumOf f xs + sumOf g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [sumOf,ih]; omega



theorem conserved {a m v} (h : select a m = some v) :
    Many.Distinct (othersDue a.r) ∧ account a m a.r.payer = none ∧
    (∀ p ∈ othersDue a.r, account a m p = some (row a v p)) ∧
    (nominal a v).total +
      sumOf (fun p => (row a v p).account.credited) (othersDue a.r) +
      sumOf (fun p => (row a v p).account.openAmount) (othersDue a.r) =
        ((duty a.r).face * v.factor) * (names a.r).length := by
  have g := ((select_iff ..).mp h).origin
  obtain ⟨d,n,_⟩ := deducted g
  refine ⟨d,by simp [account,h,External.Schedule.Expense.othersDue,List.mem_filter],
    fun p i => by simp [account,h,i],?_⟩
  rw [Nat.add_assoc,← sumSplit]
  have each (p) (_ : p ∈ othersDue a.r) :
      (row a v p).account.credited + (row a v p).account.openAmount = (nominal a v).total :=
    ((settle_iff _ _ _).mp (show settle (nominal a v).total
      (paid a.cut p a.r.internal * (nominal a v).count) = (row a v p).account from rfl)).1
  rw [equalSum _ (fun _ => (nominal a v).total) _ each,Payout.equalSumConst,← n,
    Nat.mul_succ,Nat.add_comm]
  rfl



theorem paid_append (t p es us) :
    paid t p (es ++ us) = paid t p es + paid t p us := by
  induction es with
  | nil => simp [paid,postings,ShareBack.byPerson]
  | cons e es ih =>
    unfold paid at *
    cases x : e.what.act <;> cases y : e.time.through t <;>
      simp [postings,x,y,ShareBack.byPerson,ih,Nat.add_assoc]

theorem nextBalance (q : Ratio) (t p es us) :
    let before := settle q.total (paid t p es * q.count)
    let after := settle q.total (paid t p (es ++ us) * q.count)
    after.openAmount = before.openAmount - paid t p us * q.count ∧
    after.credited = before.credited + min (paid t p us * q.count) before.openAmount := by
  simp only [paid_append,Nat.add_mul]
  exact ShareBack.residual ..

def later (a : Review) (t : Moment) (es : List Passive.Step) :=
  {a with cut := t, r := {a.r with internal := a.r.internal ++ es}}

theorem paymentWitness {t p es n} (g : Tally t p es n) (pos : 0 < n) :
    ∃ e ∈ es, ∃ b, Arrival t p e b := by
  induction g with
  | empty => contradiction
  | includeRow x _ _ => exact ⟨_,List.mem_cons_self ..,_,x⟩
  | omitRow _ _ ih =>
    obtain ⟨e,i,x⟩ := ih pos
    exact ⟨e,List.mem_cons_of_mem _ i,x⟩

theorem grows {u t : Moment} (h : u.through t = true) (p es) :
    paid u p es ≤ paid t p es := by
  have dates (r : Moment) (k : r.through u = true) : r.through t = true := by
    simp only [Moment.through_iff] at *
    omega
  unfold paid
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases x : e.what.act with
    | paid j l o b =>
      cases k : e.time.through u with
      | true => simp [postings,x,k,dates _ k,ShareBack.byPerson]; exact Nat.add_le_add_left ih _
      | false =>
        cases d : e.time.through t <;> simp [postings,x,k,d,ShareBack.byPerson] <;> omega
    | demand | judgment => simpa [postings,x] using ih



theorem noRevival {a m p o q z} (e : account a m p = some ⟨o,q,z⟩)
    (zero : z.openAmount = 0) (t) (le : a.cut.through t = true) (es) (n) :
    claim (later a t es) n p = none := by
  obtain ⟨_,_,v,h,_,size,count,b,tally,balance⟩ := (account_iff ..).mp e
  have bound := balance.1
  rw [zero,Nat.add_zero,size] at bound
  have pos := Nat.mul_pos (frame h.origin).2.2.2 (positive h.subject)
  have cover : (duty a.r).face * v.factor ≤ b * q.count := by
    have r := balance.2.1
    omega
  have bp : 0 < b := by
    apply Classical.byContradiction
    intro bad
    have eq : b = 0 := by omega
    rw [eq,Nat.zero_mul] at cover
    omega
  obtain ⟨w,i,_,u,k,x,r⟩ := paymentWitness tally bp
  cases y : claim (later a t es) n p with
  | none => rfl
  | some line =>
    obtain ⟨item,d⟩ := line
    obtain ⟨_,_,nonzero,c,j,g,_,b',tally',amount⟩ := (recourse_iff ..).mp y
    have early : Applies a n j := by
      refine ⟨h.origin,g.subject,?_⟩
      intro f mem time
      apply g.repayments f (Joint.append.mpr (.inl mem))
      change f.time.through t = true
      simp only [Moment.through_iff] at time le ⊢
      omega
    obtain ⟨_,rfl⟩ := noSwitch h early i u r
    have inc : b ≤ b' := by
      rw [← (tally_iff ..).mpr tally,← (tally_iff ..).mpr tally']
      change _ ≤ paid t p (a.r.internal ++ es)
      rw [paid_append]
      exact Nat.le_trans (grows le p _) (Nat.le_add_right ..)
    have mul := Nat.mul_le_mul_right q.count inc
    change d.count = (names a.r).length at c
    change d.total + b' * d.count = (duty a.r).face * v.factor at amount
    rw [c,← count] at amount
    omega





theorem bridge (a m p o q) :
    (Payout.ledger a.r = some (Payout.filled a.r) ∧ claim a m p = some (o,q)) ↔
    ∃ u v n, portion a p = some u ∧ Warrant a m v ∧ Returns a v.object ∧
      o = v.object ∧ Tally a.cut p a.r.internal n ∧ 0 < q.total ∧ q.count = u.count ∧
      q.total + n * u.count = u.total * v.factor := by
  rw [recourse_iff]
  constructor
  · rintro ⟨_,i,j,k,c,v,g,rfl,n,b,d⟩
    exact ⟨External.Schedule.Expense.unit a.r,v,n,
      (portion_iff ..).mpr ⟨g.origin,i,j,rfl,rfl⟩,g.subject,g.repayments,rfl,b,k,c,by rwa [c] at d⟩
  rintro ⟨u,v,n,h,w,r,rfl,b,k,c,d⟩
  obtain ⟨g,i,j,f,l⟩ := (portion_iff ..).mp h
  rw [f] at d
  exact ⟨(Payout.performance_iff ..).mpr g.performance,i,j,k,c.trans l,v,
    ⟨g,w,r⟩,rfl,n,b,by rwa [c]⟩



def via (a : Review) (j : Person) := {a with r := {a.r with holder := j}}

theorem redirected {a} (g : Grounds a) {j} (i : j ∈ BurdenSeveral.Portions.holders a.r) :
    Grounds (via a j) :=
  ⟨⟨g.performance.solidary,g.performance.payer,i,g.performance.valid,g.performance.paid⟩,
    g.goods,g.divisible,g.uniform,g.outlay,g.complete,g.dates,g.closed,g.ordered,g.separate,
    g.clean,g.ordinary⟩

theorem readdress {a : Review} (h : a.r.holder ∈ BurdenSeveral.Portions.holders a.r)
    {j} (i : j ∈ BurdenSeveral.Portions.holders a.r) (p m o q) :
    claim (via a j) m p = some (o,q) ↔ claim a m p = some (o,q) := by
  rw [recourse_iff,recourse_iff]
  constructor
  · rintro ⟨b,k,x,c,v,g,e,t⟩
    exact ⟨b,k,x,c,v,⟨redirected g.origin h,g.subject,g.repayments⟩,e,t⟩
  rintro ⟨b,k,x,c,v,g,e,t⟩
  exact ⟨b,k,x,c,v,⟨redirected g.origin i,g.subject,g.repayments⟩,e,t⟩

end Dogma.Plural.RecourseGoods
