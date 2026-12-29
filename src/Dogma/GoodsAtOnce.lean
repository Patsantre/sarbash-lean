import Dogma.WireShares
import Dogma.RecourseBurden




set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Dogma.Plural.GoodsAtOnce
open Active External External.Schedule HolderCoincidence ShareBack.Contract
open External.Schedule.Expense (Request names duty size unit othersDue together)
open RecourseGoods (Review now)

structure Input where
  b : Record
  cut : Moment
  fungible : Evidence
  deriving Repr, DecidableEq

abbrev Input.r (i : Input) := i.b.r
def Input.review (i : Input) : Review := ⟨i.r,i.cut,i.fungible,none⟩

def ofReview (v : Review) (time : Timing) (known : Evidence) (edges : List (Key × Key)) :
    Input := ⟨⟨v.r,time,known,edges⟩,v.cut,v.fungible⟩




def ordinary (v : Review) : Bool :=
  RecourseGoods.material (duty v.r).object && !wholeThing (group v.r.x.c) &&
  v.fungible == .yes && v.r.expense == .yes && v.r.full == .yes &&
  v.r.x.asOf.through v.cut && decide (wires (now v).x = wires v.r.x) &&
  Trace.ordered v.r.internal && Payout.separateRows (now v) &&
  v.r.internal.all (fun e => !insideTransfer (duty v.r) v.r.x.asOf e) &&
  decide (RecourseGoods.terms v = .general)

structure Conditions (v : Review) : Prop where
  kind : ∃ k, (duty v.r).object = .thing k
  divisible : wholeThing (group v.r.x.c) = false
  uniform : v.fungible = .yes
  own : v.r.expense = .yes
  complete : v.r.full = .yes
  dates : v.r.x.asOf.through v.cut = true
  closed : wires (now v).x = wires v.r.x
  ordered : Trace.Admissible v.r.internal
  separate : Payout.Separate (now v)
  initial : ∀ e ∈ v.r.internal, insideTransfer (duty v.r) v.r.x.asOf e = false
  general : ∀ d, ¬ Expense.Applies (now v) d

theorem ordinary_iff (v) : ordinary v = true ↔ Conditions v := by
  simp only [ordinary,Bool.and_eq_true,RecourseGoods.material_iff,Bool.not_eq_true',
    beq_iff_eq,decide_eq_true_eq,Trace.ordered_iff,Payout.separate_iff,List.all_eq_true,
    RecourseGoods.general_iff,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,j,k,m⟩ => ⟨a,b,c,d,e,f,g,h,j,k,m⟩,
    fun h => ⟨h.kind,h.divisible,h.uniform,h.own,h.complete,h.dates,h.closed,
      h.ordered,h.separate,h.initial,h.general⟩⟩



def Enough (r : Request) :=
  ∀ k ∈ Payout.rights r, BurdenSeveral.Portions.due r k ≤
    value allIn (groupRows r (rows r) k)

theorem oneGiver {r : Request} (g : ∀ w ∈ rows r, w.what.giver = r.payer)
    {ys} (p : Within (rows r) ys) : Paid r ys ↔ Enough r := by
  have zero (xs : List Wire) (h : ∀ w ∈ xs, w.what.giver = r.payer) (n : Nat) :
      Portion.amount (foreignPart r) allIn n xs = 0 := by
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih =>
      have a : foreignPart r x = false := by
        simp [foreignPart,Payout.own,Portion.payer,h x (.head _)]
      simp [Portion.amount,a,ih (fun w m => h w (.tail _ m))]
  have same (k) : value allIn (groupRows r (rows r) k) = value allIn (groupRows r ys k) :=
    sameValue (p.perm.filter (atRight r k)) allIn
  constructor
  · intro a k m
    rw [same]
    exact (a k m).1
  intro a k m
  refine ⟨by rw [←same]; exact a k m,?_⟩
  exact zero (groupRows r ys k) (fun w t =>
    g w ((p.perm.mem _).mpr (List.mem_filter.mp t).1)) _




def covered (b : Record) : Bool :=
  let full := fun ys => decide ((book b.r ys).used = size b.r)
  if (rows b.r).all (Payout.own b.r) || check b then full (rows b.r)
  else (Exact.sequences (rows b.r)).all full

theorem covered_iff {b} (d : Exact.Dated b) :
    covered b = true ↔ ∀ ys, Within (rows b.r) ys → Paid b.r ys := by
  unfold covered
  by_cases ok : ((rows b.r).all (Payout.own b.r) || check b) = true
  · simp only [if_pos ok,decide_eq_true_eq,Exact.full_iff d]
    refine ⟨?_,fun h => h _ (original _)⟩
    intro h ys w
    rcases (Bool.or_eq_true ..).mp ok with g|k
    · have a : ∀ u ∈ rows b.r, u.what.giver = b.r.payer :=
        fun u m => eq_of_beq (List.all_eq_true.mp g u m)
      exact (oneGiver a w).mpr ((oneGiver a (original _)).mp h)
    apply (Exact.full_iff d _).mp
    rw [←invariant ((check_iff _).mp k) w]
    exact (Exact.full_iff d _).mpr h
  simp only [if_neg ok,List.all_eq_true,decide_eq_true_eq,Exact.sequences_iff d.fresh,
    Exact.full_iff d]




structure Facts (i : Input) : Prop where
  dated : Exact.Dated i.b
  inside : Conditions i.review
  payment : ∀ ys, Within (rows i.r) ys → Paid i.r ys

def ready (i : Input) := Exact.header i.b && ordinary i.review && covered i.b

theorem ready_iff (i) : ready i = true ↔ Facts i := by
  simp only [ready,Bool.and_eq_true,Exact.header_iff,ordinary_iff]
  exact ⟨fun ⟨⟨d,h⟩,p⟩ => ⟨d,h,(covered_iff d).mp p⟩,
    fun h => ⟨⟨h.dated,h.inside⟩,(covered_iff h.dated).mpr h.payment⟩⟩

structure Division where
  ledger : Payout.Ledger
  object : Object
  payer : Person
  parts : ShareBack.Fraction.Cash.Statement
  deriving Repr, DecidableEq

def run (i : Input) : Option Division :=
  if ready i then some ⟨book i.r (rows i.r),(duty i.r).object,i.r.payer,Payout.shares i.r⟩
  else none

theorem ledger {i} (h : Facts i) {ys} (w : Within (rows i.r) ys) :
    book i.r ys = Payout.filled i.r := by
  have u := (Exact.full_iff h.dated _).mpr (h.payment ys w)
  have c := Exact.conserved h.dated ys
  dsimp only at c
  rw [u] at c
  change size i.r + (book i.r ys).byOthers + (book i.r ys).unpaid = size i.r at c
  apply (Payout.Ledger.mk.injEq ..).mpr
  exact ⟨(sameValue w.perm (Payout.own i.r)).symm,u,
    show (book i.r ys).byOthers = 0 by omega,show (book i.r ys).unpaid = 0 by omega⟩

theorem run_iff (i z) : run i = some z ↔
    Facts i ∧ z = ⟨Payout.filled i.r,(duty i.r).object,i.r.payer,Payout.shares i.r⟩ := by
  rw [run,ite_some_none_eq_some,ready_iff]
  apply and_congr_right
  intro h
  rw [ledger h (original _),eq_comm]



def OnOrder (i : Input) (ys : List Wire) (z : Division) : Prop :=
  Paid i.r ys ∧ z.ledger = book i.r ys ∧
  z.object = (duty i.r).object ∧ z.payer = i.r.payer ∧
  z.parts.ownPart = z.parts.each ∧
  z.parts.people = (names i.r).filter (· != i.r.payer) ∧
  z.parts.each.total = (duty i.r).face ∧ z.parts.each.count = (names i.r).length ∧
  z.parts.together.total = z.parts.each.total * z.parts.people.length ∧
  z.parts.together.count = z.parts.each.count

theorem allOrders (i z) : run i = some z ↔ Exact.Dated i.b ∧ Conditions i.review ∧
    (∃ ys, Within (rows i.r) ys) ∧ ∀ ys, Within (rows i.r) ys → OnOrder i ys z := by
  rw [run_iff]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.dated,h.inside,⟨_,original _⟩,fun ys w =>
      ⟨h.payment ys w,(ledger h w).symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  rintro ⟨d,c,⟨ys,w⟩,a⟩
  have h : Facts i := ⟨d,c,fun y v => (a y v).1⟩
  obtain ⟨_,e,o,p,b,l,t,n,f,k⟩ := a ys w
  have q : z.parts.each = unit i.r := BurdenSeveral.ratio t n
  have r : z.parts.together = together i.r :=
    BurdenSeveral.ratio (by rw [f,t,l]; rfl) (k.trans n)
  exact ⟨h,(Division.mk.injEq ..).mpr ⟨e.trans (ledger h w),o,p,
    (ShareBack.Fraction.Cash.Statement.mk.injEq ..).mpr ⟨b.trans q,l,q,r⟩⟩⟩


def Division.burden (z : Division) (p : Person) :=
  if p = z.payer then some z.parts.ownPart
  else if p ∈ z.parts.people then some z.parts.each else none


def Division.recourse (z : Division) (p : Person) :=
  if p ∈ z.parts.people then some z.parts.each else none

def burden (i : Input) (p : Person) := (run i).bind (·.burden p)
def recourse (i : Input) (p : Person) := (run i).bind (·.recourse p)

theorem recourse_iff (i p q) : recourse i p = some q ↔ Facts i ∧
    p ∈ names i.r ∧ p ≠ i.r.payer ∧ q.total = (duty i.r).face ∧
    q.count = (names i.r).length := by
  cases q
  simp [recourse,Option.bind_eq_some,run_iff,Division.recourse,ite_some_none_eq_some,
    Payout.shares,Expense.othersDue,List.mem_filter,Expense.unit,and_assoc]
  intros
  exact and_congr eq_comm eq_comm

theorem burden_iff (i p q) : burden i p = some q ↔ Facts i ∧
    p ∈ names i.r ∧ q.total = (duty i.r).face ∧ q.count = (names i.r).length := by
  by_cases e : p = i.r.payer
  · subst p
    simp only [burden,Option.bind_eq_some,run_iff,Division.burden]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,k⟩
      simp only [if_true,Option.some.injEq] at k
      subst q
      exact ⟨h,h.dated.payer,rfl,rfl⟩
    rintro ⟨h,_,a,b⟩
    exact ⟨_,⟨h,rfl⟩,by rw [if_pos rfl]; exact congrArg some (BurdenSeveral.ratio a.symm b.symm)⟩
  have eq : burden i p = some q ↔ recourse i p = some q := by
    simp only [burden,recourse,Option.bind_eq_some,run_iff,Division.burden,Division.recourse]
    constructor <;> rintro ⟨_,⟨h,rfl⟩,k⟩ <;> exact ⟨_,⟨h,rfl⟩,by simpa only [if_neg e] using k⟩
  simp only [eq,recourse_iff,e,ne_eq,not_false_eq_true,true_and]

theorem integer_iff (i p m) : (recourse i p).bind Ratio.integer = some m ↔ Facts i ∧
    p ∈ names i.r ∧ p ≠ i.r.payer ∧ m * (names i.r).length = (duty i.r).face := by
  rw [Option.bind_eq_some]
  simp only [recourse_iff,Plural.integer_iff]
  constructor
  · rintro ⟨q,⟨h,a,b,t,n⟩,_,u⟩
    exact ⟨h,a,b,by rw [←n,←t,u]⟩
  rintro ⟨h,a,b,u⟩
  exact ⟨unit i.r,⟨h,a,b,rfl,rfl⟩,Nat.zero_lt_succ _,u⟩

theorem Facts.frame {i} (h : Facts i) : Frame (duty i.r) :=
  ((JointDuty.determined_iff ..).mp h.dated.solidary).1



theorem bothWays (i : Input) (p : Person) (o : Object) (q : Ratio) :
    (∃ z, run i = some z ∧ z.object = o ∧ z.ledger = Payout.filled i.r ∧
      z.burden i.r.payer = some q ∧ z.recourse p = some q) ↔
    Facts i ∧ o = (duty i.r).object ∧ p ∈ names i.r ∧ p ≠ i.r.payer ∧
      q.total = (duty i.r).face ∧ q.count = (names i.r).length := by
  constructor
  · rintro ⟨z,a,rfl,_,_,k⟩
    have hb := (recourse_iff ..).mp (Option.bind_eq_some.mpr ⟨z,a,k⟩)
    exact ⟨hb.1,by rw [((run_iff ..).mp a).2],hb.2⟩
  rintro ⟨h,rfl,m,n,t,c⟩
  obtain ⟨z,a,k⟩ := Option.bind_eq_some.mp ((recourse_iff ..).mpr ⟨h,m,n,t,c⟩)
  have own := (burden_iff ..).mpr ⟨h,h.dated.payer,t,c⟩
  rw [burden,a] at own
  exact ⟨z,a,by rw [((run_iff ..).mp a).2],by rw [((run_iff ..).mp a).2],own,k⟩




theorem byDeliveries {i : Input} (g : ∀ w ∈ rows i.r, w.what.giver = i.r.payer)
    (p : Person) (o : Object) (q : Ratio) :
    (∃ z, run i = some z ∧ z.object = o ∧ z.ledger = Payout.filled i.r ∧
      z.burden i.r.payer = some q ∧ z.recourse p = some q) ↔
    Exact.Dated i.b ∧ Conditions i.review ∧ Enough i.r ∧
    o = (duty i.r).object ∧ p ∈ names i.r ∧ p ≠ i.r.payer ∧
      q.total = (duty i.r).face ∧ q.count = (names i.r).length := by
  rw [bothWays]
  constructor
  · rintro ⟨h,a⟩
    exact ⟨h.dated,h.inside,(oneGiver g (original _)).mp (h.payment _ (original _)),a⟩
  rintro ⟨d,c,e,a⟩
  exact ⟨⟨d,c,fun _ w => (oneGiver g w).mpr e⟩,a⟩

theorem conserved {i z} (a : run i = some z) :
    Many.Distinct z.parts.people ∧ z.parts.people.length + 1 = (names i.r).length ∧
    0 < z.parts.each.count ∧ z.parts.ownPart = z.parts.each ∧
    z.parts.together.count = z.parts.each.count ∧
    z.parts.ownPart.total + z.parts.together.total = (duty i.r).face * z.parts.each.count ∧
    (∀ p, burden i p = some z.parts.each ↔ p ∈ names i.r) ∧
    (∀ p, recourse i p = some z.parts.each ↔ p ∈ names i.r ∧ p ≠ i.r.payer) ∧
    recourse i i.r.payer = none := by
  obtain ⟨h,rfl⟩ := (run_iff ..).mp a
  have d : Many.Distinct (names i.r) := h.frame.1
  have n : (othersDue i.r).length + 1 = (names i.r).length := by
    have len (xs : List Person) (k : Many.Distinct xs) :
        (xs.filter (· != i.r.payer)).length + (if i.r.payer ∈ xs then 1 else 0) = xs.length := by
      induction k with
      | nil => rfl
      | @cons p ps fresh _ ih =>
        by_cases e : i.r.payer = p
        · subst p
          simp [fresh,List.filter] at *
          omega
        simp [List.filter,e,(bne_iff_ne ..).mpr (Ne.symm e)] at *
        omega
    simpa only [if_pos h.dated.payer] using len _ d
  refine ⟨BurdenSeveral.distinctFilter d (· != i.r.payer),n,Nat.zero_lt_succ _,rfl,rfl,?_,?_,?_,?_⟩
  · change (duty i.r).face + (duty i.r).face * (othersDue i.r).length =
      (duty i.r).face * (names i.r).length
    rw [←n,Nat.mul_succ,Nat.add_comm]
  · exact fun p => (burden_iff ..).trans
      ⟨fun g => g.2.1,fun m => ⟨h,m,rfl,rfl⟩⟩
  · exact fun p => (recourse_iff ..).trans
      ⟨fun g => ⟨g.2.1,g.2.2.1⟩,fun m => ⟨h,m.1,m.2,rfl,rfl⟩⟩
  simp [recourse,a,Division.recourse,Payout.shares,Expense.othersDue,List.mem_filter]



theorem refused_iff (i : Input) : run i = none ↔
    ¬ Exact.Dated i.b ∨ ¬ Conditions i.review ∨
    ∃ ys, Within (rows i.r) ys ∧
      (0 < (book i.r ys).unpaid ∨ 0 < (book i.r ys).byOthers) := by
  have no : run i = none ↔ ¬ Facts i := by simp [run,ready_iff]
  rw [no]
  constructor
  · intro deny
    by_cases d : Exact.Dated i.b
    · by_cases c : Conditions i.review
      · right; right
        apply Classical.byContradiction
        intro clearAll
        apply deny
        refine ⟨d,c,fun ys w => (Exact.full_iff d _).mp ?_⟩
        have ok : ¬ (0 < (book i.r ys).unpaid ∨ 0 < (book i.r ys).byOthers) :=
          fun b => clearAll ⟨ys,w,b⟩
        have t := Exact.conserved d ys
        dsimp only at t
        change (book i.b.r ys).used = size i.b.r
        unfold Input.r at ok
        omega
      exact .inr (.inl c)
    exact .inl d
  rintro (d|c|⟨ys,w,k⟩) h
  · exact d h.dated
  · exact c h.inside
  rw [ledger h w] at k
  simp [Payout.filled] at k



theorem recourse_none_iff (i : Input) (p : Person) :
    recourse i p = none ↔ run i = none ∨ p ∉ names i.r ∨ p = i.r.payer := by
  cases e : run i with
  | none => simp [recourse,e]
  | some z =>
    obtain ⟨_,rfl⟩ := (run_iff ..).mp e
    by_cases m : p ∈ names i.r <;>
      simp [recourse,e,Division.recourse,Payout.shares,Expense.othersDue,List.mem_filter,m]

theorem noInteger (i : Input) (p : Person) :
    (recourse i p).bind Ratio.integer = none ↔
    recourse i p = none ∨ ¬ ∃ m, m * (names i.r).length = (duty i.r).face := by
  cases e : recourse i p with
  | none => simp
  | some q =>
    obtain ⟨_,_,_,t,c⟩ := (recourse_iff ..).mp e
    simp only [Option.bind,Option.some_ne_none,false_or]
    constructor
    · rintro x ⟨m,l⟩
      have pos : 0 < q.count := by rw [c]; exact Nat.zero_lt_succ _
      have u := (Plural.integer_iff q m).mpr ⟨pos,by rw [c,t,l]⟩
      rw [x] at u
      contradiction
    intro k
    cases f : q.integer with
    | none => rfl
    | some m => exact (k ⟨m,by rw [←c,←t]; exact ((Plural.integer_iff ..).mp f).2⟩).elim

theorem homogeneous {i z} (a : run i = some z) :
    (∃ k, z.object = .thing k) ∧
    ∀ ys, Within (rows i.r) ys → ∀ w ∈ ys, w.what.object = z.object ∧ 0 < w.what.units := by
  obtain ⟨h,rfl⟩ := (run_iff ..).mp a
  refine ⟨h.inside.kind,?_⟩
  intro ys v w m
  have e := (h.dated.receipts w ((v.perm.mem w).mpr m)).1.2.2.1
  exact ⟨e.2.2.1.2.2.2.1.symm,e.2.2.2⟩

theorem mixed {i : Input} {w : Wire} (m : w ∈ rows i.r)
    (bad : w.what.object ≠ (duty i.r).object) : run i = none := by
  cases e : run i with
  | none => rfl
  | some z =>
    have k := ((homogeneous e).2 _ (original _) w m).1
    rw [((run_iff ..).mp e).2] at k
    exact (bad k).elim

theorem special {i : Input} {d} (s : Expense.Applies (now i.review) d) :
    run i = none :=
  (refused_iff ..).mpr (.inr (.inl (fun c => c.general d s)))

theorem uncertain {i : Input}
    (bad : i.b.timing ≠ .exactMarks ∨ i.b.dependenciesKnown ≠ .yes) : run i = none :=
  (refused_iff ..).mpr (.inl fun d => bad.elim (· d.time) (· d.known))

theorem wrongOrder {i : Input} {ys} (w : Within (rows i.r) ys)
    (bad : ¬ Paid i.r ys) : run i = none := by
  cases e : run i with
  | none => rfl
  | some _ => exact (bad (((run_iff ..).mp e).1.payment ys w)).elim

end Dogma.Plural.GoodsAtOnce
