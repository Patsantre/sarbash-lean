import Dogma.PartialShieldLaw





set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.PartialShield
open Arrangement Arrangement.Source Portion Fraction
open Fraction.Parallel (Cash)

structure Declaration where
  sender : Person
  target : Person
  request : Item Bond
  reason : Point
  received : Moment
  deriving Repr, DecidableEq



structure Argument where
  point : Point
  notice : Option Declaration
  substantiated : Bool
  deriving Repr, DecidableEq

structure Hearing where
  main : Argument
  others : List Argument
  deriving Repr, DecidableEq

def Hearing.all (s : Hearing) := s.main :: s.others

def Said (i : Input) (a : Argument) :=
  ∃ e, a.notice = some e ∧ e.sender = i.c.original.debtor ∧ e.target = i.c.i.surety ∧
    e.request = i.r ∧ e.reason = a.point ∧ i.r.time.earlier e.received = true ∧
    e.received.through i.a.cut = true ∧ Known i.h a.point.d e.received ∧
    InForce i.h a.point.d e.received

def saidHere (i : Input) (a : Argument) := a.notice.any fun e =>
  e.sender == i.c.original.debtor && e.target == i.c.i.surety &&
  e.request == i.r && e.reason == a.point && i.r.time.earlier e.received &&
  e.received.through i.a.cut && knew i.h a.point.d e.received &&
  alive i.h a.point.d e.received

theorem said_iff (i a) : saidHere i a = true ↔ Said i a := by
  cases e : a.notice <;>
    simp [saidHere,Said,Option.any,e,knew_iff,alive_iff,and_assoc]

def covers (g : Point) (j : Nat) :=
  g.part.all fun s => decide (s.lo ≤ j ∧ j < s.hi)

theorem covers_iff (g j) : covers g j = true ↔ Covers g j := by
  cases m : g.part <;> simp [covers,Covers,m,Option.all]



def closing (i : Input) := {i.r with time := i.a.cut}
def endBook (i : Input) := seen i.p (closing i)

def Coherent (i : Input) (s : Hearing) (b : Bond) :=
  EventKeys.Unique (s.all.map fun a => a.point.d.id) ∧
  (∀ a ∈ s.all, Located i b a.point) ∧
  Parallel.Checked i.a i.h (closing i) i.p b

def consistent (i : Input) (s : Hearing) (b : Bond) :=
  EventKeys.distinct (s.all.map fun a => a.point.d.id) &&
  s.all.all (fun a => located i b a.point) &&
  Parallel.matchesBook i.a i.h (closing i) i.p b

theorem consistent_iff (i s b) : consistent i s b = true ↔ Coherent i s b := by
  simp only [consistent,Coherent,Bool.and_eq_true,EventKeys.distinct_iff,
    List.all_eq_true,located_iff,Parallel.matches_iff,and_assoc]

def Can (i : Input) (g : Point) :=
  InForce i.h g.d i.r.time ∧ Within i.h g.d i.k ∧ ¬ Forfeit i.c i.h i.w i.v g.d

def Possible (i : Input) (s : Hearing) (j : Nat) :=
  ∃ a ∈ s.all, Can i a.point ∧ Covers a.point j

def Effective (i : Input) (a : Argument) (j : Nat) :=
  Can i a.point ∧ Said i a ∧ a.substantiated = true ∧ Covers a.point j

def Shielded (i : Input) (s : Hearing) (closed j : Nat) :=
  closed ≤ j ∧ ∃ a ∈ s.all, Effective i a j

def possible (i : Input) (s : Hearing) (j : Nat) :=
  s.all.any fun a => status i a.point == Outcome.mayRaise && covers a.point j

def acts (i : Input) (a : Argument) (j : Nat) :=
  status i a.point == Outcome.mayRaise && saidHere i a && a.substantiated && covers a.point j

def shield (i : Input) (s : Hearing) (closed j : Nat) :=
  decide (closed ≤ j) && s.all.any (fun a => acts i a j)

theorem possible_iff {i g b} (f : Valid i g b) (s j) :
    possible i s j = true ↔ Possible i s j := by
  simp only [possible,Possible,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    status_iff f,covers_iff]
  rfl

theorem acts_iff {i g b} (f : Valid i g b) (a j) :
    acts i a j = true ↔ Effective i a j := by
  simp only [acts,Effective,Bool.and_eq_true,beq_iff_eq,status_iff f,said_iff,
    covers_iff,and_assoc]
  rfl

theorem shield_iff {i g b} (f : Valid i g b) (s closed j) :
    shield i s closed j = true ↔ Shielded i s closed j := by
  simp only [shield,Shielded,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,acts_iff f]



def tally (p : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally p start n + if p (start+n) then 1 else 0

inductive Count (P : Nat → Prop) (start : Nat) : Nat → Nat → Prop
  | nil : Count P start 0 0
  | hit {n m} : Count P start n m → P (start+n) → Count P start (n+1) (m+1)
  | miss {n m} : Count P start n m → ¬ P (start+n) → Count P start (n+1) m

theorem tally_iff {p : Nat → Bool} {P : Nat → Prop} (e : ∀ j, p j = true ↔ P j)
    (start n m) : tally p start n = m ↔ Count P start n m := by
  constructor
  · rintro rfl
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [tally]
      split
      · exact .hit ih ((e _).mp (by assumption))
      · exact .miss ih (fun h => (by assumption : ¬ p (start+n) = true) ((e _).mpr h))
  intro h
  induction h with
  | nil => rfl
  | hit _ y ih => rw [tally,ih,if_pos ((e _).mpr y)]
  | miss _ y ih => rw [tally,ih,if_neg (fun z => y ((e _).mp z)),Nat.add_zero]

theorem monotone {p q : Nat → Bool} (le : ∀ j, p j = true → q j = true)
    (start n) : tally p start n ≤ tally q start n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally,tally]
    apply Nat.add_le_add ih
    split
    · rw [if_pos (le _ (by assumption))]; exact Nat.le_refl _
    · exact Nat.zero_le _

theorem union_count (p q : Nat → Bool) (start n) :
    tally (fun j => p j || q j) start n + tally (fun j => p j && q j) start n =
      tally p start n + tally q start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally]
    by_cases a : p (start+n) = true <;> by_cases b : q (start+n) = true <;>
      simp [Bool.or_eq_true,Bool.and_eq_true,a,b] <;> omega

theorem oneBand (g start n) : tally (covers g) start n = width g start n := by
  induction n with
  | zero => cases m : g.part <;> simp [width,m,tally] <;> omega
  | succ n ih =>
    rw [tally,ih]
    cases m : g.part with
    | none => simp [width,covers,m,Option.all]
    | some s =>
      simp only [width,covers,m,Option.all,decide_eq_true_eq]
      split <;> omega

theorem capped (p : Nat → Bool) (closed start n : Nat)
    (h : ∀ j, p j = true → closed ≤ j) :
    tally p start n ≤ start + n - max closed start := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally]
    split
    · have := h (start+n) (by assumption); omega
    · omega



def stands (i : Input) (closed : Nat) (a : Argument) (j : Nat) :=
  decide (closed ≤ j) && acts i a j

theorem pair_count (i a b closed start n) :
    tally (shield i ⟨a,[b]⟩ closed) start n +
      tally (fun j => stands i closed a j && stands i closed b j) start n =
    tally (stands i closed a) start n + tally (stands i closed b) start n := by
  have eq : shield i ⟨a,[b]⟩ closed = fun j =>
      stands i closed a j || stands i closed b j := by
    funext j
    simp [stands,shield,Hearing.all,Bool.and_or_distrib_left]
  rw [eq,union_count]

structure Decision where
  atRequest : Over.Answer
  finalCash : Account
  availableUnits : Nat
  blocked : Nat
  deriving Repr, DecidableEq



def Decision.paidLater (y : Decision) :=
  min y.atRequest.demand.credited (y.finalCash.credited - y.atRequest.cash.credited)
def Decision.left (y : Decision) :=
  y.atRequest.demand.credited - y.paidLater - y.blocked
def Decision.unasked (y : Decision) :=
  y.finalCash.openAmount - (y.left + y.blocked)
def Decision.refused (y : Decision) :=
  y.atRequest.demand.extra + y.paidLater + y.blocked

def weigh (i : Input) (s : Hearing) (u : Over.Answer) : Decision :=
  let c := balance u.title i.a.cut (endBook i)
  ⟨u,c,tally (possible i s) u.cash.credited u.demand.credited,
    tally (shield i s c.credited) u.cash.credited u.demand.credited⟩

def run (i : Input) (s : Hearing) : List (Cash × Decision) :=
  ((read i s.main.point).filter fun y => consistent i s y.2.title).map
    fun y => (y.1,weigh i s y.2)

theorem run_entry (i s es y) : (es,y) ∈ run i s ↔
    ∃ u, (es,u) ∈ read i s.main.point ∧ Coherent i s u.title ∧ weigh i s u = y := by
  simp only [run,List.mem_map,List.mem_filter,consistent_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,u⟩,⟨ok,c⟩,rfl,rfl⟩
    exact ⟨u,ok,c,rfl⟩
  · rintro ⟨u,h,c,rfl⟩; exact ⟨(es,u),⟨h,c⟩,rfl,rfl⟩



def Decided (i : Input) (s : Hearing) (es : Cash) (y : Decision) :=
  let u := y.atRequest
  Answered i s.main.point es u ∧ Coherent i s u.title ∧
  (∃ n, Received u.title i.a.cut (endBook i) n ∧ Balances u.title.units n y.finalCash) ∧
  Count (Possible i s) u.cash.credited u.demand.credited y.availableUnits ∧
  Count (Shielded i s y.finalCash.credited) u.cash.credited u.demand.credited y.blocked

theorem run_iff (i s es y) : (es,y) ∈ run i s ↔ Decided i s es y := by
  rw [run_entry]
  constructor
  · rintro ⟨u,h,c,rfl⟩
    have t := (answer_iff ..).mp h
    exact ⟨t,c,(Dogma.balance_iff ..).mp rfl,
      (tally_iff (possible_iff t.1 s) ..).mp rfl,
      (tally_iff (shield_iff t.1 s _) ..).mp rfl⟩
  rintro ⟨h,c,b,v,d⟩
  refine ⟨_,(answer_iff ..).mpr h,c,?_⟩
  simp only [weigh,(Dogma.balance_iff ..).mpr b,
    (tally_iff (possible_iff h.1 s) ..).mpr v,
    (tally_iff (shield_iff h.1 s _) ..).mpr d]

theorem rejected_iff (i s) : run i s = [] ↔
    ¬ ∃ b, Valid i s.main.point b ∧ Coherent i s b := by
  constructor
  · rintro h ⟨b,f,c⟩
    have p := (entry i s.main.point _ _).mpr ⟨b,f,Parallel.allPaid ..,rfl⟩
    have y := (run_entry i s _ _).mpr ⟨_,p,c,rfl⟩
    rw [h] at y
    contradiction
  intro no
  cases t : run i s with
  | nil => rfl
  | cons p ps =>
    obtain ⟨es,y⟩ := p
    have m : (es,y) ∈ run i s := by rw [t]; simp
    obtain ⟨r,c,_⟩ := (run_iff ..).mp m
    exact (no ⟨_,r.1,c⟩).elim

theorem visible (b : Bond) (t : Moment) (xs : Cash) :
    volume b t (xs.filter fun e => e.time.through t) = volume b t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.time.through t <;> simp [List.filter,h,volume,ih]

theorem moreCash {i s es y} (m : (es,y) ∈ run i s) :
    y.atRequest.cash.credited ≤ y.finalCash.credited := by
  obtain ⟨⟨f,t,v,_⟩,_,c,_⟩ := (run_iff ..).mp m
  have low := Parallel.lower t y.atRequest.title
  have high := cut_monotone y.atRequest.title i.p.cash i.r.time i.a.cut f.2.2.1.2.2.1
  simp only [seen,visible] at low
  rw [← (Dogma.balance_iff ..).mpr v,← (Dogma.balance_iff ..).mpr c]
  simp only [balance,settle,endBook,seen,closing,visible]
  omega

theorem notPaid (start close qty : Nat) (more : start ≤ close) :
    qty - min qty (close-start) = start + qty - max close start := by
  rw [Nat.max_eq_left more]
  omega

theorem afterBound (start close open1 qty : Nat) (h : start + qty ≤ close + open1) :
    start + qty - max close start ≤ open1 := by omega

theorem decompose {late qty stop left : Nat}
    (h : late ≤ qty) (p : stop ≤ qty - late) (e : left = qty - late - stop) :
    late + stop + left = qty := by omega

theorem splitAmounts {start close open0 open1 total qty other extra req useable stop : Nat}
    (more : start ≤ close) (t : start + open0 = total) (u : qty + other = open0)
    (v : qty + extra = req) (bal : close + open1 = total)
    (up : useable ≤ start + qty - max 0 start)
    (cap : stop ≤ start + qty - max close start)
    {late left rest refused : Nat}
    (hl : late = min qty (close-start)) (he : left = qty-late-stop)
    (hr : rest = open1-(left+stop)) (hf : refused = extra+late+stop) :
    useable ≤ qty ∧ late + stop + left = qty ∧ refused + left = req ∧
    close + stop + left + rest = total ∧ stop + left + rest = open1 ∧
    (refused = req ↔ stop = qty-late) := by
  have lim : useable ≤ qty := by
    rwa [Nat.max_eq_right (Nat.zero_le _),Nat.add_sub_cancel_left] at up
  have low : late ≤ qty := hl.symm ▸ Nat.min_le_left _ _
  have eq := notPaid start close qty more
  rw [← hl] at eq
  have cut : stop ≤ qty - late := eq.symm ▸ cap
  have add := decompose low cut he
  have hi : start + qty ≤ close + open1 := by
    rw [bal,← t,← u]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have e1 := afterBound _ _ _ _ hi
  rw [← eq] at e1
  clear up cap more hl eq t u hi he cut
  have tail : stop + left + rest = open1 := by omega
  clear hr e1
  exact ⟨lim,add,by omega,by omega,tail,by omega⟩



theorem limits {i s es y} (m : (es,y) ∈ run i s) :
    y.blocked ≤ y.availableUnits ∧ y.availableUnits ≤ y.atRequest.demand.credited ∧
    y.paidLater + y.blocked + y.left = y.atRequest.demand.credited ∧
    y.refused + y.left = i.r.what.units ∧
    y.finalCash.credited + y.blocked + y.left + y.unasked = y.atRequest.title.units ∧
    y.blocked + y.left + y.unasked = y.finalCash.openAmount ∧
    y.finalCash.credited + y.finalCash.extra = volume y.atRequest.title i.a.cut (endBook i) ∧
    (y.refused = i.r.what.units ↔
      y.blocked = y.atRequest.demand.credited - y.paidLater) := by
  have more := moreCash m
  obtain ⟨⟨f,_,_,_⟩,_,cash,p,q⟩ := (run_iff ..).mp m
  have r := (answer_iff ..).mpr ((run_iff ..).mp m).1
  obtain ⟨_,_,t,u,v,_⟩ := accounts r
  have c1 := (Dogma.balance_iff ..).mpr cash
  have c2 := (Dogma.settle_iff ..).mp c1
  have eq1 := (tally_iff (possible_iff f s) ..).mpr p
  have eq2 := (tally_iff (shield_iff f s _) ..).mpr q
  have le : y.blocked ≤ y.availableUnits := by
    rw [← eq1,← eq2]
    apply monotone
    intro j z
    obtain ⟨_,a,mem,can,_,_,scope⟩ := (shield_iff f ..).mp z
    exact (possible_iff f ..).mpr ⟨a,mem,can,scope⟩
  have up := capped (possible i s) 0 y.atRequest.cash.credited y.atRequest.demand.credited
    (fun _ _ => Nat.zero_le _)
  have cap := capped (shield i s y.finalCash.credited) y.finalCash.credited
    y.atRequest.cash.credited y.atRequest.demand.credited (fun _ e => ((shield_iff f ..).mp e).1)
  rw [eq1] at up
  rw [eq2] at cap
  obtain ⟨bal,act,_⟩ := c2
  obtain ⟨lim,sum,n,tt,rest,e⟩ := splitAmounts more t u v bal up cap
    (late := y.paidLater) (left := y.left) (rest := y.unasked) (refused := y.refused)
    rfl rfl rfl rfl
  exact ⟨le,lim,sum,n,tt,rest,act,e⟩

theorem positive {p : Nat → Bool} {P : Nat → Prop} (e : ∀ j, p j = true ↔ P j)
    (start n) : 0 < tally p start n ↔ ∃ j, start ≤ j ∧ j < start+n ∧ P j := by
  induction n with
  | zero =>
    refine ⟨fun h => by contradiction,?_⟩
    rintro ⟨_,a,b,_⟩; omega
  | succ n ih =>
    rw [tally]
    constructor
    · intro y
      by_cases h : p (start+n) = true
      · exact ⟨start+n,by omega,by omega,(e _).mp h⟩
      rw [if_neg h,Nat.add_zero] at y
      obtain ⟨j,a,b,k⟩ := ih.mp y
      exact ⟨j,a,by omega,k⟩
    rintro ⟨j,a,b,k⟩
    by_cases h : j = start+n
    · subst j; rw [if_pos ((e _).mpr k)]; omega
    have := ih.mpr ⟨j,a,by omega,k⟩
    omega

theorem blocked_iff {i s es y} (m : (es,y) ∈ run i s) :
    0 < y.blocked ↔
    ∃ j, y.atRequest.cash.credited ≤ j ∧
      j < y.atRequest.cash.credited + y.atRequest.demand.credited ∧
      y.finalCash.credited ≤ j ∧ ∃ a ∈ s.all, Effective i a j := by
  obtain ⟨t,_,_,_,q⟩ := (run_iff ..).mp m
  rw [← (tally_iff (shield_iff t.1 s _) ..).mpr q,positive (shield_iff t.1 s _)]
  rfl

theorem single {i a es y} (h : (es,y) ∈ run i ⟨a,[]⟩) :
    y.availableUnits = (if y.atRequest.plea = some .mayRaise
      then amount a.point y.atRequest else 0) := by
  obtain ⟨t,_,_,p,_⟩ := (run_iff ..).mp h
  have eq := (tally_iff (possible_iff t.1 ⟨a,[]⟩) ..).mpr p
  have ok := (answer_iff ..).mpr t
  have condition := available ok .mayRaise
  rw [← status_iff t.1 a.point] at condition
  rw [← eq]
  by_cases v : status i a.point = .mayRaise
  · have he : possible i ⟨a,[]⟩ = covers a.point := by
      funext j; simp [possible,Hearing.all,v]
    rw [he,oneBand]
    split
    · rfl
    · next n =>
      have z : ¬ 0 < amount a.point y.atRequest := fun k => n (condition.mpr ⟨k,v⟩)
      exact Nat.eq_zero_of_not_pos z
  · have he : possible i ⟨a,[]⟩ = fun _ => false := by
      funext j; simp [possible,Hearing.all,v]
    have z (n start : Nat) : tally (fun _ => false) start n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [tally,ih]; rfl
    rw [he,z,if_neg (fun m => v (condition.mp m).2)]


theorem unique {i s es y z} (p : Decided i s es y) (q : Decided i s es z) :
    y = z := by
  obtain ⟨u,h,_,rfl⟩ := (run_entry ..).mp ((run_iff ..).mpr p)
  obtain ⟨v,k,_,rfl⟩ := (run_entry ..).mp ((run_iff ..).mpr q)
  obtain ⟨b,f,_,rfl⟩ := (entry ..).mp h
  obtain ⟨c,g,_,rfl⟩ := (entry ..).mp k
  have eq := Option.some.inj (((inspect_iff ..).mpr f).symm.trans ((inspect_iff ..).mpr g))
  rw [eq]

theorem skipPaid (p : Nat → Bool) (start close qty : Nat) (h : start ≤ close) :
    tally (fun j => decide (close ≤ j) && p j) start qty =
      tally p close (qty - min qty (close-start)) := by
  induction qty with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih]
    by_cases u : close ≤ start+n
    · have e : n+1 - min (n+1) (close-start) = (n - min n (close-start))+1 := by omega
      have a : close + (n - min n (close-start)) = start+n := by omega
      rw [e,tally,a,decide_eq_true u,Bool.true_and]
    · have e : n+1 - min (n+1) (close-start) = 0 := by omega
      have a : n - min n (close-start) = 0 := by omega
      rw [e,a,decide_eq_false u,Bool.false_and]
      rfl



theorem singleEffect {i a es y} (m : (es,y) ∈ run i ⟨a,[]⟩) (n : Nat) :
    y.blocked = n ↔
      ((Can i a.point ∧ Said i a ∧ a.substantiated = true) ∧
        width a.point y.finalCash.credited (y.atRequest.demand.credited-y.paidLater) = n) ∨
      (¬ (Can i a.point ∧ Said i a ∧ a.substantiated = true) ∧ n = 0) := by
  obtain ⟨f,_,_,_,q⟩ := (run_iff ..).mp m
  have z := (tally_iff (shield_iff f.1 ⟨a,[]⟩ _) ..).mpr q
  rw [← z]
  by_cases h : Can i a.point ∧ Said i a ∧ a.substantiated = true
  · have e : shield i ⟨a,[]⟩ y.finalCash.credited = fun j =>
        decide (y.finalCash.credited ≤ j) && covers a.point j := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [shield_iff f.1,Shielded,Hearing.all,List.mem_cons,List.not_mem_nil,
        or_false,exists_eq_left,Effective,Bool.and_eq_true,decide_eq_true_eq,covers_iff,
        h.1,h.2.1,h.2.2,true_and]
    rw [e,skipPaid _ _ _ _ (moreCash m),oneBand]
    simp only [h,true_and,not_true,false_and,or_false,Decision.paidLater]
  · have no : ¬ 0 < y.blocked := by
      rintro pos
      obtain ⟨_,_,_,_,b,hb,g,t,w,_⟩ := (blocked_iff m).mp pos
      have r : b = a := by simpa [Hearing.all] using hb
      subst b
      exact h ⟨g,t,w⟩
    rw [z,Nat.eq_zero_of_not_pos no]
    simp only [h,false_and,not_false_eq_true,true_and,false_or]
    exact eq_comm



def Split (i : Input) (s : Hearing) (es : Cash) (denied rest : Nat) :=
  ∃ b c q f z, Valid i s.main.point b ∧ Coherent i s b ∧
    Parallel.CutAt i.r.time (seen i.p i.r) es ∧
    (∃ n, Received b i.r.time es n ∧ Balances b.units n c) ∧
    Balances c.openAmount i.r.what.units q ∧
    (∃ n, Received b i.a.cut (endBook i) n ∧ Balances b.units n f) ∧
    Count (Shielded i s f.credited) c.credited q.credited z ∧
    q.extra + min q.credited (f.credited - c.credited) + z = denied ∧
    denied + rest = i.r.what.units

theorem split_iff (i s es denied rest) :
    (∃ y, (es,y) ∈ run i s ∧ y.refused = denied ∧ y.left = rest) ↔
      Split i s es denied rest := by
  constructor
  · rintro ⟨y,m,rfl,rfl⟩
    obtain ⟨⟨v,t,c,q,_⟩,co,f,_,z⟩ := (run_iff ..).mp m
    exact ⟨_,_,_,_,_,v,co,t,c,q,f,z,rfl,(limits m).2.2.2.1⟩
  rintro ⟨b,c,q,f,z,v,co,t,hc,hq,hf,hz,hd,hr⟩
  let u := answer i s.main.point b es
  have readOk : (es,u) ∈ read i s.main.point := (entry ..).mpr ⟨b,v,t,rfl⟩
  have m := (run_entry i s es _).mpr ⟨u,readOk,co,rfl⟩
  have cash := (Dogma.balance_iff ..).mpr hc
  have demand := (Dogma.settle_iff ..).mpr hq
  have final := (Dogma.balance_iff ..).mpr hf
  have count := (tally_iff (shield_iff v s f.credited) ..).mpr hz
  have e : (weigh i s u).refused = denied := by
    simp only [Decision.refused,Decision.paidLater,weigh,u,answer,cash,demand,final,count]
    exact hd
  have sum := (limits m).2.2.2.1
  rw [e] at sum
  exact ⟨_,m,e,Nat.add_left_cancel (sum.trans hr.symm)⟩

end Dogma.Personal.Alert.AfterPayment.PartialShield
