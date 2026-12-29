import Dogma.InsideShareNet
import Dogma.InsideShareText
import Dogma.PluralRequests



set_option autoImplicit false
set_option maxHeartbeats 220000
namespace Dogma.Plural.InsideShare
open External External.Schedule ShareBack Contract
open External.Schedule.Expense (Request duty names othersDue)
open BurdenSeveral.Portions (sumOf)



structure Sheet where
  second : Person
  third : Person
  paid : Triple
  shares : Triple
  pay : Transfers
  deriving Repr, DecidableEq

def seats : List Person → Option (Person × Person)
  | [j,k] => some (j,k)
  | _ => none

theorem seats_iff (ps j k) : seats ps=some (j,k) ↔ ps=[j,k] := by
  match ps with
  | [] | [_] | [_,_] | _::_::_::_ => simp [seats]

def rows (p j k : Person) (d : Triple) : Table := [(p,d.a),(j,d.b),(k,d.c)]

def readRows (p j k : Person) : Table → Option Triple
  | [(u,a),(v,b),(w,c)] => if p=u ∧ j=v ∧ k=w then some ⟨a,b,c⟩ else none
  | _ => none

theorem rows_iff (p j k xs d) : readRows p j k xs=some d ↔ xs=rows p j k d := by
  cases d
  match xs with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [readRows,rows]
  | [(u,a),(v,b),(w,c)] =>
    simp only [readRows,ite_some_none_eq_some,Triple.mk.injEq,rows,List.cons.injEq,
      Prod.mk.injEq,and_true]
    constructor
    · rintro ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
      exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    rintro ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

def prices (p j k : Person) : Pact → Option Triple
  | .price xs => (Named.arrange [p,j,k] xs).bind (readRows p j k)
  | .personal _ => none

theorem prices_iff (p j k t d) : prices p j k t=some d ↔
    ∃ xs, t=.price xs ∧ Named.Same [p,j,k] xs (rows p j k d) := by
  cases t <;> simp [prices,Option.bind_eq_some,rows_iff,Named.arrange_iff]



def contributions (r : Request) (j k : Person) (z : View) : Triple :=
  ⟨(Payout.snapshot r z).used,
   sumOf (Payout.part r z (Portion.payer j)) (Payout.rights r),
   sumOf (Payout.part r z (Portion.payer k)) (Payout.rights r)⟩

def payments (r : Request) (j k : Person) : Option Triple := do
  let l ← Payout.ledger r
  if l.unpaid=0 then Schedule.read r.x (fun z => some (contributions r j k z))
  else none

def Paid (r : Request) (j k : Person) (x : Triple) :=
  Payout.Scope r ∧ ∃ l : Payout.Ledger, l.unpaid=0 ∧ ∀ z, World r.x z →
    Payout.snapshot r z=l ∧ contributions r j k z=x

theorem payments_iff (r j k x) : payments r j k=some x ↔ Paid r j k x := by
  simp only [payments,bind,Option.bind_eq_some,Payout.ledger_iff,Paid]
  constructor
  · rintro ⟨l,⟨s,h⟩,t⟩
    split at t
    · rename_i a
      have b := ((Schedule.exactly ..).mp t).2
      exact ⟨s,l,a,fun z w => ⟨h z w,Option.some.inj (b z w)⟩⟩
    contradiction
  rintro ⟨s,l,a,h⟩
  refine ⟨l,⟨s,fun z w => (h z w).1⟩,?_⟩
  rw [if_pos a,Schedule.exactly]
  exact ⟨s.valid,fun z w => congrArg some (h z w).2⟩

def first (r : Request) :=
  r.x.c.scale==1 && Foreign.money (duty r).object && r.expense==.yes &&
  Trace.ordered r.internal && Payout.separateRows r &&
  r.internal.all (fun v => !insideTransfer (duty r) r.x.asOf v)

structure Initial (r : Request) : Prop where
  scale : r.x.c.scale=1
  cash : ∃ m,(duty r).object=.money m
  cost : r.expense=.yes
  ordered : Trace.Admissible r.internal
  separate : Payout.Separate r
  fresh : ∀ v∈r.internal,insideTransfer (duty r) r.x.asOf v=false

theorem first_iff (r) : first r=true ↔ Initial r := by
  simp only [first,Bool.and_eq_true,beq_iff_eq,Foreign.money_iff,Trace.ordered_iff,
    Payout.separate_iff,List.all_eq_true,Bool.not_eq_true',and_assoc]
  exact ⟨fun ⟨u,c,g,o,s,f⟩ => ⟨u,c,g,o,s,f⟩,
    fun h => ⟨h.scale,h.cash,h.cost,h.ordered,h.separate,h.fresh⟩⟩

def remit (n : Nat) (shared : Bool) (x d : Triple) :=
  if 0<x.a ∧ (shared=true ↔ 0<x.b+x.c) ∧ d.total=n ∧ x.total=d.total then
    some (moves x d)
  else none

theorem remit_iff (n shared x d s) : remit n shared x d=some s ↔
    0<x.a ∧ (shared=true ↔ 0<x.b+x.c) ∧ d.total=n ∧ Direct x d s := by
  simp only [remit,ite_some_none_eq_some,←moves_iff,and_assoc]

def plan (r : Request) (e : Edition) (j k : Person) := do
  let d ← prices r.payer j k e.deed.terms
  let x ← payments r j k
  let s ← remit (duty r).face e.shared x d
  return Sheet.mk j k x d s

def calculate (r : Request) (vs : List Voice) (e : Edition) :=
  if accepted r vs e && first r then
    (seats (othersDue r)).bind fun jk => plan r e jk.1 jk.2
  else none

structure Solution (r : Request) (vs : List Voice) (e : Edition) (s : Sheet) : Prop where
  text : Current r (material r vs) e
  initial : Initial r
  seats : othersDue r=[s.second,s.third]
  named : ∃ xs, e.deed.terms=.price xs ∧ Named.Same [r.payer,s.second,s.third] xs
    (rows r.payer s.second s.third s.shares)
  paid : Paid r s.second s.third s.paid
  payer : 0<s.paid.a
  condition : e.shared=true ↔ 0<s.paid.b+s.paid.c
  whole : s.shares.total=(duty r).face
  transfers : Direct s.paid s.shares s.pay

theorem calculate_iff (r vs e s) : calculate r vs e=some s ↔ Solution r vs e s := by
  unfold calculate
  constructor
  · intro h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true,accepted_iff,first_iff] at g
      obtain ⟨⟨j,k⟩,b,t⟩ := Option.bind_eq_some.mp h
      simp only [plan,bind,Option.bind_eq_some,pure,Option.some.injEq] at t
      obtain ⟨d,a,x,u,y,v,rfl⟩ := t
      obtain ⟨p,c,n,f⟩ := (remit_iff ..).mp v
      exact ⟨g.1,g.2,(seats_iff ..).mp b,(prices_iff ..).mp a,
        (payments_iff ..).mp u,p,c,n,f⟩
    contradiction
  intro h
  rw [if_pos ((Bool.and_eq_true ..).mpr ⟨(accepted_iff ..).mpr h.text,
    (first_iff ..).mpr h.initial⟩), (seats_iff ..).mpr h.seats]
  change plan r e s.second s.third=some s
  simp only [plan,bind,Option.bind_eq_some,pure,Option.some.injEq]
  exact ⟨_,(prices_iff ..).mpr h.named,_,(payments_iff ..).mpr h.paid,
    _,(remit_iff ..).mpr ⟨h.payer,h.condition,h.whole,h.transfers⟩,rfl⟩



def allocation (r : Request) (vs : List Voice) (e : Edition) : Option Triple := do
  if !accepted r vs e then none else
    let jk ← seats (othersDue r)
    let d ← prices r.payer jk.1 jk.2 e.deed.terms
    if d.total=(duty r).face then some d else none

theorem allocation_iff (r vs e d) : allocation r vs e=some d ↔
    Current r (material r vs) e ∧ d.total=(duty r).face ∧
    ∃ j k xs, othersDue r=[j,k] ∧ e.deed.terms=.price xs ∧
      Named.Same [r.payer,j,k] xs (rows r.payer j k d) := by
  rw [←accepted_iff]
  cases b : accepted r vs e with
  | false => simp [allocation,b]
  | true =>
    simp only [allocation,b,Bool.not_true,Bool.false_eq_true,if_false,true_and,
      bind,Option.bind_eq_some,ite_some_none_eq_some]
    constructor
    · rintro ⟨⟨j,k⟩,h,u,v,w,rfl⟩
      obtain ⟨xs,g,n⟩ := (prices_iff ..).mp v
      exact ⟨w,j,k,xs,(seats_iff ..).mp h,g,n⟩
    rintro ⟨w,j,k,xs,h,g,n⟩
    exact ⟨_,(seats_iff ..).mpr h,d,(prices_iff ..).mpr ⟨xs,g,n⟩,w,rfl⟩

theorem authorized {r vs e s} (h : Solution r vs e s) :
    allocation r vs e=some s.shares := by
  obtain ⟨xs,c,m⟩ := h.named
  exact (allocation_iff ..).mpr ⟨h.text,h.whole,_,_,xs,h.seats,c,m⟩

theorem unique {r vs e f s t} (h : Solution r vs e s) (g : Solution r vs f t) :
    e=f ∧ s=t := by
  have seat := List.cons.inj (h.seats.symm.trans g.seats)
  have a := seat.1
  have b := (List.cons.inj seat.2).1
  have pay := (payments_iff ..).mpr h.paid
  rw [a,b,(payments_iff ..).mpr g.paid] at pay
  have u := Option.some.inj pay
  have q : e.shared=f.shared := by
    apply Bool.eq_iff_iff.mpr
    rw [h.condition,g.condition,u]
  obtain rfl := uniqueText h.text g.text q
  exact ⟨rfl,Option.some.inj (((calculate_iff ..).mpr h).symm.trans ((calculate_iff ..).mpr g))⟩



def search (f : Edition → Option Sheet) : List Voice → Option (Edition × Sheet)
  | [] => none
  | v::ws => match f v.text with
    | none => search f ws
    | some s => some (v.text,s)

theorem search_iff (f : Edition → Option Sheet) (ws : List Voice) (e : Edition) (s : Sheet)
    (single : ∀ a b x y, f a=some x → f b=some y → a=b ∧ x=y) :
    search f ws=some (e,s) ↔ f e=some s ∧ ∃ v∈ws,v.text=e := by
  induction ws with
  | nil => simp [search]
  | cons v ws ih =>
    rw [search]
    cases a : f v.text with
    | none =>
      change search f ws=some (e,s) ↔ _
      rw [ih]
      constructor
      · rintro ⟨g,w,i,t⟩
        exact ⟨g,w,.tail _ i,t⟩
      rintro ⟨g,w,i,rfl⟩
      rcases List.mem_cons.mp i with rfl|m
      · rw [g] at a
        contradiction
      exact ⟨g,w,m,rfl⟩
    | some t =>
      change some (v.text,t)=some (e,s) ↔ _
      rw [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨a,v,.head _,rfl⟩
      exact fun h => single _ _ _ _ a h.1

def conclude (r : Request) (vs : List Voice) := search (calculate r vs) (material r vs)

theorem conclude_iff (r vs e s) : conclude r vs=some (e,s) ↔ Solution r vs e s := by
  rw [conclude,search_iff,calculate_iff]
  · exact ⟨And.left,fun h => ⟨h,witness h.text.active⟩⟩
  exact fun _ _ _ _ h k => unique ((calculate_iff ..).mp h) ((calculate_iff ..).mp k)

theorem noResult (r vs) : conclude r vs=none ↔ ∀ e s, ¬Solution r vs e s := by
  simp only [←conclude_iff]
  cases conclude r vs with
  | none => simp
  | some u => cases u; simp

theorem holder {r : Request} {v : Voice} (vs)
    (f : Frame (duty r)) (m : v.who∈(duty r).group.holders.ids) :
    conclude r (v::vs)=conclude r vs := by
  have same : calculate r (v::vs)=calculate r vs := by
    funext e
    rw [calculate,independent vs e f m,calculate]
  rw [conclude,creditor vs f m,same,conclude]

theorem priorPayment {r : Request} (vs) {v} (m : v∈r.internal)
    (i : insideTransfer (duty r) r.x.asOf v=true) : conclude r vs=none := by
  apply (noResult ..).mpr
  intro e s h
  have t := h.initial.fresh v m
  rw [i] at t
  contradiction




def inspect (r : Request) (vs : List Voice) (p k : Person) (n : Nat) :=
  ((Payout.ledger r,Schedule.balance r.x p k,Schedule.ask r.x p k n),conclude r vs)

theorem outside (r t : Request) (vs ws p k n)
    (hx : r.x=t.x) (hp : r.payer=t.payer) (hk : r.holder=t.holder) :
    (inspect r vs p k n).1=(inspect t ws p k n).1 := by
  cases r
  cases t
  simp only at hx hp hk
  subst_vars
  rfl

theorem posted {r vs e s} (h : Solution r vs e s) :
    Payout.ledger r=some ⟨Payout.sent r,s.paid.a,s.paid.b+s.paid.c,0⟩ ∧
    s.paid.total=(duty r).face ∧ (∃ z, World r.x z) := by
  obtain ⟨sc,l,zero,all⟩ := h.paid
  have a : Payout.ledger r=some l := (Payout.ledger_iff ..).mpr ⟨sc,fun z w => (all z w).1⟩
  obtain ⟨z,w⟩ := present _ sc.valid
  have used : l.used=s.paid.a := by rw [←(all z w).1,←(all z w).2]; rfl
  have total := ((moves_iff ..).mpr h.transfers).1.trans h.whole
  have b := Payout.conservation_iff a
  have size : Expense.size r=(duty r).face := by simp [Expense.size,h.initial.scale]
  have c := b.2.2.1
  rw [size,used,zero] at c
  have rest : l.byOthers=s.paid.b+s.paid.c := by unfold Triple.total at total; omega
  refine ⟨?_,total,z,w⟩
  rw [a,←b.1,←used,←rest,←zero]

theorem closed {r vs e s} (h : Solution r vs e s) (p k : Person)
    (m : about r.x.c p k=true) :
    Schedule.balance r.x p k=some 0 ∧ ∀ n, Schedule.ask r.x p k n=some false := by
  have g := (Payout.discharged_iff (posted h).1).mp rfl p k m
  obtain ⟨cap,t,v,c⟩ := (Schedule.discharged ..).mp g
  refine ⟨g,fun n => (Schedule.claim ..).mpr ⟨⟨cap,t⟩,v,?_⟩⟩
  intro z w
  constructor
  · rintro ⟨_,_,pos,_,a,b,u⟩
    obtain rfl := Option.some.inj (b.symm.trans t)
    have := c z w
    omega
  intro u
  contradiction



theorem noDouble {r vs e s} (h : Solution r vs e s) :
    s.pay.gives.total=s.pay.gets.total ∧ s.pay.gets.total≤(duty r).face ∧
    (∀ xs w ys, wires r.x=xs++w::ys → ∀ u∈ys,w.uid≠u.uid) ∧
    (e.shared=true → Payout.award r=none) := by
  have a := posted h
  have b := conserved h.transfers
  refine ⟨b.1, Nat.le_trans b.2.1 (Nat.le_of_eq a.2.1),?_,?_⟩
  · exact fun xs w ys g u i => Payout.noReplay a.1 xs w ys g u i
  intro sh
  cases g : Payout.award r with
  | none => rfl
  | some y =>
    have full := (Payout.payment_iff ..).mpr ((Payout.award_iff ..).mp g).1.paid
    have z := congrArg Payout.Ledger.byOthers (Option.some.inj (a.1.symm.trans full))
    exact (Nat.ne_of_gt (h.condition.mp sh) z).elim

theorem onePayer {r vs e s} (h : Solution r vs e s) (m : e.shared=false) :
    s.paid=⟨(duty r).face,0,0⟩ ∧ s.pay=⟨0,0,s.shares.b,0,s.shares.c,0⟩ ∧
    s.shares.a+s.pay.gets.a=(duty r).face ∧ Payout.Performance r := by
  have g := posted h
  have u : ¬0<s.paid.b+s.paid.c := by rw [←h.condition,m];decide
  have f := g.2.1
  have d := h.whole
  unfold Triple.total at d f
  have eq : s.paid=⟨(duty r).face,0,0⟩ := by
    have a : s.paid.a=(duty r).face := by omega
    have b : s.paid.b=0 := by omega
    have c : s.paid.c=0 := by omega
    exact (show s.paid=⟨s.paid.a,s.paid.b,s.paid.c⟩ from rfl).trans (by rw [a,b,c])
  have t : s.pay=⟨0,0,s.shares.b,0,s.shares.c,0⟩ := by
    rw [determined h.transfers,eq]
    simp only [moves,send,Transfers.mk.injEq]
    omega
  refine ⟨eq,t,?_,(Payout.performance_iff ..).mp ?_⟩
  · simp only [t,Transfers.gets]; omega
  simp [g.1,eq,Payout.filled,Expense.size,h.initial.scale]




theorem fullByOne {r vs e s} (h : Solution r vs e s) {t : Request}
    (same : t.x=r.x) (full : Payout.Performance t) :
    r.payer=t.payer ∧ e.shared=false := by
  have scope := h.paid.1
  obtain ⟨z,w⟩ := present _ scope.valid
  have amount : sumOf (Payout.part r z (Payout.own r)) (Payout.rights r)=s.paid.a :=
    congrArg Payout.Ledger.used (((Payout.ledger_iff ..).mp (posted h).1).2 z w)
  have all (k) (m : k∈Payout.rights r) :
      Payout.part r z (Portion.payer t.payer) k=BurdenSeveral.Portions.due r k := by
    have i : k∈BurdenSeveral.Portions.holders r := by
      unfold Payout.rights at m
      split at m
      · simp at m
        exact m.symm ▸ scope.holder
      exact m
    have ok : about r.x.c r.payer k=true := (endpoints ..).mpr ⟨scope.payer,i⟩
    obtain ⟨n,b,a⟩ := Payout.covers
      ((Payout.payment_iff ..).mp ((Payout.performance_iff ..).mpr full))
      r.payer k (by rw [same];exact ok)
    rw [same] at a b
    obtain ⟨j,c,_,u⟩ := (Schedule.contribution ..).mp a
    obtain rfl := Option.some.inj (b.symm.trans c)
    rw [Option.some.inj (c.symm.trans (scope.amounts _ m))] at u
    exact u _ w
  have eq : r.payer=t.payer := by
    by_cases a : r.payer=t.payer
    · exact a
    have empty : s.paid.a=0 := by
      rw [←amount,Payout.zeroSum]
      intro k m
      have b := Payout.twoPayers a (picked z.chosen) (BurdenSeveral.Portions.due r k)
        (entries r.x r.payer k)
      have u := all k m
      unfold Payout.part credited at u ⊢
      unfold Payout.own
      omega
    exact (Nat.ne_of_gt h.payer empty).elim
  have total : s.paid.a=Expense.size r := by
    rw [←amount,←scope.total]
    apply BurdenSeveral.Portions.equalSum
    intro k m
    unfold Payout.own
    rw [eq]
    exact all k m
  have f := (posted h).2.1
  simp only [Expense.size,h.initial.scale,Nat.mul_one] at total
  unfold Triple.total at f
  exact ⟨eq,Bool.eq_false_iff.mpr fun b => by have := h.condition.mp b; omega⟩

theorem excludesFull {r vs e s} (h : Solution r vs e s) (m : e.shared=true)
    (t : Request) (same : t.x=r.x) : Payout.award t=none := by
  cases a : Payout.award t with
  | none => rfl
  | some y =>
    have p := ((Payout.award_iff ..).mp a).1.paid
    have b := (fullByOne h same ((Payout.performance_iff ..).mp
      ((Payout.payment_iff ..).mpr p))).2
    rw [m] at b
    contradiction

theorem oneRequest {r vs e s f t} (h : Solution r vs e s) (p : Person)
    (g : Solution {r with payer:=p} vs f t) : p=r.payer ∧ f=e ∧ t=s := by
  have eq : p=r.payer := by
    cases a : e.shared with
    | false => exact (fullByOne g (t:=r) rfl (onePayer h a).2.2.2).1
    | true =>
      cases b : f.shared with
      | false => exact (fullByOne h (t:={r with payer:=p}) rfl (onePayer g b).2.2.2).1.symm
      | true =>
        have k := g.text.active
        have m := h.text.active
        have u := h.text.alone f (b.trans a.symm)
          ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,.inl b⟩
        have v := g.text.alone e (a.trans b.symm)
          ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,.inl a⟩
        have same : f=e := by
          rcases u with j|⟨x,_⟩
          · exact j
          rcases v with j|⟨_,y⟩
          · exact j.symm
          rw [y] at x
          contradiction
        exact g.text.payer.symm.trans ((congrArg (fun i => i.deed.payer) same).trans h.text.payer)
  subst p
  exact ⟨rfl,unique g h⟩



theorem otherTwo (r : Request) (j k : Person)
    (seated : othersDue r=[j,k]) (distinct : Many.Distinct [r.payer,j,k])
    (v : Portion.Pick) (ws : List Active.Wire) (n : Nat)
    (ok : ∀ w∈ws,w.what.giver∈names r) :
    Portion.amount (fun w => !(Payout.own r w)) v n ws =
      Portion.amount (Portion.payer j) v n ws + Portion.amount (Portion.payer k) v n ws := by
  rw [←Many.distinct_iff] at distinct
  simp [Many.distinct] at distinct
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih =>
    have u := ih (n-Portion.units v w) (fun a m => ok a (.tail _ m))
    simp only [Portion.amount,u]
    by_cases a : w.what.giver=r.payer
    · simp [Payout.own,Portion.payer,a,distinct]
    have m : w.what.giver ∈ othersDue r :=
      List.mem_filter.mpr ⟨ok _ (.head _),(bne_iff_ne ..).mpr a⟩
    simp [seated] at m
    rcases m with b|b
    · simp [Payout.own,Portion.payer,b,Ne.symm distinct.1.1,distinct,Nat.add_assoc]
    · simp [Payout.own,Portion.payer,b,Ne.symm distinct.1.2,Ne.symm distinct.2]
      omega

theorem receiptSum {r j k x} (h : Paid r j k x) (seated : othersDue r=[j,k])
    (distinct : Many.Distinct [r.payer,j,k]) : x.total=Expense.size r := by
  obtain ⟨sc,l,z0,p⟩ := h
  obtain ⟨z,w⟩ := present _ sc.valid
  have a := Payout.counted sc z
  have clear : (Payout.snapshot r z).unpaid=0 :=
    (congrArg Payout.Ledger.unpaid (p z w).1).trans z0
  have other : (Payout.snapshot r z).byOthers=x.b+x.c := by
    rw [←(p z w).2]
    simp only [Payout.snapshot,contributions]
    induction Payout.rights r with
    | nil => rfl
    | cons i is ih =>
      have eq : Payout.part r z (fun u => !(Payout.own r u)) i =
          Payout.part r z (Portion.payer j) i + Payout.part r z (Portion.payer k) i :=
        otherTwo r j k seated distinct _ _ _ fun u m =>
          (sc.valid.2.2.2.2.2.2 u (List.mem_filter.mp m).1).1
      simp only [sumOf,eq,ih]
      omega
  have one : (Payout.snapshot r z).used=x.a := congrArg Triple.a (p z w).2
  rw [one,other,clear] at a
  unfold Triple.total
  omega



theorem payable_iff (r vs e j k x d) :
    (∃ u, conclude r vs=some (e,⟨j,k,x,d,u⟩)) ↔
    allocation r vs e=some d ∧ Initial r ∧ othersDue r=[j,k] ∧
    Paid r j k x ∧ 0<x.a ∧ (e.shared=true ↔ 0<x.b+x.c) := by
  simp only [conclude_iff]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨authorized h,h.initial,h.seats,h.paid,h.payer,h.condition⟩
  rintro ⟨a,i,b,h,g,c⟩
  obtain ⟨t,n,m,l,xs,v,term,dv⟩ := (allocation_iff ..).mp a
  rw [b] at v
  obtain ⟨rfl,rfl⟩ : j=m ∧ k=l := by simpa using v
  have sum := receiptSum h b dv.1
  rw [Expense.size,i.scale,Nat.mul_one,←n] at sum
  exact ⟨moves x d,t,i,b,⟨xs,term,dv⟩,h,g,c,n,attainable sum⟩



def forSingle (r : Request) (vs : List Voice) (e : Edition) : Request :=
  {r with signatures:=marks (material r vs) e}

theorem selected {r vs e s} (h : Solution r vs e s) (m : e.shared=false) :
    Expense.Sole (forSingle r vs e) e.deed ∧
    ∀ p, Payout.claim (forSingle r vs e) p=none := by
  have ok : Expense.Applies (forSingle r vs e) e.deed := by
    apply (Expense.applicable ..).mp
    have a := (live_iff ..).mpr h.text.active
    simp only [live,m,Bool.false_eq_true,if_false] at a
    exact a
  refine ⟨⟨ok,h.text.identity,h.text.payer,?_⟩,?_⟩
  · intro d k
    obtain ⟨a,i,rfl⟩ := Expense.signed _ _ k
    obtain ⟨v,g,rfl⟩ := List.mem_map.mp i
    exact congrArg Edition.deed ((beq_iff_eq ..).mp (List.mem_filter.mp g).2)
  intro p
  cases a : Payout.claim (forSingle r vs e) p with
  | none => rfl
  | some q => exact (((Payout.claim_iff ..).mp a).1.1.terms _ ok).elim



theorem oldSingle {r vs e s} (h : Solution r vs e s) (m : e.shared=false)
    (order : names r=[r.payer,s.second,s.third]) :
    Payout.award (forSingle r vs e)=some (.agreed e.deed
      (.costs [(s.second,s.shares.b),(s.third,s.shares.c)])) := by
  have a := (Payout.performance_iff ..).mpr (onePayer h m).2.2.2
  have g := h.initial
  refine (Payout.award_iff ..).mpr
    ⟨⟨(Payout.payment_iff _).mp a,g.cash,g.cost,h.text.complete,g.ordered,g.fresh,g.separate⟩,
      (selected h m).1,?_⟩
  obtain ⟨xs,t,u⟩ := h.named
  have frame : Frame (duty r) := ((JointDuty.determined_iff ..).mp h.text.joint).1
  have shape : Division (duty r) .payers (rows r.payer s.second s.third s.shares) := by
    refine ⟨frame,order.symm,?_⟩
    simpa [rows,sum,Triple.total,Nat.add_assoc] using h.whole
  have n := u.1
  rw [←Many.distinct_iff] at n
  simp [Many.distinct] at n
  change usually (duty r) r.payer (.set (accord e.deed _))=_
  apply (usually_cash ..).mpr
  refine .inr ⟨_,xs,rows r.payer s.second s.third s.shares,rfl,t,?_,?_⟩
  · change Named.Same (names r) xs (rows r.payer s.second s.third s.shares)
    rw [order]
    exact u
  apply (bill_iff ..).mpr
  exact ⟨_,⟨shape,.inl rfl⟩,by simp [rows,List.filter,
    (bne_iff_ne ..).mpr (Ne.symm n.1.1),(bne_iff_ne ..).mpr (Ne.symm n.1.2)]⟩

end Dogma.Plural.InsideShare
