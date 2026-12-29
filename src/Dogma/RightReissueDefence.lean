import Dogma.RightReissueClaim
import Dogma.AttachedDefence





set_option autoImplicit false
namespace Dogma.RightReissue.Sale
open AttachedDefence
open Obligations.Surety (DebtorPosition)


def coherent (f : File) (a : Papers) :=
  Trace.ordered (ledger f a).rows &&
  decide (PartialExchange.read (ledger f a) (nowAt f) = some (sums f a))

def Common (f : File) (a : Papers) :=
  Trace.Admissible (ledger f a).rows ∧
  PartialExchange.Facts (ledger f a) (nowAt f) (sums f a)

theorem coherent_iff (f a) : coherent f a=true ↔ Common f a := by
  simp [coherent,Common,Trace.ordered_iff,PartialExchange.read_iff]

def available (f : File) (a : Papers) (s : DebtorPosition) :=
  if coherent f a then right f a s else none

def hear (f : File) (a : Papers) (s : DebtorPosition) (l : Option Letter) (t : Moment) :=
  if coherent f a then AttachedDefence.run f a s l t else none

theorem available_iff (f a s n) :
    available f a s = some n ↔ Common f a ∧ Accessible f a s n := by
  rw [← coherent_iff,← right_iff]; cases h : coherent f a <;> simp [available,h]

theorem hear_iff (f a s l t y) :
    hear f a s l t = some y ↔ Common f a ∧ Verdict f a s l t y := by
  rw [← coherent_iff,← decision]; cases h : coherent f a <;> simp [hear,h]

theorem possible (f a s n) :
    (∃ l t y, l.what.action.size=n ∧ hear f a s (some l) t=some y ∧ y.outcome=.exercised) ↔
    Common f a ∧ Possible f a s n := by
  rw [← coherent_iff,← possible_iff]
  cases h : coherent f a <;> simp [hear,h]


def comparable (f : File) (a : Papers) (p : PartialExchange.Act) (t : Moment) :=
  coherent f a && PartialExchange.notice (ledger f a) p t && p.v.action == .abandon &&
  (nowAt f).earlier p.time &&
  decide (PartialExchange.read (ledger f a) p.time = some (sums f a))

theorem comparable_iff (f a p t) :
    comparable f a p t = true ↔ Common f a ∧ SameSale f a p t := by
  simp [comparable,coherent_iff,SameSale,PartialExchange.notice_iff,PartialExchange.read_iff,and_assoc]

theorem linked (f a s p t) (h : AttachedDefence.Admissible f a) (g : comparable f a p t=true) :
    (∃ l v y, l.what.action.size=p.amount ∧ hear f a s (some l) v=some y ∧
      y.outcome=.exercised) ↔ Known a s ∧ method (relief a)≠.independentGuarantee ∧
      ∃ r, PartialExchange.effect (ledger f a) p t=some r := by
  obtain ⟨c,u⟩ := (comparable_iff ..).mp g
  rw [possible,and_iff_right c,← possible_iff,linkedRefusal _ _ _ _ _ h u]

end Dogma.RightReissue.Sale

namespace Dogma.RightReissue.Plea
open Backing Backing.Return Backing.Return.RetainedRight
open Personal.Plea.Catalogue (Writing entitled restored oppose canPlead)
open Obligations.Surety (DebtorPosition)
open AttachedDefence (Letter Answer)

structure Request where
  paper : Deal
  writing : Writing
  position : DebtorPosition
  call : Item AttachedDefence.Demand
  ticket : Lot



def gross (z : Finding) := z.lot.receipt.what.units
def returned (z : Finding) := gross z - z.final.debt.balance
def limit (f : File) (z : Finding) :=
  f.first.note.conditions.principalLimit.getD (gross z)

def alleged (b : Book) (z : Finding) : Bond :=
  let k : Ground := match z.final.debt.basis with
    | .contract => .agreement
    | .restitution => .restitution
  {b.link.main with basis:=k, units:=gross z}

def demand (b : Book) (f : File) (z : Finding) : AttachedDefence.Demand :=
  ⟨alleged b z,b.link.beneficiary,b.link.provider,.collect,min (gross z) (limit f z)⟩

def identifiers (f : File) (e : Event) :=
  (currentRows.map Entry.act).map Item.uid
where currentRows := (Common.current (add f e)).rows

def fits (b : Book) (f : File) (e : Event) (z : Finding) (q : Request) :=
  b.link.method == .surety && f.first.note.conditions.effective &&
  f.first.note.conditions.securedId == b.link.main.key && z.final.applies &&
  f.first.deadline.through f.cut && e.time.earlier f.cut &&
  q.call.time == f.cut && q.call.deal == q.paper && q.paper != b.link.main.deal &&
  decide (q.call.uid ∉ identifiers f e) && decide (q.ticket=z.lot) &&
  q.call.what == demand b f z && decide (0 < q.call.what.amount)

def Called (b : Book) (f : File) (e : Event) (z : Finding) (q : Request) :=
  b.link.method=.surety ∧ f.first.note.conditions.effective=true ∧
  f.first.note.conditions.securedId=b.link.main.key ∧ z.final.applies=true ∧
  f.first.deadline.through f.cut=true ∧ e.time.earlier f.cut=true ∧
  q.call.time=f.cut ∧ q.call.deal=q.paper ∧ q.paper≠b.link.main.deal ∧
  q.call.uid ∉ identifiers f e ∧ q.ticket=z.lot ∧
  q.call.what=demand b f z ∧ 0 < q.call.what.amount

theorem fits_iff (b f e z q) : fits b f e z q=true ↔ Called b f e z q := by
  simp [fits,Called,and_assoc]

def served (f : File) (e : Event) (q : Request) (l : Letter) (t : Moment) :=
  l.deal==q.paper && l.uid != q.call.uid && decide (l.uid ∉ identifiers f e) &&
  l.what.answers==q.call && l.what.author==q.call.what.against &&
  l.what.inNameOf==l.what.author && l.what.toParty==q.call.what.creditor &&
  l.what.debtor==q.call.what.main.debtor && l.what.ground==q.ticket.held.b &&
  l.what.action.how==.decline && q.call.time.earlier l.time &&
  l.what.received.any (fun r => r.inside l.time t)

def Served (f : File) (e : Event) (q : Request) (l : Letter) (t : Moment) :=
  l.deal=q.paper ∧ l.uid≠q.call.uid ∧ l.uid ∉ identifiers f e ∧
  l.what.answers=q.call ∧ l.what.author=q.call.what.against ∧
  l.what.inNameOf=l.what.author ∧ l.what.toParty=q.call.what.creditor ∧
  l.what.debtor=q.call.what.main.debtor ∧ l.what.ground=q.ticket.held.b ∧
  l.what.action.how=.decline ∧ q.call.time.earlier l.time=true ∧
  ∃ r, l.what.received=some r ∧ l.time.through r=true ∧ r.through t=true

theorem served_iff (f e q l t) : served f e q l t=true ↔ Served f e q l t := by
  cases h : l.what.received <;> simp [served,Served,h,Option.any,Moment.inside,and_assoc]

def power (z : Finding) (q : Request) :=
  entitled .combined q.writing z.lot.receipt.uid (returned z) q.position



theorem extent {v id b f e z} (h : z ∈ run v id b f e) (q : Request) :
    power z q + z.final.debt.balance = gross z ∧
    power z q = gross z - z.prior.debt.balance + e.what.units ∧
    0 < power z q ∧ power z q ≤ z.final.back := by
  have sz := (priorReceipt h).2.2.2.2.1
  have qty := agrees h
  have d := (settlement h).1
  have p := ((run_iff ..).mp h).1.2.2.1.2.2.2
  have a := ((run_iff ..).mp h).2.2.1.2.1
  have sum := (accounts a).2.2.1
  have seen := (priorReceipt h).2.1
  have u : z.lot.receipt ∈ past f := (origin ((run_iff ..).mp h).1.2.2.2.1).1
  have total : gross z ≤ z.prior.taken := by
    have aux (i : Event) (c : Bond) (xs : History) (dt : Moment)
        (inList : i ∈ xs) (yes : Qualifies c i) (ok : i.time.through dt=true) :
        i.what.units ≤ volume c dt xs := by
      induction xs with
      | nil => cases inList
      | cons x xs ih =>
        rw [volume]
        rcases List.mem_cons.mp inList with rfl|j
        · rw [if_pos ⟨ok,(direct_iff ..).mpr yes⟩]; omega
        · have k := ih j; omega
    have law := ((run_iff ..).mp h).2.1.2.1
    rw [← ((counted_iff ..).mp law.1).2.1]
    have issued := (priorReceipt h).2.2.1
    rw [((run_iff ..).mp h).1.1] at issued
    exact aux _ _ _ _ u issued seen
  have old := (accounts ((run_iff ..).mp h).2.1.2.1).2.2.1
  have add := (settlement h).2.1
  simp only [power,restored,returned,gross] at *
  omega


def DebtorMay (z : Finding) (n : Nat) :=
  0<n ∧ n + z.final.debt.balance ≤ gross z

theorem transfer {v id b f e z} (h : z ∈ run v id b f e) (q : Request) (n : Nat) :
    (0<n ∧ oppose .combined q.writing z.lot.receipt.uid (returned z) q.position n = some n)
      ↔ DebtorMay z n := by
  have bound := (extent h q).1
  simp only [power,restored] at bound
  rw [canPlead]
  unfold DebtorMay
  omega

def valid (f : File) (e : Event) (z : Finding) (q : Request) (l : Letter) (t : Moment) :=
  served f e q l t && decide (0 < l.what.action.size ∧ l.what.action.size ≤ power z q)

def Effective (f : File) (e : Event) (z : Finding) (q : Request) (l : Letter) (t : Moment) :=
  Served f e q l t ∧ DebtorMay z l.what.action.size

theorem valid_iff {v id b f e z} (h : z ∈ run v id b f e) (q l t) :
    valid f e z q l t = true ↔ Effective f e z q l t := by
  have bound := (extent h q).1
  simp only [valid,Effective,DebtorMay,Bool.and_eq_true,decide_eq_true_eq,served_iff]
  exact and_congr_right fun _ => by omega



def answer (f : File) (e : Event) (z : Finding) (q : Request) (m : Option Letter)
    (t : Moment) : Answer :=
  match m with
  | none => ⟨q.call,power z q,.openCall,0,0,q.call.what.amount⟩
  | some l =>
    if valid f e z q l t then
      let n := l.what.action.size
      let r := min (gross z - n) (limit f z)
      ⟨q.call,power z q,.exercised,n,q.call.what.amount-r,r⟩
    else ⟨q.call,power z q,.ineffective,0,0,q.call.what.amount⟩

def hear (id : Evidence) (b : Book) (f : File) (e : Event) (q : Request)
    (m : Option Letter) (t : Moment) :=
  ((run .relative id b f e).filter fun z =>
    fits b f e z q && q.call.time.through t).map fun z => (z,answer f e z q m t)

def Reply (f : File) (e : Event) (z : Finding) (q : Request) (m : Option Letter)
    (t : Moment) (y : Answer) :=
  match m with
  | none => y=Answer.mk q.call (returned z) .openCall 0 0 q.call.what.amount
  | some l =>
    (Effective f e z q l t ∧ ∃ d r,
      AttachedDefence.Bounded (gross z-l.what.action.size) (limit f z) r ∧
      d+r=q.call.what.amount ∧ y=Answer.mk q.call (returned z) .exercised l.what.action.size d r) ∨
    (¬Effective f e z q l t ∧ y=Answer.mk q.call (returned z) .ineffective 0 0 q.call.what.amount)

theorem answer_iff {id b f e z q} (h : z ∈ run .relative id b f e) (c : Called b f e z q)
    (m t y) : answer f e z q m t = y ↔ Reply f e z q m t y := by
  have eq : q.call.what.amount=min (gross z) (limit f z) := by
    rw [c.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  cases m with
  | none => simp [answer,Reply,power,restored,eq_comm]
  | some l =>
    by_cases a : Effective f e z q l t
    · simp only [answer,valid_iff h,Reply,a,if_true,true_and,not_true_eq_false,
        false_and,or_false,power,restored,AttachedDefence.Bounded]
      constructor
      · rintro rfl
        refine ⟨_,_,?_,?_,rfl⟩ <;> omega
      · rintro ⟨d,r,w,g,rfl⟩
        have j : min (gross z-l.what.action.size) (limit f z)=r := by omega
        rw [j,show q.call.what.amount-r=d by omega]
    · simp [answer,valid_iff h,Reply,a,power,restored,eq_comm]

theorem hear_iff (id b f e q m t z y) :
    (z,y) ∈ hear id b f e q m t ↔
      Admissible .relative id b f e z ∧ Called b f e z q ∧
      q.call.time.through t=true ∧ Reply f e z q m t y := by
  rw [←run_iff]
  simp only [hear,List.mem_map,List.mem_filter,Bool.and_eq_true,fits_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨u,⟨a,c,w⟩,rfl,g⟩
    exact ⟨a,c,w,(answer_iff a c ..).mp g⟩
  · rintro ⟨a,c,w,g⟩
    exact ⟨_,⟨a,c,w⟩,rfl,(answer_iff a c ..).mpr g⟩

theorem exercise_iff (id b f e q l t z) :
    (∃ y, (z,y) ∈ hear id b f e q (some l) t ∧ y.outcome=.exercised) ↔
    Admissible .relative id b f e z ∧ Called b f e z q ∧ Effective f e z q l t := by
  constructor
  · rintro ⟨y,k,yes⟩
    obtain ⟨a,c,_,r⟩ := (hear_iff ..).mp k
    rcases r with ⟨g,_⟩ | ⟨_,rfl⟩
    · exact ⟨a,c,g⟩
    · contradiction
  · rintro ⟨a,c,g⟩
    have h := (run_iff ..).mpr a
    obtain ⟨_,_,_,_,_,_,_,_,_,_,lt,_,_,u,w⟩ := g.1
    have seen : q.call.time.through t=true := by
      simp only [Moment.before_iff,Moment.through_iff] at lt u w ⊢; omega
    refine ⟨answer f e z q (some l) t,(hear_iff ..).mpr
      ⟨a,c,seen,(answer_iff h c ..).mp rfl⟩,?_⟩
    simp [answer,valid_iff h,g]


theorem coverage {id b f e z q} (h : z ∈ run .relative id b f e) (c : Called b f e z q) :
    z.final.debt.due=z.final.debt.balance ∧
    q.call.what.main.basis=.restitution ∧
    (∀ k n, z.final.cover=.accessory k n ↔
      k=.restitution ∧ 0<n ∧ n=min z.final.debt.balance (limit f z)) ∧
    (z.final.cover=.absent ↔ z.final.debt.balance=0) := by
  obtain ⟨method,eff,key,applies,due,_,_,_,_,_,_,call,pos⟩ := c
  obtain ⟨_,basis,_,_,i,_,_,time,_⟩ := claim h
  obtain ⟨u,_,⟨g,a,_⟩,_⟩ := (run_iff ..).mp h
  have paper : f.first.note.conditions.method=.surety := by
    have same : f.first.link.method=f.first.note.conditions.method :=
      g.2.2.2.2.2.2.2.2.1.2.1
    rw [←same,←u.1,method]
  have cur : Current (adjust .relative z.final.debt f.first.note.conditions) z.final.debt := by
    simp [Current,adjust,basis,eff,paper,key,i]
  have dep : (adjust .relative z.final.debt f.first.note.conditions).method ≠
      .independentGuarantee := by simp [adjust,basis,paper]
  have small : z.final.debt.balance ≤ gross z := by have k := (extent h q).1; omega
  have bound : budget (adjust .relative z.final.debt f.first.note.conditions) z.final.debt =
      min z.final.debt.balance (limit f z) := by
    cases j : f.first.note.conditions.principalLimit <;>
      simp [budget,adjust,basis,limit,j,Option.elim,Nat.min_eq_left small]
  have supported (k n) : z.final.cover=.accessory k n ↔
      k=.restitution ∧ 0<n ∧ n=min z.final.debt.balance (limit f z) := by
    rw [a.2.2.2.2.1,← amount_iff]
    change (z.final.applies=true ∧ Current (adjust .relative z.final.debt f.first.note.conditions)
      z.final.debt ∧ (adjust .relative z.final.debt f.first.note.conditions).method ≠
        .independentGuarantee ∧ k=z.final.debt.basis ∧ 0<n ∧
        budget (adjust .relative z.final.debt f.first.note.conditions) z.final.debt=n) ↔ _
    rw [and_iff_right applies,and_iff_right cur,and_iff_right dep,basis,bound,eq_comm (b:=n)]
  rw [time,due,call]
  rw [call] at pos
  change 0 < min (gross z) (limit f z) at pos
  refine ⟨rfl,by simp [demand,alleged,basis],supported,?_⟩
  constructor
  · intro no
    have s := supported .restitution (min z.final.debt.balance (limit f z))
    rw [no] at s
    simp at s
    omega
  · intro zero
    cases j : z.final.cover with
    | absent => rfl
    | independentTerms => exact False.elim (dep (a.2.2.2.2.2.mp j).2.2)
    | accessory k n =>
      have s := (supported k n).mp j
      omega



theorem fullEffect {id b f e q l t z y}
    (h : (z,y) ∈ hear id b f e q (some l) t) (ok : y.outcome=.exercised)
    (all : y.opposed=y.available) :
    y.available + z.final.debt.balance = gross z ∧
    y.refused+y.remaining=q.call.what.amount ∧
    y.remaining=min z.final.debt.due (limit f z) ∧
    (y.remaining=0 ↔ z.final.cover=.absent) ∧
    (∀ k n, z.final.cover=.accessory k n ↔ k=.restitution ∧ 0<n ∧ n=y.remaining) := by
  obtain ⟨a,c,_,r⟩ := (hear_iff ..).mp h
  have mem := (run_iff ..).mpr a
  obtain ⟨due,_,cov,zero⟩ := coverage mem c
  have u := (extent mem q).1
  simp only [power,restored] at u
  rcases r with ⟨_,d,w,rng,sum,rfl⟩ | ⟨_,rfl⟩
  · change l.what.action.size = returned z at all
    unfold AttachedDefence.Bounded at rng
    have eq : w=min z.final.debt.balance (limit f z) := by omega
    have pos := c.2.2.2.2.2.2.2.2.2.2.2.2
    rw [c.2.2.2.2.2.2.2.2.2.2.2.1] at pos
    change 0 < min (gross z) (limit f z) at pos
    refine ⟨u,sum,by rw [due];exact eq,?_,?_⟩
    · rw [zero]; change w=0 ↔ _; omega
    · intro k n; change _ ↔ k=.restitution ∧ 0<n ∧ n=w; rw [eq,cov]
  · contradiction



def fresh : List Key → Key
  | [] => 0
  | i::is => i+1+fresh is

theorem unused (xs : List Key) : fresh xs ∉ xs := by
  have less : ∀ i ∈ xs, i < fresh xs := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro i m
      rw [fresh]
      rcases List.mem_cons.mp m with rfl|k
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
      · exact Nat.lt_of_lt_of_le (ih i k) (Nat.le_add_left _ _)
  exact fun m => Nat.lt_irrefl _ (less _ m)



theorem possible_iff (id b f e q z n) :
    (∃ l t y, l.what.action.size=n ∧ (z,y) ∈ hear id b f e q (some l) t ∧
      y.outcome=.exercised) ↔
    Admissible .relative id b f e z ∧ Called b f e z q ∧ DebtorMay z n := by
  constructor
  · rintro ⟨l,t,y,rfl,m,yes⟩
    obtain ⟨a,c,_,p⟩ := (exercise_iff ..).mp ⟨y,m,yes⟩
    exact ⟨a,c,p⟩
  · rintro ⟨a,c,p⟩
    let d : Moment := ⟨q.call.time.day+1,0⟩
    let l : Letter := ⟨fresh (q.call.uid :: identifiers f e),q.paper,d,
      ⟨q.call,q.call.what.against,q.call.what.against,q.call.what.creditor,
       q.call.what.main.debtor,q.ticket.held.b,⟨.decline,n⟩,some d⟩⟩
    have j := unused (q.call.uid :: identifiers f e)
    simp only [List.mem_cons,not_or] at j
    have s : Served f e q l d := by
      simp [Served,l,d,j.1,j.2,Moment.through,Moment.before_iff]
    obtain ⟨y,m,yes⟩ := (exercise_iff id b f e q l d z).mpr ⟨a,c,s,p⟩
    exact ⟨l,d,y,rfl,m,yes⟩

end Dogma.RightReissue.Plea
