import Dogma.AttachedDefenceClaims
import Dogma.PartialExchange





set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3300000
namespace Dogma.AttachedDefence
open Personal.Plea.Bargain Personal.Promise
open Obligations.Surety (DebtorPosition)



theorem decline (x : History) (n : Nat) :
    ExchangeTime.Action.mk .decline n ∈
      ExchangeTime.remedies .with328 .explanation (reciprocal x) ↔
    0<n ∧ n≤protection x := by
  rw [ExchangeTime.remedies_iff]
  have eq : ExchangeTime.limit .with328 (reciprocal x) .decline =
      ExchangeTime.limit .with328 (reciprocal x) .stop := by
    cases h : x.exempt <;> simp [ExchangeTime.limit,reciprocal,h]
  simp only [ExchangeTime.may,eq,Bool.and_eq_true,decide_eq_true_eq,protection]
  cases ExchangeTime.available .explanation (reciprocal x) <;> simp <;> omega

def short (f : File) := if f.sale.exempt then 0 else price f - delivered f.sale

theorem fromRecord (f a) (h : Admissible f a) :
    protection f.sale=short f := by
  rw [reduced f.sale h.1]
  have e := h.2.1
  have k := h.1
  simp only [context,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at k
  unfold price at e
  have q : earned f.sale = delivered f.sale := by
    unfold earned
    split
    · omega
    · split <;> omega
  rw [q]; rfl



def unpaid (f : File) : Papers → Nat
  | .earnest x _ => price f - x.payment.sum
  | _ => price f

def Known (a : Papers) (s : DebtorPosition) :=
  method (relief a)=.surety ∨ method (relief a)=.independentGuarantee ∨ s=.silent

def Accessible (f : File) (a : Papers) (s : DebtorPosition) (n : Nat) :=
  Admissible f a ∧ Known a s ∧
  n=(if method (relief a)=.independentGuarantee then 0 else min (short f) (unpaid f a))

def point (f : File) : Guarantee.Autonomy.Pleas.Plea :=
  let n := protection f.sale
  ⟨f.sale.record.terms.articleKey,.main,f.sale.record.terms.deal,
    if n=0 then .no else .yes,decide (0<n)⟩

theorem excluded (f b) (h : Admissible f (.guarantee b)) :
    Guarantee.Autonomy.Pleas.mayUse .text b.text (point f)=false := by
  have u := (face _ _ h).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,j,_⟩ := (show Autonomous f b from u)
  rw [←Bool.not_eq_true,(Guarantee.Autonomy.Pleas.written ..).1,j]
  simp

def borrowed (f : File) (a : Papers) (s : DebtorPosition) : Option Nat :=
  let n := protection f.sale
  match a with
  | .surety _ w => some (Personal.Plea.Catalogue.entitled .combined w
      f.sale.record.terms.articleKey n s)
  | .guarantee b =>
    if Guarantee.Autonomy.Pleas.mayUse .text b.text (point f) then none else some 0
  | other => if s=.silent then some (min n (unpaid f other)) else none



def right (f : File) (a : Papers) (s : DebtorPosition) :=
  if fits f a then borrowed f a s else none

theorem right_iff (f a s n) : right f a s=some n ↔ Accessible f a s n := by
  unfold right Accessible
  by_cases h : Admissible f a
  · rw [if_pos ((admissible ..).mpr h)]
    have r := fromRecord _ _ h
    simp only [h,true_and]
    cases a with
    | surety c w =>
      have l : short f ≤ price f := by unfold short;split <;> omega
      simp [Known,method,relief,borrowed,Personal.Plea.Catalogue.restored,r,unpaid,
        Nat.min_eq_left l,eq_comm]
    | guarantee b => simp [borrowed,excluded f b h,Known,relief,method,eq_comm]
    | _ => by_cases t : s=.silent <;> simp [borrowed,t,Known,relief,method,r,eq_comm]
  · have j := mt (admissible f a).mp h
    simp [h,j]

def Possible (f : File) (a : Papers) (s : DebtorPosition) (n : Nat) :=
  Admissible f a ∧ Known a s ∧ method (relief a)≠.independentGuarantee ∧
  n≤unpaid f a ∧ ExchangeTime.Action.mk .decline n ∈
    ExchangeTime.remedies .with328 .explanation (reciprocal f.sale)

theorem transfer (f a s n) :
    (∃ k, right f a s=some k ∧ 0<n ∧ n≤k) ↔ Possible f a s n := by
  simp only [right_iff,Accessible,Possible,decline]
  constructor
  · rintro ⟨k,⟨h,b,rfl⟩,p,u⟩
    rw [fromRecord _ _ h]
    split at u
    · omega
    · rename_i e
      exact ⟨h,b,e,(Nat.le_min.mp u).2,p,(Nat.le_min.mp u).1⟩
  · rintro ⟨h,b,e,m,p,u⟩
    rw [fromRecord _ _ h] at u
    exact ⟨_,⟨h,b,rfl⟩,p,by rw [if_neg e];exact Nat.le_min.mpr ⟨u,m⟩⟩

structure Statement where
  answers : Item Demand
  author : Person
  inNameOf : Person
  toParty : Person
  debtor : Person
  ground : Bond
  action : ExchangeTime.Action
  received : Option Moment
  deriving Repr, DecidableEq

abbrev Letter := Item Statement

def served (f : File) (l : Letter) (t : Moment) :=
  let p := l.what
  l.deal==f.paper && l.uid != f.call.uid && p.answers==f.call &&
  p.author==f.call.what.against && p.inNameOf==p.author && p.toParty==f.call.what.creditor &&
  p.debtor==(money f.sale).debtor && p.ground==goods f.sale &&
  p.action.how==.decline && f.call.time.earlier l.time &&
  p.received.any (fun r => r.inside l.time t)

def Served (f : File) (l : Letter) (t : Moment) :=
  let p := l.what
  l.deal=f.paper ∧ l.uid≠f.call.uid ∧ p.answers=f.call ∧
  p.author=f.call.what.against ∧ p.inNameOf=p.author ∧ p.toParty=f.call.what.creditor ∧
  p.debtor=(money f.sale).debtor ∧ p.ground=goods f.sale ∧
  p.action.how=.decline ∧ f.call.time.earlier l.time=true ∧
  ∃ r, p.received=some r ∧ l.time.through r=true ∧ r.through t=true

theorem service (f l t) : served f l t=true ↔ Served f l t := by
  cases h : l.what.received <;> simp [served,Served,Moment.inside,h,Option.any,and_assoc]

inductive Outcome where | openCall | ineffective | exercised
  deriving DecidableEq, Repr

structure Answer where
  call : Item Demand
  available : Nat
  outcome : Outcome
  opposed : Nat
  refused : Nat
  remaining : Nat
  deriving Repr, DecidableEq

def accept (f : File) (l : Letter) (t : Moment) (k : Nat) :=
  served f l t && decide (0<l.what.action.size ∧ l.what.action.size≤k)

def reply (f : File) (a : Papers) (k : Nat) (l : Option Letter) (t : Moment) : Answer :=
  match l with
  | none => ⟨f.call,k,.openCall,0,0,f.call.what.amount⟩
  | some p =>
    if accept f p t k then
      let n := p.what.action.size
      let z := left f a n
      ⟨f.call,k,.exercised,n,f.call.what.amount-z,z⟩
    else ⟨f.call,k,.ineffective,0,0,f.call.what.amount⟩


def run (f : File) (a : Papers) (s : DebtorPosition) (l : Option Letter) (t : Moment) :=
  if f.call.time.through t then (right f a s).map (fun k => reply f a k l t) else none

def Effective (f : File) (a : Papers) (s : DebtorPosition) (l : Letter) (t : Moment) :=
  Served f l t ∧ Possible f a s l.what.action.size

theorem accept_iff (f a s l t k) (h : right f a s=some k) :
    accept f l t k=true ↔ Effective f a s l t := by
  simp only [accept,Effective,Bool.and_eq_true,decide_eq_true_eq,service,←transfer,h,
    Option.some.injEq]
  simp



def Resolution (f : File) (a : Papers) (s : DebtorPosition) (k : Nat)
    (l : Option Letter) (t : Moment) (y : Answer) :=
  match l with
  | none => y=Answer.mk f.call k .openCall 0 0 f.call.what.amount
  | some p =>
    (Effective f a s p t ∧ ∃ d z, Remainder f a p.what.action.size z ∧
      d+z=f.call.what.amount ∧ y=Answer.mk f.call k .exercised p.what.action.size d z) ∨
    (¬ Effective f a s p t ∧ y=Answer.mk f.call k .ineffective 0 0 f.call.what.amount)

theorem reply_iff (f a s k l t y) (h : right f a s=some k) :
    reply f a k l t=y ↔ Resolution f a s k l t y := by
  cases l with
  | none => exact eq_comm
  | some p =>
    obtain ⟨g,b⟩ := face f a ((right_iff ..).mp h).1
    have small := monotone f a g 0 p.what.action.size (Nat.zero_le _)
    rw [b] at small
    cases e : accept f p t k with
    | false =>
      have no : ¬Effective f a s p t := by rw [←accept_iff _ _ _ _ _ _ h,e];simp
      simp [reply,e,Resolution,no,eq_comm]
    | true =>
      have yes := (accept_iff _ _ _ _ _ _ h).mp e
      simp only [reply,e,if_true,Resolution,yes,true_and,not_true_eq_false,false_and,or_false,
        ←remainder _ _ _ _ g]
      constructor
      · rintro rfl
        exact ⟨_,_,rfl,Nat.sub_add_cancel small,rfl⟩
      · rintro ⟨d,z,rfl,q,rfl⟩
        rw [show f.call.what.amount-left f a p.what.action.size=d by omega]

def Verdict (f : File) (a : Papers) (s : DebtorPosition) (l : Option Letter)
    (t : Moment) (y : Answer) :=
  f.call.time.through t=true ∧ ∃ k, Accessible f a s k ∧ Resolution f a s k l t y

theorem decision (f a s l t y) :
    run f a s l t=some y ↔ Verdict f a s l t y := by
  cases e : f.call.time.through t with
  | false => simp [run,Verdict,e]
  | true =>
    simp only [run,e,if_true,Option.map_eq_some',Verdict,true_and,←right_iff]
    apply exists_congr
    intro k
    exact and_congr_right fun h => reply_iff _ _ _ _ _ _ _ h

theorem afterCall (f l t) (h : Served f l t) : f.call.time.through t=true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,r,_,u,v⟩ := h
  simp only [Moment.before_iff,Moment.through_iff] at a u v ⊢
  omega

theorem exercise_iff (f a s l t) :
    (∃ y, run f a s (some l) t=some y ∧ y.outcome=.exercised) ↔ Effective f a s l t := by
  constructor
  · rintro ⟨y,j,z⟩
    obtain ⟨_,_,_,r⟩ := (decision ..).mp j
    rcases r with ⟨p,_⟩ | ⟨_,rfl⟩
    · exact p
    · contradiction
  · intro p
    obtain ⟨k,h,_⟩ := (transfer ..).mpr p.2
    have e := (accept_iff _ _ _ _ _ _ h).mpr p
    exact ⟨reply f a k (some l) t,by simp [run,afterCall _ _ _ p.1,h],by simp [reply,e]⟩


def later (f : File) : Moment := ⟨f.call.time.day+1,0⟩
def notice (f : File) (n : Nat) : Letter :=
  ⟨f.call.uid+1,f.paper,later f,
    ⟨f.call,f.call.what.against,f.call.what.against,f.call.what.creditor,
      (money f.sale).debtor,goods f.sale,⟨.decline,n⟩,some (later f)⟩⟩

theorem possible_iff (f a s n) :
    (∃ l t y, l.what.action.size=n ∧ run f a s (some l) t=some y ∧
      y.outcome=.exercised) ↔ Possible f a s n := by
  constructor
  · rintro ⟨l,t,y,rfl,h,z⟩
    exact ((exercise_iff ..).mp ⟨y,h,z⟩).2
  · intro h
    have u : Served f (notice f n) (later f) := by
      simp [Served,notice,later,Moment.before_iff,Moment.through_iff]; exact Nat.succ_ne_self _
    obtain ⟨y,j,v⟩ := (exercise_iff f a s (notice f n) (later f)).mpr ⟨u,h⟩
    exact ⟨notice f n,later f,y,rfl,j,v⟩

theorem wrongPerson (f a s l t)
    (bad : l.what.debtor≠(money f.sale).debtor ∨ l.what.inNameOf≠f.relation.provider ∨
      l.what.author≠f.relation.provider ∨ l.what.toParty≠(money f.sale).creditor) :
    ¬ ∃ y, run f a s (some l) t=some y ∧ y.outcome=.exercised := by
  rw [exercise_iff]
  rintro ⟨p,h⟩
  obtain ⟨k,u,_⟩ := beneficiary _ _ h.1
  obtain ⟨_,_,_,w,v,g,d,_⟩ := p
  exact bad.elim (· d) fun b => b.elim (· (v.trans (w.trans u)))
    fun c => c.elim (· (w.trans u)) (· (g.trans k))

theorem independent (f b s l t) (h : Admissible f (.guarantee b))
    (seen : f.call.time.through t=true) :
    right f (.guarantee b) s=some 0 ∧
    run f (.guarantee b) s (some l) t =
      some ⟨f.call,0,.ineffective,0,0,f.call.what.amount⟩ := by
  have zero : right f (.guarantee b) s=some 0 := by
    simp [right,(admissible ..).mpr h,borrowed,excluded f b h]
  exact ⟨zero,by simp [run,reply,zero,seen,accept]; omega⟩

theorem recognition (f c w s s' l t) :
    run f (.surety c w) s l t=run f (.surety c w) s' l t := rfl



theorem sameRecord (f c w s n r) (h : Admissible f (.surety c w)) :
    submit f.sale c .combined w s n=some r ↔
      n≤protection f.sale ∧
      r=Report.mk f.sale.record.terms.articleKey n (protection f.sale)
        (Personal.Plea.Catalogue.void .combined w) (left f (.surety c w) n) := by
  obtain ⟨g,qty⟩ := face _ _ h
  have pr : promised f c=true := (formation _ _).mpr g
  simp only [promised,Bool.and_eq_true,beq_iff_eq,nowAt] at pr
  have amt : min f.call.what.amount (f.sale.record.terms.price-n)=left f (.surety c w) n := by
    rw [←qty]
    simp only [left,price]
    omega
  obtain ⟨ctx,_,_,_,_,u,v,_⟩ := h
  simp only [caseFile,Personal.Plea.Catalogue.restored,pr.2,Option.some.injEq,
    ctx,pr.1,true_and,exists_eq_left',amt]
  exact and_congr_right fun _ => ⟨fun q => q.2.2,fun q => ⟨u,v,q⟩⟩

theorem personalEffect (f c w s l t) (h : Admissible f (.surety c w))
    (p : Served f l t) (pos : 0<l.what.action.size) :
    (∃ y, run f (.surety c w) s (some l) t=some y ∧ y.outcome=.exercised) ↔
    ∃ r, submit f.sale c .combined w s l.what.action.size=some r := by
  rw [exercise_iff]
  have e : right f (.surety c w) s=some (protection f.sale) := by
    simp [right,(admissible ..).mpr h,borrowed,Personal.Plea.Catalogue.restored]
  simp [Effective,p,←transfer,e,pos,sameRecord _ _ _ _ _ _ h]

theorem reducedClaim (f a s l t k d z) :
    run f a s (some l) t=some ⟨f.call,k,.exercised,l.what.action.size,d,z⟩ ↔
      Accessible f a s k ∧ Effective f a s l t ∧
      Remainder f a l.what.action.size z ∧ d+z=f.call.what.amount := by
  rw [decision]
  constructor
  · rintro ⟨_,u,r,w⟩
    rcases w with ⟨v,m,x,g,b,j⟩|⟨_,j⟩
    · cases j;exact ⟨r,v,g,b⟩
    · cases j
  · rintro ⟨r,v,g,b⟩
    exact ⟨afterCall _ _ _ v.1,k,r,Or.inl ⟨v,d,z,g,b,rfl⟩⟩

theorem accounting (f a s l t y) (h : run f a s l t=some y) :
    y.call=f.call ∧ y.refused+y.remaining=f.call.what.amount ∧ y.opposed≤y.available ∧
    (0<y.refused → y.outcome=.exercised) := by
  obtain ⟨_,k,j,v⟩ := (decision ..).mp h
  cases l with
  | none => change y=_ at v;subst y;simp
  | some l =>
    rcases v with ⟨p,d,z,_,b,rfl⟩|⟨_,rfl⟩
    · have q := (right_iff ..).mpr j
      have u := (accept_iff _ _ _ _ _ _ q).mpr p
      simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at u
      exact ⟨rfl,b,u.2.2,fun _ => rfl⟩
    · simp




def paidFirst (f : File) : Papers → List (Item Delivery)
  | .earnest x _ =>
    let d := x.payment
    [⟨x.words.id,d.contract,d.transferred,
      ⟨(money f.sale).key,d.payer,d.recipient,(money f.sale).object,d.sum⟩⟩]
  | _ => []

def ledger (f : File) (a : Papers) : PartialExchange.Ledger :=
  let rows := f.sale.record.events
  let bound : Exchange.Limits := if f.sale.exempt then {mandatory:=some 0} else {}
  let o : Exchange.Batch.Order :=
    {supply:=⟨goods f.sale,true,false,false,[]⟩, cash:=money f.sale,
     divisiblePrice:=true, unitPrice:=1, sequence:=.calendar, due:=⟨f.sale.dueDay,0⟩,
     rules:=⟨bound,bound⟩, voluntaryPieces:=rows.map Item.uid}
  ⟨o,paidFirst f a ++ rows,⟨f.sale.supplyDay,0⟩,true,none⟩

def sums (f : File) (a : Papers) : Exchange.Batch.Totals :=
  ⟨delivered f.sale,price f-unpaid f a⟩



def SameSale (f : File) (a : Papers) (p : PartialExchange.Act) (t : Moment) :=
  PartialExchange.Notice (ledger f a) p t ∧ p.v.action=.abandon ∧
  (nowAt f).earlier p.time=true ∧
  PartialExchange.Facts (ledger f a) p.time (sums f a)

theorem atBuyer (f a) (h : Admissible f a) :
    PartialExchange.limit (ledger f a) .abandon (sums f a) =
      min (unpaid f a) (protection f.sale) := by
  have m : unpaid f a ≤ price f := by cases a <;> simp [unpaid,Nat.sub_le]
  have b : Exchange.Batch.openPrice (ledger f a).o (sums f a)=unpaid f a := by
    change price f - (price f-unpaid f a)=unpaid f a
    omega
  have d : Exchange.Batch.deficiency (ledger f a).o (sums f a) =
      price f-delivered f.sale := by
    change (f.sale.quantity-delivered f.sale)*1=_
    rw [h.2.1,Nat.mul_one]
  rw [PartialExchange.limit,b,d,fromRecord _ _ h]
  cases e : f.sale.exempt <;> simp [ledger,short,Exchange.ceiling,Exchange.cap,e]

theorem buyerEffect (f a p t e) (h : Admissible f a) (u : SameSale f a p t) :
    PartialExchange.effect (ledger f a) p t=some e ↔
    0<p.amount ∧ p.amount≤protection f.sale ∧ p.amount≤unpaid f a ∧
    e=Exchange.Batch.Effect.mk (unpaid f a-p.amount) 0 p.amount := by
  obtain ⟨j,w,r,k⟩ := u
  have y := j.2.2.2.1
  have read := (PartialExchange.read_iff ..).mpr k
  have seen := (PartialExchange.notice_iff ..).mpr j
  have g : PartialExchange.ground (ledger f a) p.time (sums f a)=true := by
    apply (PartialExchange.ground_iff ..).mpr
    left
    have b := h.1
    simp only [context,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at b
    change Moment.earlier ⟨f.sale.supplyDay,0⟩ p.time=true
    simp only [nowAt,Moment.before_iff] at r ⊢
    omega
  have m : unpaid f a ≤ price f := by cases a <;> simp [unpaid,Nat.sub_le]
  have b : Exchange.Batch.openPrice (ledger f a).o (sums f a)=unpaid f a := by
    change price f - (price f-unpaid f a)=unpaid f a
    omega
  simp only [PartialExchange.effect,PartialExchange.used,PartialExchange.may,
    read,seen,Option.any,y,beq_self_eq_true,g,Bool.true_and,w,atBuyer _ _ h,
    decide_eq_true_eq,Nat.le_min,Option.map_some,Exchange.Batch.exercise,b]
  split
  · rename_i z
    simp [Option.map,b,z.1,z.2.1,z.2.2,eq_comm]
  · rename_i z
    exact iff_of_false (by simp) (fun q => z ⟨q.1,q.2.2.1,q.2.1⟩)



theorem linkedRefusal (f a s p t) (h : Admissible f a) (u : SameSale f a p t) :
    (∃ l v y, l.what.action.size=p.amount ∧ run f a s (some l) v=some y ∧
      y.outcome=.exercised) ↔ Known a s ∧ method (relief a)≠.independentGuarantee ∧
      ∃ e, PartialExchange.effect (ledger f a) p t=some e := by
  simp only [possible_iff,Possible,h,true_and,decline,buyerEffect _ _ _ _ _ h u]
  simp [and_assoc,and_left_comm,and_comm]
end Dogma.AttachedDefence
