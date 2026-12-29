import Dogma.LoanAccrualRun

set_option autoImplicit false
namespace Dogma.LoanAccrual
open Redress.Delay
open Redress.ForcedUse (use sanction free)
open Redress.ForcedUse.Interests (scope report)

def flag : Evidence → Option Bool
  | .yes => some true
  | .no => some false
  | _ => none



theorem oldLoan {x m a} (h : run x m x.cut=some a)
    (o : x.paper.fromAct=.issue) (empty : x.facts.obstacles=[]) :
    Bilateral.History.Late.further
      (x.conditions (flag (indicated a.origin)) (flag a.forDefault)) x.book =
      some (a.remaining,flag a.fee,flag a.late) := by
  obtain ⟨⟨v,cut,_⟩,rfl⟩ := (read_iff ..).mp h
  have orig := v.2.2
  rw [o] at orig
  have recd (p q) : Bilateral.History.Late.record (x.conditions p q) x.book=true :=
    (Bilateral.History.Late.record_iff ..).mpr orig
  have cash := (verifiedFacts v).1
  have le : paidAt x x.cut ≤ x.debt.units := (verifiedFacts v).2.2.2.2
  have act : feeOn x m x.cut = decide (paidAt x x.cut < x.debt.units) := by
    simp [feeOn,start,o,reached,cut,use,calendar,empty,free,creditor,cash,
      openAt,Part.covers,Moment.earlier]
  have lateness : lateOn x m x.cut =
      (decide (paidAt x x.cut < x.debt.units) && x.paper.due.earlier x.cut) := by
    simp [lateOn,sanction,lateDebt,late,calendar,empty,creditor,cash,paused,
      openAt,Part.covers,show x.cut.earlier x.cut=false by simp [Moment.earlier]]
  unfold Bilateral.History.Late.further
  rw [if_pos (recd ..)]
  have sum (p q) : Bilateral.History.Late.amount (x.conditions p q) x.book =
      x.debt.units-paidAt x x.cut := rfl
  have time (p q) : (x.conditions p q).due.earlier x.book.cut=x.paper.due.earlier x.cut := rfl
  simp only [sum,time,readAt,act,lateness]
  by_cases g : paidAt x x.cut < x.debt.units
  · cases k : x.paper.due.earlier x.cut <;>
      simp [File.conditions,k,restrict,g,show x.debt.units-paidAt x x.cut≠0 by omega,flag]
  · simp [restrict,g,show x.debt.units-paidAt x x.cut=0 by omega,flag]



theorem uniform {x t i} (v : Verified x) (l : paidAt x t≤i) (u : i<x.debt.units)
    (e : Redress.ForcedUse.Exemption) :
    let c := calendar x t
    use e c i t=use e c (paidAt x t) t ∧
    creditor c i t=creditor c (paidAt x t) t ∧
    lateDebt c i t=lateDebt c (paidAt x t) t := by
  have op := (open_iff ..).mpr (show paidAt x t≤i ∧ i<x.debt.units from ⟨l,u⟩)
  have pivot : openAt (calendar x t) (paidAt x t) t=true :=
    (open_iff ..).mpr ⟨Nat.le_refl _,Nat.lt_of_le_of_lt l u⟩
  have same (s) (mem : s ∈ (calendar x t).barriers) :
      affects x.debt i s=affects x.debt (paidAt x t) s := by
    have lo := Nat.lt_of_le_of_lt l u
    simp [affects,(v.2.1 s mem).2.1,Part.covers,u,lo]
  have anyEq (f : Span → Bool → Bool) :
      (calendar x t).barriers.any (fun s => f s (affects (calendar x t).debt i s)) =
      (calendar x t).barriers.any (fun s => f s (affects (calendar x t).debt (paidAt x t) s)) := by
    have one (s) (mem : s ∈ (calendar x t).barriers) :
        affects (calendar x t).debt i s=affects (calendar x t).debt (paidAt x t) s := same s mem
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    exact exists_congr fun s => and_congr_right fun mem => by rw [one s mem]
  have cred : creditor (calendar x t) i t=creditor (calendar x t) (paidAt x t) t := by
    simp only [creditor,op,pivot,anyEq (fun s b => b && ongoing s t)]
  have stop : prevents (calendar x t) i t=prevents (calendar x t) (paidAt x t) t :=
    anyEq (fun s b => b && ongoing s t && s.prevents)
  have hold : paused (calendar x t) i t=paused (calendar x t) (paidAt x t) t :=
    anyEq (fun s b => b && ongoing s t && excuse s)
  exact ⟨by simp only [use,op,pivot,free,cred,stop],cred,by simp only [lateDebt,late,op,pivot,hold]⟩



theorem eachUnit {x m t a i} (h : run x m t=some a) (o : x.paper.fromAct=.issue)
    (k : m.circle=.citation) (known : silentLoan x=false)
    (l : paidAt x t≤i) (u : i<x.debt.units) :
    report m.exemption (calendar x t) x.link i t (remedy x==.yes) =
      some (a.fee==.yes,a.late==.yes) := by
  obtain ⟨⟨v,cut,_⟩,rfl⟩ := (read_iff ..).mp h
  have cash : Foreign.cashBond (calendar x t).debt=true := (verifiedFacts v).1
  have neq : (calendar x t).debt.debtor≠(calendar x t).debt.creditor := (verifiedFacts v).2.1
  have eq : (calendar x t).debt=x.link.bond := rfl
  have ok : ((calendar x t).debt==x.link.bond && Foreign.cashBond (calendar x t).debt &&
      (calendar x t).debt.debtor != (calendar x t).debt.creditor)=true := by
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,eq_self_iff_true,and_self]
    exact ⟨⟨eq,cash⟩,neq⟩
  obtain ⟨f,c,d⟩ := uniform v l u (scope m.exemption)
  have value (b : Bool) (z) : (restrict b z == .yes)=(b && z==.yes) := by
    cases b <;> rfl
  have yes (z) : (indicated z==.yes)=Interest.liable z := by cases z <;> rfl
  rw [report,if_pos ok]
  simp only [readAt,value,yes,basis,known,k,Bool.false_eq_true,if_false,feeOn,start,o,
    reached,cut,Bool.true_and,lateOn,sanction,d,c,f,Bool.and_true]
  simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]


inductive Basis where | useFee | delay
  deriving Repr, DecidableEq

def supported (b : Basis) (a : Answer) :=
  match b with
  | .useFee => a.fee==Evidence.yes
  | .delay => a.late==Evidence.yes





def days (x : File) (m : Mode) (pos : Nat → Nat) (windows : List (Nat × Nat)) (b : Basis) :=
  (throughZero x.cut.day).filter fun d =>
    windows.any (fun w => decide (w.1≤d ∧ d<w.2)) &&
    (run x m ⟨d,pos d⟩).any (supported b)

theorem once (x m pos windows b) : Many.Distinct (days x m pos windows b) := by
  have sub (n : Nat) (p : Nat → Bool) : Many.Distinct ((throughZero n).filter p) := by
    induction n with
    | zero =>
      cases u : p 0 <;> simp [throughZero,u] <;>
        first | exact .nil | exact .cons (by simp) .nil
    | succ n ih =>
      cases u : p (n+1)
      · simpa [throughZero,List.filter_cons,u] using ih
      simp [throughZero,List.filter_cons,u]
      exact .cons (by simp [List.mem_filter,throughZero_iff]; omega) ih
  exact sub _ _

def Accruing (x : File) (m : Mode) (t : Moment) : Basis → Prop
  | .useFee => Entitled x m ∧ UseTime x m t
  | .delay => Grounds x ∧ DefaultTime x m t

theorem days_iff (x m pos windows b d) :
    d ∈ days x m pos windows b ↔
    (∃ w ∈ windows, w.1≤d ∧ d<w.2) ∧ Current x ⟨d,pos d⟩ ∧ Accruing x m ⟨d,pos d⟩ b := by
  have rel {t a} (ok : run x m t=some a) :
      supported b a=true ↔ Accruing x m t b := by
    cases b <;> simp only [supported,Accruing,beq_iff_eq,(separately ok).2.1,(separately ok).2.2]
  simp only [days,List.mem_filter,throughZero_iff,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_,w,k⟩
    cases h : run x m ⟨d,pos d⟩ with
    | none => simp [h,Option.any] at k
    | some a =>
      rw [h] at k
      exact ⟨w,((read_iff ..).mp h).1,(rel h).mp k⟩
  · rintro ⟨w,h,e⟩
    have ok := (read_iff x m _ _).mpr ⟨h,rfl⟩
    have le := h.2.2
    simp only [Moment.through_iff] at le
    rw [ok]
    exact ⟨by omega,w,(rel ok).mpr e⟩


namespace Price
open Interest (InterestDue Positive)






def model (m : Mode) : Interest.Model :=
  ⟨m.circle,match m.beginAt with | .received => .receipt | .overdue => .breach,.fixedLast⟩

def window (e : Item Delivery) (due k : Nat) : Interest.Window :=
  ⟨e.time.day,min (due+1) k,k⟩

def amount (f : Interest.File) (e : Item Delivery) (due cut : Nat) (m : Mode)
    (term : Interest.Rate) (curve : Interest.Schedule) :=
  (Interest.PricePeriod.finish f e cut).bind fun k =>
    (Interest.fee (model m) f (window e due k) term curve).map fun n => (k,n)

def beginning (e : Item Delivery) (due k : Nat) (m : Mode) :=
  match m.beginAt with
  | .received => e.time.day
  | .overdue => min (due+1) k

theorem amount_iff {f b e} (h : Interest.PricePeriod.Exchange f b e)
    (due cut m term curve k z) :
    amount f e due cut m term curve=some (k,z) ↔
    Positive m.circle f.c ∧ Interest.PricePeriod.finish f e cut=some k ∧
    InterestDue (Interest.PricePeriod.principal f) (Interest.rate curve term)
      (beginning e due k m) (k-beginning e due k m) z := by
  obtain ⟨splitEq,price,_,neq,_,_,_,_,_,_,_,ordered,_⟩ := h
  have fst : Interest.first f.c (window e due k) (model m).start=beginning e due k m := by
    cases g : m.beginAt <;> simp [Interest.first,window,model,price,g,beginning]
  have total : f.split.parts.total=f.c.bond.units := by
    rw [splitEq]; simp [Amount.Debt.parts,Components.Parts.total]
  have one : amount f e due cut m term curve=some (k,z) ↔
      Interest.PricePeriod.finish f e cut=some k ∧
      Interest.fee (model m) f (window e due k) term curve=some z := by
    simp only [amount,Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq]
    exact ⟨fun ⟨_,a,_,d,rfl,rfl⟩ => ⟨a,d⟩,fun ⟨a,d⟩ => ⟨_,a,_,d,rfl,rfl⟩⟩
  rw [one,Interest.fee_iff]
  simp only [Interest.Payable,fst,ordered,total,true_and]
  simp only [window]
  constructor
  · rintro ⟨a,g,_,n,q,u⟩
    have eq : k-beginning e due k m=n := by omega
    rw [eq]
    exact ⟨g,a,u⟩
  · rintro ⟨g,a,u⟩
    have le : beginning e due k m≤k := by
      have bound := ((Interest.PricePeriod.finished ..).mp a).1
      cases l : m.beginAt <;> simp [beginning,l,bound,Nat.min_le_right]
    exact ⟨a,g,neq,_,Nat.add_sub_of_le le,u⟩

def servicePrice (x : File) (m : Mode) (term : Interest.Rate) (curve : Interest.Schedule) :=
  if admissible x && deferred x && x.facts.obstacles.isEmpty &&
      decide (x.delivery.time.day<x.paper.due.day) && x.paper.fromAct != .issue then
    amount (x.ledger x.paid) x.delivery x.paper.due.day x.cut.day m term curve
  else none

theorem servicePrice_iff (x m term curve k z) :
    servicePrice x m term curve=some (k,z) ↔
    Verified x ∧ Gap x ∧ x.facts.obstacles=[] ∧ x.delivery.time.day<x.paper.due.day ∧
    (∃ b r, x.paper.fromAct=.service b r) ∧
    Positive m.circle x.link ∧
    Interest.PricePeriod.finish (x.ledger x.paid) x.delivery x.cut.day=some k ∧
    InterestDue (Interest.PricePeriod.principal (x.ledger x.paid)) (Interest.rate curve term)
      (beginning x.delivery x.paper.due.day k m)
      (k-beginning x.delivery x.paper.due.day k m) z := by
  have kind : x.paper.fromAct≠.issue ↔ ∃ b r, x.paper.fromAct=.service b r := by
    cases x.paper.fromAct <;> simp
  have empty (xs : List Span) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  rw [servicePrice,Defects.if_result]
  simp only [Bool.and_eq_true,admissible_iff,gap_iff,empty,
    decide_eq_true_eq,bne_iff_ne,kind,and_assoc]
  constructor
  · rintro ⟨v,g,o,d,⟨b,r,a⟩,n⟩
    have h := ((exchange_iff v a).mp ((gap_iff ..).mpr g)).2
    exact ⟨v,g,o,d,⟨b,r,a⟩,(amount_iff h ..).mp n⟩
  · rintro ⟨v,g,o,d,⟨b,r,a⟩,n⟩
    have h := ((exchange_iff v a).mp ((gap_iff ..).mpr g)).2
    exact ⟨v,g,o,d,⟨b,r,a⟩,(amount_iff h ..).mpr n⟩

open Interest.Deferred (Story credit file rates estimate calculated proper)

def sale (s : Story) (m : Mode) :=
  if credit s then
    amount (file s) s.delivery s.project.dueDay s.cut.day m s.project.percentage (rates s.table)
  else none

theorem sale_same (s m) : sale s m=estimate s m.circle m.beginAt := by
  have eq (k z) : sale s m=some (k,z) ↔ estimate s m.circle m.beginAt=some (k,z) := by
    rw [sale,Defects.if_result,calculated]
    apply and_congr_right
    intro h
    rw [amount_iff ((proper ..).mp h).2.2.2.1]
    rfl
  cases h : estimate s m.circle m.beginAt with
  | some k => exact (eq k.1 k.2).mpr h
  | none =>
    cases g : sale s m with
    | none => rfl
    | some w => have bad := (eq w.1 w.2).mp g; rw [h] at bad; contradiction

end Price
end Dogma.LoanAccrual
