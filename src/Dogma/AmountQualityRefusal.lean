import Dogma.AmountQualityBridge
import Dogma.Lawsuit






set_option autoImplicit false

namespace Dogma.AmountQuality
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open CommonReading

open Exchange

structure Price where
  key : Key
  rate : Nat
  payments : List (Item Delivery)
  rules : Batch.Rule := {}
  deriving Repr, DecidableEq

def sale (x : Input) (p : Price) : Batch.Order :=
  let b := x.f.order.claim
  { supply := ⟨b,true,false,false,[]⟩
    cash := ⟨p.key,b.deal,b.source,.agreement,b.creditor,b.debtor,.doAct,.money 1,b.units*p.rate⟩
    divisiblePrice := true
    unitPrice := p.rate
    sequence := .calendar
    due := x.f.order.due }

def separatePrice (x : Input) (p : Price) :=
  (Batch.seen p.payments x.t).all fun e =>
    (sale x p).cash.direct e && e.uid != x.f.goods.act.uid && e.uid != x.f.decision.uid &&
    e.time != x.f.goods.act.time && e.time != x.f.decision.time &&
    (Accepted.Back.roll x.f x.t).awards.all fun w => e.uid != w.uid && e.time != w.time

def SeparatePrice (x : Input) (p : Price) :=
  ∀ e ∈ Batch.seen p.payments x.t, Qualifies (sale x p).cash e ∧
    e.uid ≠ x.f.goods.act.uid ∧ e.uid ≠ x.f.decision.uid ∧
    e.time ≠ x.f.goods.act.time ∧ e.time ≠ x.f.decision.time ∧
    ∀ w ∈ (Accepted.Back.roll x.f x.t).awards, e.uid ≠ w.uid ∧ e.time ≠ w.time

def ready (x : Input) (p : Price) :=
  x.f.order.claim.basis == .agreement &&
  (match x.f.order.claim.object with | .thing _ => true | _ => false) &&
  p.key != awardKey x.f .penalty && p.key != awardKey x.f .damages &&
  separatePrice x p && EventKeys.distinct (Batch.trialKeys p.payments {} none x.t) &&
  Batch.supported (sale x p) p.payments x.t

def PriceFacts (x : Input) (p : Price) :=
  x.f.order.claim.basis = .agreement ∧ (∃ k, x.f.order.claim.object = .thing k) ∧
  p.key ≠ awardKey x.f .penalty ∧ p.key ≠ awardKey x.f .damages ∧
  SeparatePrice x p ∧ EventKeys.Unique (Batch.trialKeys p.payments {} none x.t) ∧
  Batch.Compatible (sale x p) p.payments x.t

theorem ready_iff (x p) : ready x p = true ↔ PriceFacts x p := by
  cases h : x.f.order.claim.object <;>
    simp [ready,PriceFacts,h,separatePrice,SeparatePrice,direct_iff,List.all_eq_true,
      Batch.supported_iff,EventKeys.distinct_iff,and_assoc]



theorem noGoods {x p} (h : PriceFacts x p) :
    volume (sale x p).lot x.t p.payments = 0 := by
  obtain ⟨_,_,_,_,sep,_,c⟩ := h
  have ne : (sale x p).lot.key ≠ (sale x p).cash.key := c.1.1.1
  have no (e : Item Delivery) (m : e ∈ p.payments) (t : e.time.through x.t = true) :
      ¬ (sale x p).lot.direct e = true := by
    have g := (sep e (List.mem_filter.mpr ⟨m,t⟩)).1
    exact fun k => ne (((direct_iff ..).mp k).2.1.symm.trans g.2.1)
  suffices ∀ ys : List (Item Delivery), (∀ e ∈ ys, e ∈ p.payments) →
      volume (sale x p).lot x.t ys = 0 from this _ (fun _ m => m)
  intro ys
  induction ys with
  | nil => exact fun _ => rfl
  | cons a ys ih =>
    intro sub
    have ex := no a (sub a (.head _))
    rw [volume,if_neg (fun k => ex k.1 k.2),ih (fun e m => sub e (.tail _ m))]




def hearing (x : Input) (p : Price) (n : Nat) :=
  let o := sale x p
  Batch.sue .accepted o p.rules p.payments x.t {} (Batch.goodsClaim o n) none

def Sufficient (x : Input) (p : Price) :=
  p.rules.special = some true ∨ (p.rules.special = none ∧ p.rules.agreed = some true) ∨
    ∃ m, Received (sale x p).cash x.t p.payments m ∧ x.f.order.claim.units * p.rate ≤ m

theorem hearing_eq {x p} (g : PriceFacts x p) (pos : 0 < x.f.order.claim.units) :
    hearing x p x.f.order.claim.units =
      some (if x.f.order.due.earlier x.t then
        if Batch.exempt p.rules || decide (x.f.order.claim.units * p.rate ≤
          volume (sale x p).cash x.t p.payments) then Batch.Answer.pass else .insufficient
        else .early) := by
  have keys := (EventKeys.distinct_iff ..).mpr g.2.2.2.2.2.1
  have ok := (Batch.supported_iff ..).mpr g.2.2.2.2.2.2
  have cc : Batch.coveredClaim (sale x p) p.payments x.t
      (Batch.goodsClaim (sale x p) x.f.order.claim.units) = true := rfl
  have lot : (sale x p).lot = x.f.order.claim := rfl
  have rate : (sale x p).unitPrice = p.rate := rfl
  have seq : (sale x p).sequence = .calendar := rfl
  have due : (sale x p).due = x.f.order.due := rfl
  simp only [hearing,Batch.sue,keys,cc,Bool.not_true,Bool.or_self,Bool.false_eq_true,
    if_false,Batch.totals,ok,if_true,Batch.reserved,bind,Option.bind]
  simp only [Batch.decideClaim,Batch.goodsClaim,Batch.sued,Batch.allowedClaim,
    Batch.basedOnAcceptance,Batch.input,noGoods g,Batch.filterClaim,Batch.jointJudgment,
    Batch.sufficient,Batch.author,lot,rate,seq,due]
  have clear : volume x.f.order.claim x.t p.payments = 0 := noGoods g
  cases h : x.f.order.due.earlier x.t <;> simp [h,Nat.ne_of_gt pos,clear]

inductive Screen where
  | unknownDebt | exhausted | unknownPrice | early | objection | passes
  deriving Repr, DecidableEq

def screen (x : Input) (p : Price) (a : Answer) : Screen :=
  match a.current.units with
  | none => .unknownDebt
  | some n => if n = 0 then .exhausted else
    if ready x p then
      match hearing x p n with
      | some .insufficient => .objection
      | some .early => .early
      | some .pass => .passes
      | _ => .unknownPrice
    else .unknownPrice

def study (x : Input) (w : Accepted.View) (p : Price) :=
  (run x w).map fun z => (z.1,z.2,screen x p z.2)

theorem insufficient_iff (x p) :
    ¬Sufficient x p ↔
    ¬(p.rules.special = some true ∨ p.rules.special = none ∧ p.rules.agreed = some true) ∧
    ∃ m, Received (sale x p).cash x.t p.payments m ∧ m < x.f.order.claim.units * p.rate := by
  simp [Sufficient,← received_iff,not_or,Nat.not_le,and_assoc]

def Finding (x : Input) (p : Price) (w : Accepted.View) (v : Version) : Screen → Prop
  | .unknownDebt => ¬(ByReceipt x w v ∨ Instead x v) ∧ ¬Survives x w v
  | .exhausted => ByReceipt x w v ∨ Instead x v
  | .unknownPrice => Survives x w v ∧ ¬PriceFacts x p
  | .early => Survives x w v ∧ PriceFacts x p ∧ x.f.order.due.earlier x.t = false
  | .objection => Survives x w v ∧ PriceFacts x p ∧ x.f.order.due.earlier x.t = true ∧
      ¬Sufficient x p
  | .passes => Survives x w v ∧ PriceFacts x p ∧ x.f.order.due.earlier x.t = true ∧
      Sufficient x p

theorem screen_iff {x w v a} (h : Text x w v a) (p z) :
    screen x p a = z ↔ Finding x p w v z := by
  obtain ⟨_,e,r,_,bound⟩ := balance_iff h
  have pos := h.1.1.1.2.1
  have ne := Nat.ne_of_gt pos
  have rev := Ne.symm ne
  cases k : a.current.units with
  | none =>
    cases z <;> simp [Finding,← e,← r,screen,k]
  | some n =>
    rcases bound n k with j | j
    · subst n
      cases z <;> simp [Finding,← e,← r,screen,k,rev]
    subst n
    by_cases pr : PriceFacts x p
    · have ok := (ready_iff ..).mpr pr
      have test : (Batch.exempt p.rules || decide (x.f.order.claim.units * p.rate ≤
          volume (sale x p).cash x.t p.payments)) = true ↔ Sufficient x p := by
        simp [Batch.exempt_iff,Sufficient,← received_iff,or_assoc]
      simp only [Bool.or_eq_true,decide_eq_true_eq] at test
      simp only [screen,k,if_neg ne,ok,if_true,hearing_eq pr pos]
      cases t : x.f.order.due.earlier x.t <;> by_cases yes : Sufficient x p <;>
        cases z <;> simp [Finding,← e,← r,k,ne,pr,t,test,yes]
    · cases z <;> simp [screen,k,ne,ready_iff,pr,Finding,← e,← r]

theorem study_iff (x w p v a z) :
    (v,a,z) ∈ study x w p ↔ Text x w v a ∧ Finding x p w v z := by
  simp only [study,List.mem_map]
  constructor
  · rintro ⟨⟨y,b⟩,m,g⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj g |>.imp_right Prod.mk.inj
    have h := (run_iff ..).mp m
    exact ⟨h,(screen_iff h ..).mp rfl⟩
  rintro ⟨h,k⟩
  exact ⟨(v,a),(run_iff ..).mpr h,by simp [(screen_iff h p z).mpr k]⟩

theorem objection_iff (x w p v a) :
    (v,a,.objection) ∈ study x w p ↔
      Text x w v a ∧ Survives x w v ∧ PriceFacts x p ∧ x.f.order.due.earlier x.t = true ∧
      ¬(p.rules.special = some true ∨ p.rules.special = none ∧ p.rules.agreed = some true) ∧
      ∃ m, Received (sale x p).cash x.t p.payments m ∧ m < x.f.order.claim.units * p.rate := by
  rw [study_iff,Finding,insufficient_iff]



theorem objection_limit {x w p v a} (h : (v,a,.objection) ∈ study x w p) :
    a.current.units = some x.f.order.claim.units ∧
    a.current.tender.paymentReleases = false ∧ redelivery .compensationOnly x.f = false := by
  obtain ⟨law,r,_⟩ := (objection_iff ..).mp h
  obtain ⟨pay,_,surv,_⟩ := balance_iff law
  exact ⟨surv.mpr r,Bool.eq_false_iff.mpr (fun g => r.2 (pay.mp g)),(noTitle x.f).1⟩

theorem independent (x w p v a) :
    (∃ z, (v,a,z) ∈ study x w p) ↔ (v,a) ∈ run x w := by
  constructor
  · rintro ⟨z,h⟩
    exact (run_iff ..).mpr ((study_iff ..).mp h).1
  · intro m
    exact ⟨_,List.mem_map.mpr ⟨(v,a),m,rfl⟩⟩

end Dogma.AmountQuality
