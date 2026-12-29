import Dogma.FirstToAct
import Dogma.ExchangeRatioRights




set_option autoImplicit false
namespace Dogma.FirstToAct
open ExchangeTime DefaultTime
open Dogma.Exchange.Batch (unpaid)

structure Reply where
  offer : Key
  actor : Person
  took : Bool
  deriving Repr, DecidableEq

structure Tender where
  give : Item Delivery
  reply : Option (Item Reply)
  deriving Repr, DecidableEq


def credit (e : Tender) : Option (Item Delivery) := do
  let a ← e.reply
  if a.what.took then some ⟨a.uid,a.deal,a.time,e.give.what⟩ else none

def receipt (e : Tender) (y : Item Delivery) : Prop :=
  ∃ a, e.reply = some a ∧ a.what.took = true ∧ y = ⟨a.uid,a.deal,a.time,e.give.what⟩

theorem credit_iff (e : Tender) (y : Item Delivery) :
    credit e = some y ↔ receipt e y := by
  cases r : e.reply with
  | none => simp [credit,receipt,r]
  | some a => cases h : a.what.took <;> simp [credit,receipt,r,h] <;> exact eq_comm

def addresses (p : Papers) (t : Moment) (e : Tender) :=
  p.act.time.earlier e.give.time && e.give.time.through t &&
  (p.paper.left.direct e.give || p.paper.right.direct e.give) &&
  e.reply.all fun a =>
    a.deal == e.give.deal && a.what.offer == e.give.uid &&
    a.what.actor == e.give.what.recipient &&
    e.give.time.through a.time && a.time.through t

def Addressed (p : Papers) (t : Moment) (e : Tender) : Prop :=
  p.act.time.earlier e.give.time = true ∧ e.give.time.through t = true ∧
  (Qualifies p.paper.left e.give ∨ Qualifies p.paper.right e.give) ∧
  ∀ a, e.reply = some a → a.deal = e.give.deal ∧ a.what.offer = e.give.uid ∧
    a.what.actor = e.give.what.recipient ∧ e.give.time.through a.time = true ∧
    a.time.through t = true

theorem addresses_iff (p t e) : addresses p t e = true ↔ Addressed p t e := by
  cases h : e.reply <;> simp [addresses,Addressed,h,Option.all,direct_iff,and_assoc]

structure Input where
  pact : Papers
  background : Bool
  binding : Evidence
  now : Moment
  complete : Bool
  rows : List Tender
  goodsPolicy : Instalments.Policy
  cashPolicy : Instalments.Policy
  reasonable : Option Nat
  places : List Standard.Rule := []
  obstacles : List Block := []
  readyWithHelp : Bool := true
  noOtherWay : Bool := true
  obvious : Bool := false
  lawExcludes : Bool := false
  deriving Repr

def Input.keys (i : Input) :=
  [i.pact.goods.uid,i.pact.cash.uid,i.pact.act.uid] ++ i.rows.map (·.give.uid) ++
    (i.rows.filterMap (·.reply)).map (·.uid)

def Input.tape (i : Input) := i.rows.filterMap credit

theorem tape_iff (i : Input) (y : Item Delivery) :
    y ∈ i.tape ↔ ∃ e ∈ i.rows, receipt e y := by
  simp only [Input.tape,← credit_iff]
  induction i.rows with
  | nil => simp [List.filterMap]
  | cons a xs ih =>
    cases h : credit a <;>
      simp [List.filterMap,h,ih,or_and_right,exists_or,eq_comm (a:=y)]

def Input.rule (i : Input) : Side → Instalments.Policy
  | .goods => i.goodsPolicy
  | .cash => i.cashPolicy

def Input.paid (i : Input) (s : Side) := volume (i.pact.bond s) i.now i.tape


def pieces (i : Input) (s : Side) :=
  let b := i.pact.bond s
  let r := i.rule s
  decide (i.paid s ≤ b.units) && i.tape.all fun y =>
    let left := unpaid b i.tape y
    !(b.direct y) || Instalments.mustTake r left y || Instalments.inside (r.forDebt left) y

def Pieces (i : Input) (s : Side) : Prop :=
  let b := i.pact.bond s
  let r := i.rule s
  (∃ m, Received b i.now i.tape m ∧ m ≤ b.units) ∧
  ∀ y ∈ i.tape, Qualifies b y →
    let left := unpaid b i.tape y
    Instalments.Due r left y ∨ Instalments.Divisible (r.forDebt left) y

theorem pieces_iff (i s) : pieces i s = true ↔ Pieces i s := by
  simp only [pieces,Pieces,Input.paid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true,Instalments.must_iff,Instalments.inside_iff,
    ← received_iff,← direct_iff,or_assoc,exists_eq_left']
  apply and_congr Iff.rfl
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  cases (i.pact.bond s).direct y <;> simp



def omission (p : Papers) (z : Block) :=
  p.act.time.through z.fromTime && z.cured.all z.fromTime.earlier &&
  match z.response with
  | .omission _ _ => true
  | _ => false

def Omission (p : Papers) (z : Block) :=
  p.act.time.through z.fromTime = true ∧
  (∀ t, z.cured = some t → z.fromTime.earlier t = true) ∧
  ∃ src needed, z.response = .omission src needed

theorem omission_iff (p z) : omission p z = true ↔ Omission p z := by
  cases a : z.cured <;> cases h : z.response <;>
    simp [omission,Omission,a,h,Option.all,and_assoc]

def sound (i : Input) :=
  i.binding == .yes && i.complete && i.pact.act.time.through i.now &&
  Many.distinct i.keys && i.rows.all (addresses i.pact i.now) &&
  Trace.ordered i.tape && pieces i .goods && pieces i .cash &&
  i.obstacles.all (omission i.pact)

def Record (i : Input) : Prop :=
  i.binding = .yes ∧ i.complete = true ∧ i.pact.act.time.through i.now = true ∧
  Many.Distinct i.keys ∧ (∀ e ∈ i.rows, Addressed i.pact i.now e) ∧
  Trace.Admissible i.tape ∧ Pieces i .goods ∧ Pieces i .cash ∧
  ∀ z ∈ i.obstacles, Omission i.pact z

theorem sound_iff (i) : sound i = true ↔ Record i := by
  simp [sound,Record,Many.distinct_iff,List.all_eq_true,addresses_iff,
    Trace.ordered_iff,pieces_iff,omission_iff,and_assoc]

theorem accepted_iff (i : Input) (h : Record i) (y : Item Delivery) :
    y ∈ i.tape ↔ ∃ e ∈ i.rows, ∃ a, e.reply = some a ∧
      a.what = ⟨e.give.uid,e.give.what.recipient,true⟩ ∧
      y = ⟨a.uid,e.give.deal,a.time,e.give.what⟩ ∧
      e.give.time.through y.time = true ∧ y.time.through i.now = true := by
  rw [tape_iff]
  have ok := h.2.2.2.2.1
  constructor
  · rintro ⟨e,m,a,r,t,rfl⟩
    obtain ⟨d,k,v,u,w⟩ := (ok e m).2.2.2 a r
    exact ⟨e,m,a,r,by rw [← k,← v,← t],by rw [d],u,w⟩
  · rintro ⟨e,m,a,r,t,rfl,_⟩
    have d := ((ok e m).2.2.2 a r).1
    exact ⟨e,m,a,r,by rw [t],by rw [d]⟩

def Input.rate (i : Input) : Side → Ratio.Terms
  | .cash => i.pact.text.allocation
  | .goods => i.pact.text.allocation.back

def Input.change (i : Input) :=
  if i.lawExcludes then Change.excluded else i.pact.text.change

def Input.trigger (i : Input) (s : Side) := thresholdFor i.pact i.background s



def Input.portion (i : Input) (s : Side) :=
  if (i.pact.last s).isSome then (i.pact.bond s).units else i.trigger s

def Input.contract (i : Input) (s : Side) : ExchangeTime.Linked.Contract :=
  let a := i.pact.bond s
  let z := i.pact.bond s.other
  let data : DefaultTime.Case :=
    ⟨a,i.places,i.now,i.tape,i.obstacles,i.readyWithHelp,i.noOtherWay⟩
  let link := SwapKinds.effect .required a z (i.pact.condition s.other)
  let x : ExchangeTime.Exchange :=
    ⟨z,data,[],i.pact.last s,i.reasonable.getD 0,link,link,i.obvious,
      Ratio.valid (i.rate s) a.units z.units,i.change⟩
  ⟨x,i.complete,i.trigger s,i.pact.text.days⟩

def Input.x (i : Input) (s : Side) : ExchangeTime.Exchange :=
  let x := (i.contract s).x
  {x with advance := {x.advance with claim := {x.advance.claim with units := i.portion s}}}

def Input.last (i : Input) (s : Side) (u : Basis) : Option Nat :=
  match i.pact.last s with
  | some d => some d
  | none => if u == .explanation then i.reasonable else none

def LimitOf (i : Input) (s : Side) (u : Basis) (d : Nat) :=
  i.pact.last s = some d ∨
    i.pact.last s = none ∧ u = .explanation ∧ i.reasonable = some d

theorem last_iff (i s u d) : Input.last i s u = some d ↔ LimitOf i s u d := by
  cases u <;> cases h : i.pact.last s <;> simp [Input.last,LimitOf,h]

theorem noCall (i : Input) (s : Side) (h : i.pact.last s = none) :
    i.last s .independent = none ∧
    Linked.Quantity.datesFor (.demand .presentation) (i.x s) = [] ∧
    Linked.Quantity.datesFor (.demand .receipt) (i.x s) = [] ∧
    due .independent (i.x s) = false := by
  have a : (i.x s).agreedLast = none := h
  simp only [Input.last,h,Linked.Quantity.datesFor,due,a]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem expired_iff (i : Input) (s : Side) (u : Basis) (d : Nat)
    (h : LimitOf i s u d) :
    due u (i.x s) = true ↔ d < i.now.day := by
  rcases h with h|⟨h,rfl,v⟩
  · have a : (i.x s).agreedLast = some d := h
    simp only [due,a,decide_eq_true_eq]
    rfl
  · have a : (i.x s).agreedLast = none := h
    have k : (i.x s).reasonableLast = d := by
      change i.reasonable.getD 0 = d
      rw [v]; rfl
    simp only [due,a,k,beq_self_eq_true,if_true,decide_eq_true_eq]
    rfl

theorem oneTape (i : Input) (s : Side) (h : Record i) :
    Linked.tape (i.contract s) i.now = i.tape := by
  change i.tape.filter (fun y => y.time.through i.now) = i.tape
  have seen : ∀ y ∈ i.tape, y.time.through i.now = true := by
    intro y m
    obtain ⟨_,_,_,_,_,_,_,v⟩ := (accepted_iff i h y).mp m
    exact v
  revert seen
  induction i.tape with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro seen
    have t := seen y (by simp)
    have u := ih (fun a m => seen a (by simp [m]))
    simp [List.filter,t,u]

theorem link (i : Input) (s : Side) (f : First i.pact i.background s) :
    Connected (i.x s) ∧ (i.x s).reciprocal = true := by
  have e := (leads_iff ..).mpr f
  simp only [leads,Bool.and_eq_true] at e
  have tied := e.1.2
  obtain ⟨⟨k,d,_,a,z⟩,_⟩ := (SwapKinds.effect_iff ..).mp tied
  exact ⟨⟨tied,d.symm,Ne.symm k,a.symm,z.symm⟩,tied⟩

theorem usable (i : Input) (s : Side) (h : Record i) (f : First i.pact i.background s) :
    Linked.permitted (i.contract s) i.now = true := by
  have q := (threshold_iff _ _ _ f _).mp rfl
  have fe := f.1.2.2.1
  have c := (link i s f).1
  apply (Linked.admissible ..).mpr
  rw [oneTape _ _ h]
  refine ⟨h.2.1,by simp [Input.contract,Moment.through],c,?_,?_,?_,?_,?_,?_,?_,
    q.1,q.2.1,f.2.1,h.2.2.2.2.2.1⟩
  all_goals
    obtain ⟨o,src,l,r,a,z,_,_,n,m,_⟩ := fe
    cases s <;> first
      | exact Ne.symm o.2.2.1 | exact Ne.symm o.reverse.2.2.1
      | exact src | exact src.symm | exact l | exact r
      | exact a | exact z | exact n | exact m

def second (i : Input) (s : Side) :=
  (Linked.scheduled (i.contract s) i.now).bind id

def Trigger (i : Input) (s : Side) (e : Item Delivery) :=
  Advance.Trigger {i.pact.bond s with units := i.trigger s} i.now i.tape e

theorem second_iff (i : Input) (s : Side) (h : Record i) (f : First i.pact i.background s)
    (w : Timing.Window) :
    second i s = some w ↔ ∃ e, Trigger i s e ∧
      w.start = e.time.day+1 ∧ w.last = e.time.day+i.pact.text.days := by
  have v := usable i s h f
  have len : 0 < (i.contract s).days := f.2.1
  simp only [second,Linked.scheduled,v,if_true,Option.bind,id_eq,
    oneTape _ _ h,Advance.period_iff,len,true_and]
  rfl

theorem pending_iff (i : Input) (s : Side) (h : Record i) (f : First i.pact i.background s) :
    second i s = none ↔ ¬ ∃ e, Trigger i s e := by
  have v := usable i s h f
  have k := Linked.waiting (i.contract s) i.now
  simp only [oneTape _ _ h,v,true_and] at k
  rw [← show Linked.scheduled (i.contract s) i.now = some none ↔ ¬ ∃ e, Trigger i s e from k]
  simp [second,Linked.scheduled,v]

end Dogma.FirstToAct
