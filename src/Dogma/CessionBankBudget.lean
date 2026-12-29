import Dogma.CessionBankQuote



set_option autoImplicit false
namespace Dogma.Cession.Bank.Price
abbrev History := List (Item Delivery)
structure Quote where
  forOrder : Key
  submitted : Moment
  tariff : Rate
  significant : Bool
  related : Bool

structure Case where
  placement : Placement
  banks : Banks
  order : Instruction
  proposal : Quote
  special : Bool

def subject (u : Case) := {source u.placement with special:=u.special}

def forecast (u : Case) : Cost.Forecast :=
  let a := u.proposal.tariff
  ⟨u.placement.m,u.placement.unit,amount a u.banks.now-amount a u.banks.was,
    u.proposal.significant,u.proposal.related⟩

def plan (u : Case) (t : Moment) :=
  let x := u.placement
  let i := u.order
  let q := u.proposal
  (place x t).isSome && q.forOrder==i.id && i.id != x.m.id &&
    i.reference==x.m && i.payer==x.m.debtor && i.number==x.current &&
    decide (0<i.amount ∧ i.amount≤x.bargain.quantity) &&
    x.m.date.through q.submitted && q.submitted.through t && t.earlier i.ordered &&
    appliesTo x u.banks q.tariff i.ordered

def cash (u : Case) (e : Item Delivery) : Item Cost.Entry :=
  ⟨e.uid,e.deal,e.time,.paid u.placement.m e.what⟩
def proper (u : Case) (e : Item Delivery) :=
  let m := u.placement.m
  e.uid != m.id && e.uid != u.order.id && m.date.earlier e.time &&
    Cost.matchesPay (subject u) (cash u e) m e.what &&
    (e.what.giver==m.old || e.what.giver==m.next) && decide (0<e.what.units)
def byDate (xs : History) (t : Moment) := xs.filter fun e => e.time.through t

theorem attributed (u e) : proper u e=true ↔
    let m := u.placement.m
    e.uid≠m.id ∧ e.uid≠u.order.id ∧ m.date.earlier e.time=true ∧ e.deal=m.deal ∧
    e.what.forKey=m.id ∧ e.what.recipient=m.debtor ∧ e.what.object=.money u.placement.unit ∧
    (e.what.giver=m.old ∨ e.what.giver=m.next) ∧ 0<e.what.units := by
  simp [proper,Cost.matchesPay,cash,subject,source,stage,and_assoc]

def valid (u : Case) (t : Moment) (xs : History) :=
  let ys := byDate xs t
  Trace.ordered ys && ys.all (proper u)

def anticipated (u : Case) (v : Cost.Reading) (t : Moment) (xs : History) := do
  if plan u t && valid u t xs && Cost.before v (subject u) t (forecast u) then
    let (_,w) ← Cost.actualAndGoal v .item (subject u) t ((byDate xs t).map (cash u)) (forecast u)
    some w
  else none

theorem projected (u v t xs w) : anticipated u v t xs=some w ↔
    plan u t=true ∧ valid u t xs=true ∧ Cost.before v (subject u) t (forecast u)=true ∧
      ∃ z, Cost.actualAndGoal v .item (subject u) t ((byDate xs t).map (cash u)) (forecast u)=some (z,w) := by
  cases h : Cost.actualAndGoal v .item (subject u) t ((byDate xs t).map (cash u)) (forecast u) with
  | none => simp [anticipated,h]
  | some z => cases z; simp [anticipated,h,and_assoc]

theorem proposal {u v t xs w} (h : anticipated u v t xs=some w) :
    v=.proposal ∧ u.proposal.significant=true ∧
    amount u.proposal.tariff u.banks.was<amount u.proposal.tariff u.banks.now ∧
    t.earlier u.order.ordered=true := by
  obtain ⟨g,_,k,_⟩ := (projected ..).mp h
  obtain ⟨q,_,_,_,_,s,n⟩ := (Cost.forecast_iff ..).mp k
  simp only [forecast] at n
  simp only [plan,Bool.and_eq_true] at g
  exact ⟨q,s,by omega,g.1.2⟩

def receipts (u : Case) (p : Posting) (c : Charge) (t : Moment) (xs : History) :=
  let before := (byDate xs t).filter (fun e => e.time.earlier p.booked)
  let after := (byDate xs t).filter (fun e => p.booked.earlier e.time)
  before.map (cash u) ++ [fee p c] ++ after.map (cash u)

def finish (u : Case) (v : Cost.Reading) (cRate : Rate) (p : Posting) (c : Charge) (t : Moment)
    (xs : History) (b : Mail.Box) := do
  let z ← itemized u.placement u.banks cRate u.order p c t v b
  if valid u t xs && (byDate xs t).all (fun e => e.time != p.booked && e.uid != p.id)
  then
    let k ← Cost.review v .item (subject u) t (receipts u p c t xs)
    some (z.postedTo,k)
  else none
end Dogma.Cession.Bank.Price
