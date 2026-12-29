import Dogma.SecondaryNotice


set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Batch

structure Finding where
  supply : Key
  priceKey : Key
  defectiveOnReceipt : Dogma.Evidence
  defenceAtCall : Dogma.Evidence
  sound : Nat
  received : Nat
  deriving DecidableEq, Repr

structure Lot where
  goods : Bond
  code : Nat
  currency : Nat
  supply : Item Delivery
  report : Item Finding
  lower : Nat
  deriving DecidableEq, Repr

def exchange (x : Claim) (d : Lot) :=
  let b := x.file.relation.debt
  let g := d.goods
  b.basis==.agreement && b.conduct==.doAct && b.object==.money d.currency &&
    g.key != b.key && g.deal==b.deal && g.source==b.source && g.basis==.agreement &&
    g.debtor==b.creditor && g.creditor==b.debtor && g.object==.thing d.code &&
    g.direct d.supply && d.supply.what.units==g.units &&
    x.file.facts.birth.through d.supply.time && d.supply.time.earlier x.file.history.request.time

def Reciprocal (x : Claim) (d : Lot) :=
  let b := x.file.relation.debt
  let g := d.goods
  b.basis=.agreement ∧ b.conduct=.doAct ∧ b.object=.money d.currency ∧
    g.key≠b.key ∧ g.deal=b.deal ∧ g.source=b.source ∧ g.basis=.agreement ∧
    g.debtor=b.creditor ∧ g.creditor=b.debtor ∧ g.object=.thing d.code ∧
    Qualifies g d.supply ∧ d.supply.what.units=g.units ∧
    x.file.facts.birth.through d.supply.time=true ∧ d.supply.time.earlier x.file.history.request.time=true

theorem exchanged (x d) : exchange x d=true ↔ Reciprocal x d := by
  simp [exchange,Reciprocal,direct_iff,and_assoc]



def certified (x : Claim) (d : Lot) :=
  let b := x.file.relation.debt
  let z := d.report
  let m := z.what
  exchange x d && z.deal==b.deal && m.supply==d.supply.uid && m.priceKey==b.key &&
    d.supply.time.earlier z.time && m.defectiveOnReceipt==.yes && m.defenceAtCall==.yes &&
    decide (m.received<m.sound) && decide (d.lower<b.units) &&
    d.lower*m.sound==b.units*m.received

def Defence (x : Claim) (d : Lot) :=
  let b := x.file.relation.debt
  let z := d.report
  let m := z.what
  Reciprocal x d ∧ z.deal=b.deal ∧ m.supply=d.supply.uid ∧ m.priceKey=b.key ∧
    d.supply.time.earlier z.time=true ∧ m.defectiveOnReceipt=.yes ∧ m.defenceAtCall=.yes ∧
    m.received<m.sound ∧ d.lower<b.units ∧ d.lower*m.sound=b.units*m.received

theorem supported (x d) : certified x d=true ↔ Defence x d := by
  simp [certified,Defence,exchanged,and_assoc]

theorem samePrice {x d} (h : certified x d=true) (n : Nat)
    (k : n*d.report.what.sound=x.file.relation.debt.units*d.report.what.received) : n=d.lower := by
  obtain ⟨_,_,_,_,_,_,_,g,_,u⟩ := (supported ..).mp h
  exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt g) (k.trans u.symm)

def priorTimes (x : Claim) :=
  let a := x.file.history
  [x.demand.time,a.request.time] ++ (a.answer.map Item.time).toList ++
  (a.answer.bind fun r => r.what.received).toList ++ x.file.entries.map Item.time



def fresh (x : Claim) (es : List Money) (u : Notice.File) (ts : List Moment) (ids : List Key) :=
  Many.distinct (ts ++ Notice.moments u ++ es.map Item.time) &&
  ts.all (fun t => decide (t∉priorTimes x)) &&
  Many.distinct (ids ++ Notice.added u ++ es.map Item.uid) &&
  ids.all (fun i => decide (i∉oldIds x) && (x.file.papers i).isNone)

def Free (x : Claim) (es : List Money) (u : Notice.File) (ts : List Moment) (ids : List Key) :=
  Many.Distinct (ts ++ Notice.moments u ++ es.map Item.time) ∧
  (∀ t∈ts,t∉priorTimes x) ∧
  Many.Distinct (ids ++ Notice.added u ++ es.map Item.uid) ∧
  ∀ i∈ids,i∉oldIds x ∧ x.file.papers i=none

theorem separate (x es u ts ids) : fresh x es u ts ids=true ↔ Free x es u ts ids := by
  have h (a : Option (Item Offset.Statement)) : a.isNone=true ↔ a=none := by cases a <;> simp
  simp [fresh,Free,h,List.all_eq_true,Many.distinct_iff,and_assoc]

end Dogma.Secondary.Triangle.Batch
