import Dogma.SecondaryBatch


set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Batch

structure Word where
  sender : Person
  recipient : Person
  responds : Key
  report : Key
  lower : Nat
  effective : Dogma.Evidence
  deriving Repr, DecidableEq

abbrev Statement := Item Word

def tells (x : Claim) (d : Lot) (w : Statement) (toParty : Person) (answer : Key) :=
  let b := x.file.relation.debt
  w.deal==b.deal &&
    w.what==⟨b.debtor,toParty,answer,d.report.uid,d.lower,.yes⟩ &&
    d.report.time.earlier w.time

def Identified (x : Claim) (d : Lot) (w : Statement) (toParty : Person) (answer : Key) :=
  let b := x.file.relation.debt
  w.deal=b.deal ∧ w.what.sender=b.debtor ∧ w.what.recipient=toParty ∧
  w.what.responds=answer ∧ w.what.report=d.report.uid ∧ w.what.lower=d.lower ∧
  w.what.effective=.yes ∧ d.report.time.earlier w.time=true

theorem delivered (x d w party id) :
    tells x d w party id=true ↔ Identified x d w party id := by
  obtain ⟨j,k,t,⟨a,b,c,m,n,s⟩⟩ := w
  simp [tells,Identified,and_assoc]

def changePrice (x : Claim) (d : Lot) (w : Statement) (pay : Moment) :=
  tells x d w x.file.relation.debt.creditor x.demand.uid &&
  x.demand.time.earlier w.time && w.time.earlier pay

def Exercised (x : Claim) (d : Lot) (w : Statement) (pay : Moment) :=
  Identified x d w x.file.relation.debt.creditor x.demand.uid ∧
  x.demand.time.earlier w.time=true ∧ w.time.earlier pay=true

theorem exercised (x d w pay) : changePrice x d w pay=true ↔ Exercised x d w pay := by
  simp [changePrice,Exercised,delivered,and_assoc]

structure Response where
  request : Statement
  copy : Statement
  deriving Repr, DecidableEq




def chain (x : Claim) (d : Lot) (a : Notice.File) (w : Response) (pay : Moment) :=
  let p := Notice.relation x a
  certified x d && Warning.informed p w.request.time a.letters &&
  changePrice x d w.request pay && tells x d w.copy x.file.relation.additional w.request.uid &&
  w.request.time.earlier w.copy.time && w.copy.time.earlier pay

def Opportunity (x : Claim) (d : Lot) (a : Notice.File) (w : Response) (pay : Moment) :=
  let p := Notice.relation x a
  Defence x d ∧
    (∃ e∈a.letters, Warning.Proper p e x.demand.uid x.demand.time w.request.time) ∧
    Exercised x d w.request pay ∧
    Identified x d w.copy x.file.relation.additional w.request.uid ∧
    w.request.time.earlier w.copy.time=true ∧ w.copy.time.earlier pay=true

theorem receipt (x d a w pay) : chain x d a w pay=true ↔ Opportunity x d a w pay := by
  simp [chain,Opportunity,supported,Warning.informed,List.any_eq_true,Warning.good_iff,
    exercised,delivered,and_assoc,Notice.relation,process]

def appointments (d : Lot) (w : Response) :=
  [d.supply.time,d.report.time,w.request.time,w.copy.time]
def numbers (d : Lot) (w : Response) :=
  [d.supply.uid,d.report.uid,w.request.uid,w.copy.uid]

structure Plan where
  x : Claim
  t : Moment
  previous : List Money
  file : Notice.File
  complete : Dogma.Evidence

def notices (i : Plan) := Notice.seen i.file i.t

def ready (i : Plan) (d : Lot) (w : Response) :=
  let u := notices i
  let x := i.x
  i.complete==.yes && u.complete==.yes && Notice.fits x u &&
    (Notice.moments u).all (fun t => t.earlier i.t) &&
    Trace.ordered i.previous && i.previous.all (fun e =>
      x.demand.time.earlier e.time && e.time.earlier i.t && x.file.relation.debt.direct e &&
      decide (e.uid∉oldIds x) && (x.file.papers e.uid).isNone) &&
    fresh x i.previous u (appointments d w) (numbers d w) && chain x d u w i.t

def Prepared (i : Plan) (d : Lot) (w : Response) :=
  let u := notices i
  let x := i.x
  i.complete=.yes ∧ u.complete=.yes ∧ Notice.Attributed x u ∧
    (∀ t∈Notice.moments u,t.earlier i.t=true) ∧
    Trace.Admissible i.previous ∧ (∀ e∈i.previous, x.demand.time.earlier e.time=true ∧
      e.time.earlier i.t=true ∧ Qualifies x.file.relation.debt e ∧
      e.uid∉oldIds x ∧ x.file.papers e.uid=none) ∧
    Free x i.previous u (appointments d w) (numbers d w) ∧ Opportunity x d u w i.t

theorem preparation (i d w) : ready i d w=true ↔ Prepared i d w := by
  have h (a : Option (Item Offset.Statement)) : a.isNone=true ↔ a=none := by cases a <;> simp
  simp [ready,Prepared,Notice.linked,Trace.ordered_iff,List.all_eq_true,
    direct_iff,separate,receipt,h,and_assoc]

end Dogma.Secondary.Triangle.Batch
