import Dogma.ExerciseLedger
import Dogma.ConditionalExit


set_option autoImplicit false
namespace Dogma.Unilateral.Fees.Terms

structure Year where
  months : Nat
  tariff : Nat
  unit : Key
  deriving Repr, DecidableEq
structure Text where
  sides : Relation
  measure : Act
  prior : Bool
  condition : Option Key
  lag : Nat
  charge : Fee
  subscription : Option Year
  deriving Repr, DecidableEq
structure Signatures where
  left : Person × Text
  right : Person × Text
  deriving Repr, DecidableEq

def price (p : Text) :=
  match p.subscription with
  | none => true
  | some y => p.measure==Act.leave && y.months==12 && p.charge.amount==y.tariff &&
      p.charge.object==Object.money y.unit

def ratified (s : Scope) (q : Question) (p : Text) (doc : Item Signatures) :=
  doc.deal==q.c.deal && p.sides==q.c && p.measure==q.act && p.prior==q.prior &&
  doc.what.left==(q.c.first.id,p) && doc.what.right==(q.c.second.id,p) &&
  price p && checkFee .notAll s q p.charge

theorem agreed (s q p d) : ratified s q p d=true ↔
    d.deal=q.c.deal ∧ p.sides=q.c ∧ p.measure=q.act ∧ p.prior=q.prior ∧
    d.what.left=(q.c.first.id,p) ∧ d.what.right=(q.c.second.id,p) ∧
    (∀ y, p.subscription=some y → p.measure=.leave ∧ y.months=12 ∧
      p.charge.amount=y.tariff ∧ p.charge.object=.money y.unit) ∧
    Admitted .notAll s q p.charge := by
  cases h : p.subscription <;> simp [ratified,price,h,fee_iff,and_assoc]

abbrev Condition := Item (Person × Key)

def met (p : Text) (xs : List Condition) (e : Item Notice) :=
  match p.condition with
  | none => true
  | some k => xs.any fun x =>
      x.deal==p.sides.deal && x.what==(p.charge.who,k) && x.time.earlier e.time

theorem before (p xs e) : met p xs e=true ↔
    ∀ k, p.condition=some k → ∃ x∈xs, x.deal=p.sides.deal ∧
      x.what=(p.charge.who,k) ∧ x.time.earlier e.time=true := by
  cases h : p.condition <;> simp [met,List.any_eq_true,h,and_assoc]

def visible {α : Type} (t : Moment) (xs : List (Item α)) :=
  xs.filter fun e => e.time.through t
def afterSign {α : Type} (d : Item Signatures) (xs : List (Item α)) :=
  xs.all fun x => d.uid != x.uid && d.time.earlier x.time

def sound (d : Item Signatures) (xs : List Condition) (a : AccountAt) :=
  d.time.through a.day && afterSign d xs && afterSign d a.notice && afterSign d a.paid &&
  Trace.ordered xs && Trace.ordered a.notice && Trace.ordered a.paid &&
  EventKeys.disjoint xs a.notice && EventKeys.disjoint xs a.paid &&
  EventKeys.disjoint a.notice a.paid

def atCut (a : AccountAt) : AccountAt :=
  {a with notice:=visible a.day a.notice, paid:=visible a.day a.paid}
def limited (p : Text) (xs : List Condition) (a : AccountAt) : AccountAt :=
  {a with notice:=a.notice.filter (met p xs)}

def assess (s q p d) (cs : List Condition) (a : AccountAt) :=
  let xs := visible a.day cs
  let b := atCut a
  if ratified s q p d && a.waitFor==p.lag && sound d xs b
  then resolveFee .notAll s q p.charge (limited p xs b) else none

theorem ledger (s q p d cs a z) :
    assess s q p d cs a=some z ↔
    let xs := visible a.day cs
    let b := atCut a
    ratified s q p d=true ∧ a.waitFor=p.lag ∧ sound d xs b=true ∧
    resolveFee .notAll s q p.charge (limited p xs b)=some z := by
  simp only [assess,Bool.and_eq_true,beq_iff_eq,and_assoc]
  split
  · next h => simp [h.1,h.2.1,h.2.2]
  · next h =>
    apply iff_of_false (by intro k; cases k)
    exact fun u => h ⟨u.1,u.2.1,u.2.2.1⟩

theorem occurrence (s q p d cs a z) (h : assess s q p d cs a=some z) :
    ∃ e∈a.notice, e.deal=q.c.deal ∧ e.what=required q ∧ d.time.earlier e.time=true ∧
      (matures e.time p.lag).through a.day=true ∧
      ∀ k, p.condition=some k → ∃ x∈cs, x.deal=p.sides.deal ∧
        x.what=(p.charge.who,k) ∧ d.time.earlier x.time=true ∧ x.time.earlier e.time=true := by
  obtain ⟨_,k,b,r⟩ := (ledger ..).mp h
  obtain ⟨_,u,ok,_⟩ := (measure_iff ..).mp r
  obtain ⟨_,_,_,_,⟨e,m,i,j,_,w⟩,_⟩ := (charges_iff ..).mp ok
  obtain ⟨v,f⟩ := List.mem_filter.mp m
  simp only [sound,afterSign,List.all_eq_true,Bool.and_eq_true,and_assoc] at b
  have l := (b.2.2.1 e v).2
  change (matures e.time a.waitFor).through a.day=true at w
  rw [k] at w
  refine ⟨e,(List.mem_filter.mp v).1,i,j,l,w,?_⟩
  intro t eq
  obtain ⟨x,u',n,p',y⟩ := (before ..).mp f t eq
  exact ⟨x,(List.mem_filter.mp u').1,n,p',(b.2.1 x u').2,y⟩

end Dogma.Unilateral.Fees.Terms
