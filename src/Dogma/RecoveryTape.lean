import Dogma.CoverSign
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Redress.Release.Worth
open Exchange.Batch (Order Entries seen)

structure Buy where
  deal : Injury.Replace.NewDeal
  goods : Key
  price : Key
  value : Nat
  fitsProduction : Bool
  signed : Bool
  deriving Repr, DecidableEq

structure Study where
  o : Order
  thing : Key
  born : Moment
  miss : Moment
  reckoning : Moment
  currency : Key
  payback : Key
  fine : Key
  loss : Key
  penalty : Nat
  complete : Evidence
  promised : Nat
  extra : Nat
  taking : Nat
  spare : Nat
  buy : Option Buy
  barriers : List Delay.Span
  deriving Repr, DecidableEq

def first (s : Study) := s.o.lot
def entry (s : Study) (k n : Nat) : Bond :=
  {first s with key:=k,object:=.money s.currency,units:=n,conduct:=.doAct}

def second (b : Buy) := Delay.Need.replacement b.deal b.goods

def cost (b : Buy) : Bond :=
  ⟨b.price,b.deal.contract,b.deal.source,.agreement,b.deal.victim,b.deal.seller,
     .doAct,.money b.deal.currency,b.deal.qty*b.deal.each⟩

def calendar (s : Study) : Delay.Calendar := ⟨first s,s.o.due,[],s.barriers⟩

def opinion (s : Study) (b : Buy) : Sign.Inquiry :=
  ⟨calendar s,s.currency,s.miss,b.deal,b.signed,.unknown,none⟩

def purchase (s : Study) (xs : Entries) (b : Buy) :=
  Sign.reason (opinion s b) s.reckoning==.yes &&
  b.goods != b.price && decide (0<b.deal.each) &&
  volume (second b) s.reckoning xs==b.deal.qty &&
  volume (cost b) s.reckoning xs==(cost b).units &&
  xs.all fun e => e.deal != b.deal.contract ||
    (b.deal.agreed.earlier e.time && e.time.through s.reckoning &&
      ((cost b).direct e || (second b).direct e))

def Executed (s : Study) (xs : Entries) (b : Buy) :=
  Sign.reason (opinion s b) s.reckoning=.yes ∧ b.goods≠b.price ∧ 0<b.deal.each ∧
  Received (second b) s.reckoning xs b.deal.qty ∧ Received (cost b) s.reckoning xs (cost b).units ∧
  ∀ e ∈ xs,e.deal≠b.deal.contract ∨
    b.deal.agreed.earlier e.time=true ∧ e.time.through s.reckoning=true ∧
      (Qualifies (cost b) e ∨ Qualifies (second b) e)

theorem performed (s xs b) : purchase s xs b=true ↔ Executed s xs b := by
  simp [purchase,Executed,direct_iff,←received_iff,List.all_eq_true,and_assoc]

def refund (s : Study) := entry s s.payback s.o.cash.units

def accounting (s : Study) (xs : Entries) : Figures :=
  let r := volume (refund s) s.reckoning xs
  let spent := match s.buy with
    | none => 0
    | some b => volume (cost b) s.reckoning xs
  ⟨s.o.cash.units,s.promised,r,spent,s.buy.elim 0 Buy.value,s.extra,s.taking⟩

def repair (s : Study) (xs : Entries) :=
  shortage (accounting s xs)
def dispute (s : Study) (xs : Entries) (v : Rule) : File :=
  ⟨first s,⟨first s,s.miss,.missing⟩,v,s.fine,s.loss,s.currency,s.penalty,repair s xs,s.complete⟩

def paid (s : Study) (ys : Entries) (t : Moment) :=
  ledger (dispute s (seen ys t) .usual) t (seen ys t)
def count (s : Study) (ys : Entries) (t : Moment) :=
  (paid s ys t).forLoss

def made (s : Study) (xs : Entries) :=
  match s.buy with
  | none => canAssemble 1 s.spare false 0
  | some b => canAssemble 1 s.spare b.fitsProduction (volume (second b) s.reckoning xs)

def belonging (s : Study) (xs : Entries) (e : Item Delivery) :=
  e.deal != s.o.lot.deal ||
    (s.o.cash.direct e && s.born.through e.time && e.time.earlier s.miss) ||
    ((refund s).direct e && s.miss.earlier e.time && e.time.through s.reckoning) ||
    (s.reckoning.earlier e.time && ((entry s s.fine s.penalty).direct e ||
      (entry s s.loss (repair s xs)).direct e))

def InBook (s : Study) (xs : Entries) (e : Item Delivery) :=
  e.deal≠s.o.lot.deal ∨
    Qualifies s.o.cash e ∧ s.born.through e.time=true ∧ e.time.earlier s.miss=true ∨
    Qualifies (refund s) e ∧ s.miss.earlier e.time=true ∧ e.time.through s.reckoning=true ∨
    s.reckoning.earlier e.time=true ∧
      (Qualifies (entry s s.fine s.penalty) e ∨ Qualifies (entry s s.loss (repair s xs)) e)

theorem belongs (s xs e) : belonging s xs e=true ↔ InBook s xs e := by
  simp [belonging,InBook,direct_iff,and_assoc,or_assoc]

def verified (s : Study) (t : Moment) (ys : Entries) :=
  let xs := seen ys t
  let o := s.o
  s.born.through o.due && o.due.earlier s.miss && s.miss.through s.reckoning &&
  s.reckoning.through t && o.lot.basis==.agreement && o.cash.basis==.agreement &&
  o.lot.units==1 && o.lot.object==.thing s.thing && o.cash.object==.money s.currency &&
  o.cash.source==o.lot.source &&
  EventKeys.distinct [o.cash.key,o.lot.key,s.fine,s.loss,s.payback] &&
  Trace.ordered xs && xs.all (belonging s xs) &&
  Exchange.Batch.totals o (Court.exchange o ys t) t==some ⟨0,o.cash.units⟩ &&
  decide (volume (refund s) s.reckoning xs≤o.cash.units) &&
  Delay.covers (calendar s) ⟨0,o.lot.units⟩ s.miss && s.buy.all (purchase s xs)

def Full (s : Study) (t : Moment) (ys : Entries) :=
  let xs := seen ys t
  let o := s.o
  s.born.through o.due=true ∧ o.due.earlier s.miss=true ∧ s.miss.through s.reckoning=true ∧
  s.reckoning.through t=true ∧ o.lot.basis=.agreement ∧ o.cash.basis=.agreement ∧
  o.lot.units=1 ∧ o.lot.object=.thing s.thing ∧ o.cash.object=.money s.currency ∧
  o.cash.source=o.lot.source ∧
  EventKeys.Unique [o.cash.key,o.lot.key,s.fine,s.loss,s.payback] ∧
  Trace.Admissible xs ∧ (∀ e ∈ xs, InBook s xs e) ∧
  Exchange.Batch.Compatible o (Court.exchange o ys t) t ∧
  Received o.lot t (Court.exchange o ys t) 0 ∧
  Received o.cash t (Court.exchange o ys t) o.cash.units ∧
  volume (refund s) s.reckoning xs≤o.cash.units ∧
  Delay.covers (calendar s) ⟨0,o.lot.units⟩ s.miss=true ∧
  ∀ b, s.buy=some b → Executed s xs b

theorem full (s t ys) : verified s t ys=true ↔ Full s t ys := by
  cases e : s.buy <;> simp [verified,Full,EventKeys.distinct_iff,Trace.ordered_iff,belongs,
    List.all_eq_true,e,Option.all,performed,Exchange.Batch.totals_iff,and_assoc]

end Dogma.Redress.Release.Worth
