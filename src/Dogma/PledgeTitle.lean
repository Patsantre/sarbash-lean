import Dogma.PledgeDated
import Dogma.PromiseReceipts
import Dogma.PledgeCorporation
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File

inductive Route where
  | initial
  | death (e : Data)
  | company (x : Company.Record)




def plain (i : Input) (t : Moment) :=
  let b := i.file.payment.primary.b
  b.conduct=.doAct ∧ b.object=.money i.data.currency ∧ b.creditor≠b.debtor ∧
  liveAt i.file i.facts.starts t=true ∧ i.data.born.through t=true ∧
  t.through i.file.payment.move.date=true ∧
  i.offer.all (fun o => i.facts.starts.through o.request.offered.time &&
    o.request.offered.time.through t)=true
instance (i t) : Decidable (plain i t) := by unfold plain; dsimp only; infer_instance

def stage (i : Input) (r : Route) (v : Timing) (s : Size) (t : Moment) : Option Status :=
  match r with
  | .death e => inheritance i e v s t
  | .company x => Company.examine i x v s t
  | .initial =>
    if plain i t then
      let b := i.file.payment.primary.b
      some ⟨b,b.units,Inheritance.own i.file i.data t,Denial.read i v s t⟩
    else none

def change (i : Input) (r : Route) (who : Person) :=
  match r with
  | .initial => Party.mk who i.data.born i.data.born
  | .death e => heir e
  | .company x => Company.atChange x who

theorem originalTerms (i r v s t z) (ok : stage i r v s t=some z) :
    z.title={i.file.payment.primary.b with debtor:=(change i r z.title.debtor).now} ∧
    z.beforeRefusal=Inheritance.own i.file i.data t := by
  cases r with
  | death e =>
    obtain ⟨_,a,_,b,_⟩ := heirTitle _ _ _ _ _ _ ok
    exact ⟨a,b⟩
  | company x =>
    obtain ⟨_,a,_,b,_⟩ := Company.continuous _ _ _ _ _ _ ok
    exact ⟨a,b⟩
  | initial =>
    simp only [stage] at ok
    split at ok
    · cases ok; exact ⟨rfl,rfl⟩
    contradiction

structure Payments where
  prior : List (Item Delivery)
  later : List (Item Delivery)
  deriving Repr, DecidableEq

def notProposed (i : Input) (x : Item Delivery) :=
  x.uid != i.file.payment.paid.delivery.uid &&
  i.offer.all fun o =>
    x.uid != o.request.offered.uid && x.time.earlier o.request.offered.time

def distinct (i : Input) (x : Item Delivery) :=
  x.uid≠i.file.payment.paid.delivery.uid ∧ ∀ o, i.offer=some o →
    x.uid≠o.request.offered.uid ∧ x.time.earlier o.request.offered.time=true

theorem separate (i x) : notProposed i x=true ↔ distinct i x := by
  cases h : i.offer <;> simp [notProposed,distinct,h,Option.all,and_assoc]

def valid (i : Input) (p : Party) (b : Bond) (t : Moment) (xs : Payments) :=
  Trace.ordered (xs.prior++xs.later) &&
  (xs.prior++xs.later).all (notProposed i) &&
  xs.prior.all (fun x => i.file.payment.primary.b.direct x &&
    i.data.born.through x.time && x.time.earlier p.event) &&
  xs.later.all (fun x => b.direct x && p.since.through x.time && x.time.through t)

def Accurate (i : Input) (p : Party) (b : Bond) (t : Moment) (xs : Payments) :=
  Trace.Admissible (xs.prior++xs.later) ∧
  (∀ x ∈ xs.prior++xs.later, distinct i x) ∧
  (∀ x ∈ xs.prior, Qualifies i.file.payment.primary.b x ∧
    i.data.born.through x.time=true ∧ x.time.earlier p.event=true) ∧
  (∀ x ∈ xs.later, Qualifies b x ∧ p.since.through x.time=true ∧ x.time.through t=true)

theorem valid_iff (i p b t xs) : valid i p b t xs=true ↔ Accurate i p b t xs := by
  simp only [valid,Accurate,Bool.and_eq_true,List.all_eq_true,Trace.ordered_iff,
    separate,direct_iff,and_assoc]

end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
