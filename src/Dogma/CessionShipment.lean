import Dogma.CessionAuthorityCash
import Dogma.CessionDates
import Dogma.Reciprocal


set_option autoImplicit false
namespace Dogma.Cession.Shipment
open Exchange (Entries)

structure File where
  sale : Exchange.File
  currency : Key
  batch : Key
  article : Key
  objection : Key
  opened : Moment
  deliveryDue : Moment
  available : Moment
  learned : Moment
  submitted : Moment
  interlocked : Bool
  deriving DecidableEq, Repr

def supply (f : File) : Bond :=
  let b := f.sale.right.b
  ⟨f.batch,b.deal,b.source,.agreement,b.creditor,b.debtor,.doAct,.thing f.article,b.units⟩

structure Ledger where
  goods : Entries
  forSale : Entries
  fromDebtor : Entries
  deriving Repr, DecidableEq

def posted (f : File) (xs : Entries) :=
  Trace.ordered xs &&
    xs.all (fun x => f.opened.through x.time && x.time.through f.deliveryDue && (supply f).direct x) &&
    decide (volume (supply f) f.deliveryDue xs ≤ f.sale.right.b.units)

theorem posted_iff (f xs) : posted f xs=true ↔
    Trace.Admissible xs ∧
    (∀ x∈xs, f.opened.through x.time=true ∧ x.time.through f.deliveryDue=true ∧
       Qualifies (supply f) x) ∧ volume (supply f) f.deliveryDue xs ≤ f.sale.right.b.units := by
  simp [posted,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

def gap (f : File) (l : Ledger) := (balance (supply f) f.deliveryDue l.goods).openAmount

theorem undelivered (f : File) (l : Ledger) (n : Nat) (h : posted f l.goods=true) :
    gap f l=n ↔ ∃ a, Received (supply f) f.deliveryDue l.goods a ∧ a+n=f.sale.right.b.units := by
  have k := ((posted_iff ..).mp h).2.2
  simp only [gap,balance,settle,← received_iff]
  change f.sale.right.b.units-_=_ ↔ _
  constructor
  · intro e;exact ⟨_,rfl,by omega⟩
  · rintro ⟨_,rfl,w⟩;omega

def unit (f : File) := splitAt f.sale.right f.sale.m f.sale.right.b.units

def pair (f : File) : Dogma.Exchange.Pair :=
  ⟨supply f,f.sale.right.b,f.interlocked⟩

def formation (f : File) (t : Moment) :=
  Dogma.Exchange.pair (pair f) && f.sale.right.terms.due.through f.submitted &&
  f.sale.right.b.basis==.agreement && f.sale.right.b.object==.money f.currency &&
    f.sale.right.b.conduct==.doAct && Exchange.denomination f.sale==some f.currency &&
    f.batch != f.sale.m.key && f.opened.through f.deliveryDue &&
    f.deliveryDue.earlier f.sale.m.date && f.sale.m.date.earlier f.submitted &&
    f.deliveryDue.through f.available && f.deliveryDue.through f.learned &&
    f.available.through f.submitted && f.learned.through f.submitted &&
    f.submitted.through t

theorem reciprocal {f t} (h : formation f t=true) :
    Dogma.Exchange.Linked (pair f) ∧ f.sale.right.terms.due.through f.submitted=true := by
  simp only [formation,Bool.and_eq_true,and_assoc,Dogma.Exchange.pair_iff] at h
  exact ⟨h.1,h.2.1⟩

def checked (f : File) (b : Mail.Box) (l : Ledger) (t : Moment) :=
  formation f t && Exchange.valid f.sale t l.forSale && posted f l.goods &&
    Warranty.clean (unit f) t l.fromDebtor && l.fromDebtor.all (fun x => f.submitted.earlier x.time) &&
    Mail.sequenceOK b f.sale.m f.submitted &&
    Many.distinct (f.sale.m.id::(l.goods++l.forSale++l.fromDebtor).map Item.uid)

theorem checked_iff (f b l t) : checked f b l t=true ↔
    formation f t=true ∧ Exchange.valid f.sale t l.forSale=true ∧ posted f l.goods=true ∧
    Warranty.clean (unit f) t l.fromDebtor=true ∧
    (∀ x∈l.fromDebtor, f.submitted.earlier x.time=true) ∧ Mail.ConsistentDates b f.sale.m f.submitted ∧
    Many.Distinct (f.sale.m.id::(l.goods++l.forSale++l.fromDebtor).map Item.uid) := by
  simp [checked,List.all_eq_true,Mail.sequence_iff,Many.distinct_iff,and_assoc]

def event (f : File) : Item Mail.Action :=
  let m := f.sale.m
  ⟨m.id,m.deal,m.date,.pass m (.agreement f.sale.consent) true⟩

def plea (f : File) (l : Ledger) : Defence.Plea :=
  let m := f.sale.m
  ⟨m.key,m.debtor,m.old,f.deliveryDue,f.available,f.learned,decide (0<gap f l)⟩

def raisePlea (f : File) (b : Mail.Box) (l : Ledger) (v : Defence.Reading) (t : Moment) :=
  Defence.file .notified v f.sale.right b [event f] (plea f l) f.sale.m.next f.submitted t

def defence (f : File) (b : Mail.Box) (l : Ledger) (v : Defence.Reading) (t : Moment) := do
  guard (checked f b l t)
  let d ← raisePlea f b l v t
  return if d then gap f l else 0

theorem contested (f b l v t n) (pos : 0<n) :
    defence f b l v t=some n ↔
    checked f b l t=true ∧ raisePlea f b l v t=some true ∧
      ∃ a, Received (supply f) f.deliveryDue l.goods a ∧ a+n=f.sale.right.b.units := by
  cases h : checked f b l t
  · simp [defence,h,guard]
  rw [←undelivered _ _ _ ((checked_iff ..).mp h).2.2.1]
  cases w : raisePlea f b l v t <;> simp [defence,h,w,guard]
  rename_i c
  cases c <;> simp [Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)]
end Dogma.Cession.Shipment
