import Dogma.PleaContract
import Dogma.BatchProtection




set_option autoImplicit false
namespace Dogma.Cession.PleaContract

structure Contract where
  price : Right
  goods : Instalments.Case
  unitPrice : Nat
  divisiblePrice : Bool
  opened : Moment
  deliveryDue : Moment
  ordinaryRule : Evidence
  deriving Repr, DecidableEq

structure Story where
  terms : Contract
  f : Shipment.File
  box : Mail.Box
  ledger : Shipment.Ledger

  acceptedPieces : List Key
  confirmed : Evidence
  completeThrough : Option Moment
  furtherPossible : Evidence
  demand : Item Bond
  author : Person
  cut : Moment
  deriving Repr, DecidableEq

namespace Story

def order (s : Story) : Dogma.Exchange.Batch.Order :=
  { supply := s.terms.goods, cash := s.terms.price.b, divisiblePrice := s.terms.divisiblePrice,
    unitPrice := s.terms.unitPrice, sequence := .calendar, due := s.terms.price.terms.due,
    voluntaryPieces := s.acceptedPieces }

def point (s : Story) : Bound := ⟨s.terms.price, Shipment.plea s.f s.ledger⟩
def nominal (s : Story) := s.terms.goods.debt.units
def taken (s : Story) := volume s.terms.goods.debt s.terms.deliveryDue s.ledger.goods
def paid (s : Story) := Shipment.received s.f s.ledger s.cut

def contractOK (s : Story) :=
  s.terms.price == s.f.sale.right && s.terms.goods.debt == Shipment.supply s.f &&
  s.terms.opened == s.f.opened && s.terms.deliveryDue == s.f.deliveryDue &&
  s.terms.unitPrice == 1 && s.terms.ordinaryRule == .yes &&
  Dogma.Exchange.Batch.divisible s.order &&
  Dogma.Exchange.Batch.supported s.order s.ledger.goods s.terms.deliveryDue &&
  s.terms.opened.through s.terms.price.terms.due &&
  Many.distinct s.acceptedPieces &&
  s.acceptedPieces.all (fun k => s.ledger.goods.any (fun x => x.uid == k))

def Agreement (s : Story) :=
  s.terms.price = s.f.sale.right ∧ s.terms.goods.debt = Shipment.supply s.f ∧
  s.terms.opened = s.f.opened ∧ s.terms.deliveryDue = s.f.deliveryDue ∧
  s.terms.unitPrice = 1 ∧ s.terms.ordinaryRule = .yes ∧
  Dogma.Exchange.Batch.divisible s.order = true ∧
  Dogma.Exchange.Batch.Compatible s.order s.ledger.goods s.terms.deliveryDue ∧
  s.terms.opened.through s.terms.price.terms.due = true ∧
  Many.Distinct s.acceptedPieces ∧
  (∀ k ∈ s.acceptedPieces, ∃ x ∈ s.ledger.goods, x.uid = k)

theorem contract_iff (s : Story) : s.contractOK = true ↔ s.Agreement := by
  simp [contractOK, Agreement, Dogma.Exchange.Batch.supported_iff, Many.distinct_iff,
    List.all_eq_true, List.any_eq_true, and_assoc]



def procedureOK (s : Story) :=
  s.demand.deal == s.f.sale.m.deal && s.demand.what == (Shipment.unit s.f).acquired.b &&
  s.author == s.demand.what.debtor && s.f.sale.m.date.earlier s.demand.time &&
  s.f.sale.right.terms.due.through s.demand.time && s.demand.time.earlier s.f.submitted &&
  Mail.seen s.box s.f.submitted s.f.sale.m &&
  Many.distinct (s.demand.uid :: s.f.objection :: s.f.sale.m.id ::
    (s.ledger.goods ++ s.ledger.forSale ++ s.ledger.fromDebtor).map Item.uid)

def Procedure (s : Story) :=
  s.demand.deal = s.f.sale.m.deal ∧ s.demand.what = (Shipment.unit s.f).acquired.b ∧
  s.author = s.demand.what.debtor ∧ s.f.sale.m.date.earlier s.demand.time = true ∧
  s.f.sale.right.terms.due.through s.demand.time = true ∧ s.demand.time.earlier s.f.submitted = true ∧
  (∃ l ∈ s.box.letters, Mail.Effective s.box.view s.f.sale.m s.f.submitted l) ∧
  Many.Distinct (s.demand.uid :: s.f.objection :: s.f.sale.m.id ::
    (s.ledger.goods ++ s.ledger.forSale ++ s.ledger.fromDebtor).map Item.uid)

theorem procedure_iff (s : Story) : s.procedureOK = true ↔ s.Procedure := by
  simp [procedureOK, Procedure, Mail.notified, Many.distinct_iff, and_assoc]




def check (s : Story) :=
  s.contractOK && s.procedureOK && s.confirmed == .yes &&
  s.completeThrough.any (s.cut.through ·) && s.furtherPossible == .no &&
  Shipment.checked s.f s.box s.ledger s.cut && decide (s.paid ≤ s.nominal)

def Facts (s : Story) :=
  s.Agreement ∧ s.Procedure ∧ s.confirmed = .yes ∧
  (∃ t, s.completeThrough = some t ∧ s.cut.through t = true) ∧ s.furtherPossible = .no ∧
  Shipment.checked s.f s.box s.ledger s.cut = true ∧ s.paid ≤ s.nominal

theorem check_iff (s : Story) : s.check = true ↔ s.Facts := by
  cases e : s.completeThrough <;>
    simp [check, Facts, contract_iff, procedure_iff, e, Option.any, and_assoc]

variable {s : Story}

theorem Facts.checked (h : s.Facts) : Shipment.checked s.f s.box s.ledger s.cut = true :=
  h.2.2.2.2.2.1

theorem Facts.formed (h : s.Facts) : Exchange.Formed s.f.sale s.f.submitted := by
  have facts := (Shipment.checked_iff ..).mp h.checked
  have sale := facts.2.1
  simp only [Exchange.valid, Bool.and_eq_true, Exchange.formed_iff] at sale
  have date := Moment.trans h.2.1.2.2.2.1 h.2.1.2.2.2.2.2.1
  exact ⟨by simp [Moment.through, date], sale.1.2⟩

theorem Facts.same (h : s.Facts) : Same s.point s.f.sale.right := by
  obtain ⟨_,k,d,o,_⟩ := h.formed.2.1
  exact ⟨h.1.1,k.symm,d.symm,o.symm⟩

theorem Facts.nominal_eq (h : s.Facts) : s.nominal = s.f.sale.right.b.units := by
  rw [nominal, h.1.2.1]
  rfl

theorem Facts.exchange (h : s.Facts) :
    Dogma.Exchange.Linked ⟨s.terms.goods.debt,s.terms.price.b,s.f.interlocked⟩ ∧
    s.terms.goods.debt.source = s.terms.price.b.source ∧
    s.terms.goods.debt.basis = .agreement ∧ s.terms.price.b.basis = .agreement ∧
    s.terms.goods.debt.object = .thing s.f.article ∧
    s.terms.price.b.object = .money s.f.currency ∧
    s.terms.goods.debt.units = s.terms.price.b.units := by
  have formed := ((Shipment.checked_iff ..).mp h.checked).1
  have linked := (Shipment.reciprocal formed).1
  simp only [Shipment.formation, Bool.and_eq_true, beq_iff_eq, and_assoc] at formed
  rw [h.1.1, h.1.2.1]
  exact ⟨linked,rfl,rfl,formed.2.2.1,rfl,formed.2.2.2.1,rfl⟩

theorem Facts.dates (h : s.Facts) :
    s.f.opened.through s.f.deliveryDue = true ∧ s.f.deliveryDue.earlier s.f.sale.m.date = true ∧
    s.f.sale.m.date.earlier s.f.submitted = true ∧
    s.f.deliveryDue.through s.f.available = true ∧ s.f.deliveryDue.through s.f.learned = true ∧
    s.f.available.through s.f.submitted = true ∧ s.f.learned.through s.f.submitted = true ∧
    s.f.submitted.through s.cut = true := by
  have formed := ((Shipment.checked_iff ..).mp h.checked).1
  simp only [Shipment.formation, Bool.and_eq_true, and_assoc] at formed
  exact formed.2.2.2.2.2.2.2

theorem Facts.basis (h : s.Facts) :
    Before s.box s.f.sale.m s.f.submitted s.f.deliveryDue := by
  intro l _ e d r
  obtain ⟨a,t,j,send,_⟩ := e
  have earlier := h.dates.2.1
  have sent := a.2.2.2.2.2.2
  have eq := Option.some.inj (j.symm.trans r)
  subst t
  simp only [Moment.through_iff, Moment.before_iff] at earlier sent send ⊢
  omega

theorem Facts.goods (h : s.Facts) :
    Trace.Admissible s.ledger.goods ∧
    (∀ x ∈ s.ledger.goods, s.terms.opened.through x.time = true ∧
      x.time.through s.terms.deliveryDue = true ∧ Qualifies s.terms.goods.debt x) ∧
    s.taken ≤ s.nominal := by
  have p := (Shipment.posted_iff ..).mp ((Shipment.checked_iff ..).mp h.checked).2.2.1
  rw [taken, h.nominal_eq, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1]
  exact p

theorem Facts.money (h : s.Facts) :
    Trace.Admissible s.ledger.fromDebtor ∧
    (∀ x ∈ s.ledger.fromDebtor, s.f.submitted.earlier x.time = true ∧
      x.time.through s.cut = true ∧ Qualifies s.demand.what x) ∧ s.paid ≤ s.nominal := by
  obtain ⟨_,_,_,w,l,_⟩ := (Shipment.checked_iff ..).mp h.checked
  obtain ⟨_,tr,g⟩ := (Warranty.clean_iff ..).mp w
  rw [h.2.1.2.1]
  exact ⟨tr,fun x i => ⟨l x i,(g x i).2.2⟩,h.2.2.2.2.2.2⟩

theorem Facts.gap_iff (h : s.Facts) (n : Nat) :
    Shipment.gap s.f s.ledger = n ↔ s.taken + n = s.nominal := by
  rw [Shipment.undelivered _ _ _ ((Shipment.checked_iff ..).mp h.checked).2.2.1]
  simp [← received_iff, taken, h.nominal_eq, h.1.2.1, h.1.2.2.2.1]

end Story
end Dogma.Cession.PleaContract
