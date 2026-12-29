import Dogma.PleaQuantity
import Dogma.Lawsuit
import Dogma.OffsetCourt





set_option autoImplicit false

namespace Dogma.Personal.RightBeforeSurety
open Exchange Plea
open Dogma.Offset.Hearing.Opinion.Limit




structure Docket where
  number : Key
  lastDay : Nat
  filed : Moment
  replies : List Court.Plea
  deriving Repr, DecidableEq

structure Input where
  sale : Bargain.History
  cut : Moment
  blocks : List DefaultTime.Block := []
  places : List Standard.Rule := []
  readyWithHelp : Bool := false
  noOtherWay : Bool := false
  process : Option Docket := none
  deriving Repr, DecidableEq

def current (x : Bargain.History) : Input := {sale:=x,cut:=x.record.atTime}

def cash (f : Input) := Bargain.money f.sale
def tape (f : Input) := f.sale.record.events
def price (f : Input) := (cash f).units
def paid (f : Input) := volume (cash f) f.cut (tape f)
def unitCost (f : Input) := if f.sale.quantity=1 then price f else 1

def order (f : Input) : Batch.Order :=
  { supply := ⟨Bargain.goods f.sale,true,false,false,[]⟩
    cash := cash f
    divisiblePrice := true
    unitPrice := unitCost f
    sequence := .calendar
    due := ⟨f.sale.dueDay,0⟩
    voluntaryPieces := (tape f).map Item.uid }

def accepted (f : Input) := volume (Bargain.goods f.sale) f.cut (tape f) * unitCost f




def valid (f : Input) :=
  let x := f.sale
  Sale.admitted (Bargain.skeleton x) && Bargain.attached x && !x.exempt &&
  decide (x.quantity=1 ∨ x.quantity=price f) &&
  decide (x.record.terms.concluded.day ≤ x.supplyDay ∧ x.supplyDay < x.dueDay) &&
  f.cut.through x.record.atTime &&
  (tape f).all (fun e => e.time.through x.record.atTime &&
    (!(Bargain.goods x).direct e || decide (e.time.day ≤ x.supplyDay))) &&
  Batch.supported (order f) (tape f) x.record.atTime &&
  Batch.supported (order f) (tape f) f.cut &&
  EventKeys.distinct (Batch.trialKeys (tape f) {} none f.cut) &&
  f.process.all (fun s => decide (x.dueDay ≤ s.lastDay ∧ x.dueDay < s.filed.day) &&
    s.filed.through f.cut)

def Facts (f : Input) :=
  let x := f.sale
  Sale.InScope (Bargain.skeleton x) ∧
  x.seller=(x.record.terms.seller,Bargain.signed x) ∧
  x.buyer=(x.record.terms.buyer,Bargain.signed x) ∧ x.exempt=false ∧
  (x.quantity=1 ∨ x.quantity=price f) ∧
  x.record.terms.concluded.day ≤ x.supplyDay ∧ x.supplyDay < x.dueDay ∧
  f.cut.through x.record.atTime=true ∧
  (∀ e∈tape f, e.time.through x.record.atTime=true ∧
    (Qualifies (Bargain.goods x) e → e.time.day ≤ x.supplyDay)) ∧
  Batch.Compatible (order f) (tape f) x.record.atTime ∧
  Batch.Compatible (order f) (tape f) f.cut ∧
  EventKeys.Unique (Batch.trialKeys (tape f) {} none f.cut) ∧
  ∀ s, f.process=some s → x.dueDay ≤ s.lastDay ∧ x.dueDay < s.filed.day ∧
    s.filed.through f.cut=true

theorem valid_iff (f) : valid f=true ↔ Facts f := by
  have entry (e : Item Delivery) :
      (!(Bargain.goods f.sale).direct e || decide (e.time.day ≤ f.sale.supplyDay))=true ↔
      (Qualifies (Bargain.goods f.sale) e → e.time.day ≤ f.sale.supplyDay) := by
    rw [← direct_iff]
    cases (Bargain.goods f.sale).direct e <;> simp
  have dates : f.process.all (fun s => decide (f.sale.dueDay ≤ s.lastDay ∧
      f.sale.dueDay < s.filed.day) && s.filed.through f.cut)=true ↔
      ∀ s, f.process=some s → f.sale.dueDay ≤ s.lastDay ∧ f.sale.dueDay < s.filed.day ∧
        s.filed.through f.cut=true := by
    cases f.process <;> simp [Option.all,and_assoc]
  simp only [valid,Facts,Bargain.attached,Bool.and_eq_true,Sale.admission,
    beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true,entry,
    Batch.supported_iff,EventKeys.distinct_iff,dates,and_assoc]

def born (f : Input) := f.sale.record.terms.concluded.through f.cut
def debt (f : Input) :=
  if born f then (balance (cash f) f.cut (tape f)).openAmount else 0

def Outstanding (f : Input) :=
  born f=true ∧ ∃ p, Received (cash f) f.cut (tape f) p ∧ p < price f

theorem outstanding_iff (f) : 0 < debt f ↔ Outstanding f := by
  simp only [Outstanding,← received_iff,exists_eq_left',debt,balance,settle,price]
  cases born f <;> simp <;> omega

def due (f : Input) := born f && decide (f.sale.dueDay ≤ f.cut.day)

theorem due_iff (f) (ok : Facts f) :
    due f=true ↔ f.sale.dueDay ≤ f.cut.day := by
  obtain ⟨_,_,_,_,_,first,second,_⟩ := ok
  rw [due,Bool.and_eq_true,decide_eq_true_eq,born,Moment.through_iff]
  exact ⟨And.right,fun h => ⟨.inl (by omega),h⟩⟩

def payment (f : Input) : DefaultTime.Case :=
  ⟨cash f,f.places,f.cut,tape f,f.blocks,f.readyWithHelp,f.noOtherWay⟩
def prevented (f : Input) := DefaultTime.creditorLate (payment f) && f.noOtherWay
def Prevented (f : Input) := DefaultTime.Mora (payment f) ∧ f.noOtherWay=true

theorem prevented_iff (f) : prevented f=true ↔ Prevented f := by
  simp [prevented,Prevented,DefaultTime.creditor_iff]



def delayed (f : Input) :=
  decide (0 < debt f) && due f && decide (f.sale.dueDay < f.cut.day) && !prevented f

theorem delayed_iff (f) : delayed f=true ↔
    Outstanding f ∧ f.sale.dueDay < f.cut.day ∧ ¬ Prevented f := by
  simp only [delayed,due,Bool.and_eq_true,decide_eq_true_eq,outstanding_iff,
    Bool.not_eq_true',Bool.not_eq_true,← prevented_iff]
  exact ⟨fun ⟨⟨⟨h,_⟩,p⟩,w⟩ => ⟨h,p,w⟩,
    fun ⟨h,p,w⟩ => ⟨⟨⟨h,h.1,Nat.le_of_lt p⟩,p⟩,w⟩⟩



def timeBar (f : Input) :=
  f.process.any fun s => decide (s.lastDay < s.filed.day) && s.replies.any fun p =>
    p.docket==s.number && p.bond==cash f && p.byParty==(cash f).debtor &&
    s.filed.earlier p.when && p.when.through f.cut

def Opposed (f : Input) :=
  ∃ s, f.process=some s ∧ s.lastDay < s.filed.day ∧ ∃ p∈s.replies,
    p.docket=s.number ∧ p.bond=cash f ∧ p.byParty=(cash f).debtor ∧
    s.filed.earlier p.when=true ∧ p.when.through f.cut=true

theorem timeBar_iff (f) : timeBar f=true ↔ Opposed f := by
  cases h : f.process <;> simp [timeBar,Opposed,h,Option.any,List.any_eq_true,and_assoc]




def court (f : Input) (n : Nat) :=
  Batch.sue .accepted (order f) {} (tape f) f.cut {} (Batch.priceClaim (order f) n) none

theorem court_result (f n) (ok : Facts f) (past : f.sale.dueDay < f.cut.day)
    (pos : 0<n) (fits : paid f + n ≤ price f) :
    court f n = some (if paid f + n ≤ accepted f then .pass else .insufficient) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,good,unique,_⟩ := ok
  have keys := (EventKeys.distinct_iff _).mpr unique
  have book := (Batch.supported_iff ..).mpr good
  let o := order f
  let z := Batch.Totals.mk (volume o.lot f.cut (tape f)) (paid f)
  have totals : Batch.totals o (tape f) f.cut = some z := by
    rw [Batch.totals,if_pos book]; rfl
  have ready : Batch.readyFor .accepted o {} .seller (tape f) z f.cut {} = true := by
    rw [Batch.basedOnAcceptance]
    exact (Batch.ready_iff ..).mpr ⟨(Moment.before_iff ..).mpr (.inl past),.inl (by simp [o,order])⟩
  have filt := (Batch.author_rule o (tape f) z f.cut {} n).1
  have enough : ¬ (n=0 ∨ price f - paid f < n) := by omega
  have left : ¬ (price f - paid f - 0 < n) := by omega
  have allowed : Batch.allowedClaim o (Batch.priceClaim o n)=true := by
    simp [Batch.allowedClaim,Batch.priceClaim,Batch.sued]
  have covers : Batch.coveredClaim o (tape f) f.cut (Batch.priceClaim o n)=true := by
    simp [Batch.coveredClaim,show Batch.divisible o=true from rfl]
  change Batch.sue .accepted o {} _ _ {} _ none = _
  simp only [Batch.sue,keys,covers,Bool.not_true,Bool.or_self,Bool.false_eq_true,
    if_false,totals,Batch.reserved,bind,Option.bind]
  change some (Batch.decideClaim .accepted o {} (tape f) z f.cut {} (Batch.priceClaim o n) 0) = _
  simp only [Batch.decideClaim,allowed,Bool.not_true,Bool.false_eq_true,if_false]
  change some (if n=0 ∨ price f - paid f < n then _ else
    if !Batch.readyFor .accepted o {} .seller (tape f) z f.cut {} then _ else
    if price f - paid f - 0 < n then _ else
    if Batch.filterClaim .accepted o .seller {} (tape f) z f.cut {} n then _ else _) = _
  rw [if_neg enough,ready,if_neg (by decide),if_neg left]
  simp only [filt]
  rfl

end Dogma.Personal.RightBeforeSurety
