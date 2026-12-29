import Dogma.ResaleClaimPrice
import Dogma.Sale
import Dogma.Redress





set_option autoImplicit false
namespace Dogma.Injury.Replace.ResaleClaim
open Obligations.Surety (Component)
open Redress (Incident Breach)


structure Lot where
  unit : Sale.Terms
  count : Nat
  signatures : Origin.Assembly

def goods (l : Lot) := {Sale.transfer l.unit with units:=l.count}
def money (l : Lot) := {Sale.fee l.unit with units:=l.count*l.unit.price}
def owed (v : Side) (l : Lot) : Bond :=
  match v with | .seller => money l | .buyer => goods l



structure Posting where
  entry : Item Delivery
  part : Component

def main (xs : List Posting) :=
  (xs.filter (fun x => x.part==.principal)).map Posting.entry

theorem main_iff (xs e) : e ∈ main xs ↔
    ∃ x ∈ xs, x.part=.principal ∧ x.entry=e := by
  simp [main,List.mem_map,List.mem_filter,and_assoc]

theorem nonprincipal (x xs) (h : x.part≠Component.principal) :
    main (x::xs)=main xs := by
  have a : (x.part==Component.principal)=false := by simp [h]
  simp [main,List.filter,a]

structure File where
  first : Lot
  venue : Venue.Case
  due : Moment
  breach : Incident
  stopped : Moment
  plannedEnd : Moment
  known : Moment
  caused : Evidence
  valued : Moment
  seen : Moment
  journal : List Posting
  market : List Spot
  damageKey : Key
  linked : Bool
  liable : Bool

structure Cover where
  next : Lot
  against : Target
  known : Moment
  comparable : Evidence
  replaces : Evidence

def entries (f : File) := f.journal.filter fun p => p.entry.time.through f.seen
def records (f : File) := main (entries f)
def paper (f : File) (l : Lot) : Sale.DealFile :=
  ⟨l.unit,l.signatures,(entries f).map Posting.entry,f.valued⟩

def original (f : File) : Contract :=
  ⟨goods f.first,f.venue,f.stopped,f.known,f.stopped.earlier f.plannedEnd,
    some f.breach.event,f.caused,f.first.unit.currency,f.first.unit.price⟩

def ledger (f : File) : Units.File := ⟨original f,records f,f.valued,f.valued⟩
def replacement (y : Cover) : NewDeal :=
  let s := y.next.unit
  ⟨s.buyer,s.seller,s.deal,y.against.key,y.against.deal,y.against.product,
    .thing s.thing,s.concluded,y.known,y.comparable,y.replaces,s.currency,y.next.count,s.price⟩




def retained (f : File) :=
  let n := Units.credit (ledger f)
  volume (money f.first) f.stopped (records f)==n*f.first.unit.price &&
  volume (money f.first) f.seen (records f)==n*f.first.unit.price &&
  volume (goods f.first) f.seen (records f)==n

def Retained (f : File) : Prop :=
  let n := Units.credit (ledger f)
  Received (money f.first) f.stopped (records f) (n*f.first.unit.price) ∧
  Received (money f.first) f.seen (records f) (n*f.first.unit.price) ∧
  Received (goods f.first) f.seen (records f) n

theorem retained_iff (f) : retained f=true ↔ Retained f := by
  simp only [retained,Retained,Bool.and_eq_true,beq_iff_eq,received_iff,and_assoc]

def base (v : Side) (f : File) :=
  Sale.admitted (paper f f.first) && f.venue.born==f.first.unit.concluded &&
  f.first.unit.concluded.through f.due && f.due.earlier f.breach.event &&
  f.breach.debt==owed v f.first && (f.breach.kind==Breach.missing || f.breach.kind==Breach.defective) &&
  f.valued.through f.seen && (v != .seller || retained f)

def Base (v : Side) (f : File) : Prop :=
  Sale.InScope (paper f f.first) ∧ f.venue.born=f.first.unit.concluded ∧
  f.first.unit.concluded.through f.due=true ∧ f.due.earlier f.breach.event=true ∧
  f.breach.debt=owed v f.first ∧ (f.breach.kind=.missing ∨ f.breach.kind=.defective) ∧
  f.valued.through f.seen=true ∧ (v=.seller → Retained f)

theorem base_iff (v f) : base v f=true ↔ Base v f := by
  cases v <;> simp [base,Base,Sale.admission,retained_iff,and_assoc]



inductive Search where | signed (y : Cover) | absent | unknown

def assess (v : Side) (f : File) (a : Search) : List Report :=
  if base v f then
    match a with
    | .signed y =>
      if Sale.admitted (paper f y.next) then
        let a := Access.agreed (replacement y)
        match v with
        | .buyer => Units.select (ledger f) rule a f.market none
        | .seller => value .seller (ledger f) a f.market
      else []
    | .absent => value v (ledger f) .absent f.market
    | .unknown => []
  else []

def Facts (v : Side) (f : File) (y : Cover) : Prop :=
  Base v f ∧ Sale.InScope (paper f y.next) ∧ Full v (ledger f) (replacement y)

def difference (v : Side) (f : File) (y : Cover) :=
  y.next.count * shortfall v f.first.unit.price y.next.unit.price



def concretePrice (v : Side) (f : File) (y : Cover) :=
  if y.next.count==(Units.rest (ledger f)).duty.units then assess v f (.signed y) else []

theorem concretePrice_eq (v f y) :
    concretePrice v f y =
      if base v f && Sale.admitted (paper f y.next) then
        value v (ledger f) (.agreed (replacement y)) f.market else [] := by
  by_cases a : y.next.count=(Units.rest (ledger f)).duty.units
  · have same := originalDeal (ledger f) (replacement y) f.market none a
    cases v <;> simp only [concretePrice,beq_iff_eq,a,if_true,assess,
      Bool.and_eq_true,same] <;> split <;> simp_all
  · have no : (replacement y).qty≠(Units.rest (ledger f)).duty.units := a
    simp [concretePrice,a,value,no]

theorem concretePrice_iff (v f y z) : z ∈ concretePrice v f y ↔
    Facts v f y ∧ z=⟨y.next.count,0,0,difference v f y,none⟩ := by
  simp only [concretePrice_eq,Price.on,Bool.and_eq_true,base_iff,Sale.admission,
    agreed_iff,Facts,and_assoc]
  rfl

theorem sellerPrice_iff (f y z) : z ∈ assess .seller f (.signed y) ↔
    Facts .seller f y ∧ z=⟨y.next.count,0,0,y.next.count*(f.first.unit.price-y.next.unit.price),none⟩ := by
  simp only [assess,Price.on,base_iff,Sale.admission,agreed_iff,Facts,and_assoc]
  rfl

theorem marketOnly (v f z) : z ∈ assess v f .absent ↔
    Base v f ∧ Foundation (ledger f) ∧ ∃ i ∈ current (Units.rest (ledger f)) f.valued f.market none,
      z=⟨0,f.first.count-Units.credit (ledger f),0,
        (f.first.count-Units.credit (ledger f))*shortfall v f.first.unit.price i.price,some i⟩ := by
  simp only [assess,Price.on,base_iff,market_iff]
  rfl

theorem buyer (f y) (b : Base .buyer f) (p : Sale.InScope (paper f y.next)) :
    assess .buyer f (.signed y)=
      Units.select (ledger f) rule (.agreed (replacement y)) f.market none := by
  simp only [assess,if_pos ((base_iff ..).mpr b),if_pos ((Sale.admission ..).mpr p)]

theorem buyerMarket (f) (b : Base .buyer f) :
    assess .buyer f .absent=Units.select (ledger f) rule .absent f.market none := by
  simp only [assess,if_pos ((base_iff ..).mpr b)]
  exact originalMarket ..



def execution (f : File) (y : Cover) : Option (Account × Account) :=
  if Sale.admitted (paper f y.next) && decide (0<y.next.count) then
    some (balance (goods y.next) f.seen (records f),balance (money y.next) f.seen (records f))
  else none

theorem execution_iff (f y a b) : execution f y=some (a,b) ↔
    Sale.InScope (paper f y.next) ∧ 0<y.next.count ∧
    (∃ n, Received (goods y.next) f.seen (records f) n ∧ Balances y.next.count n a) ∧
    ∃ p, Received (money y.next) f.seen (records f) p ∧
      Balances (y.next.count*y.next.unit.price) p b := by
  simp only [execution,Defects.if_result,Bool.and_eq_true,decide_eq_true_eq,
    Sale.admission,Option.some.injEq,Prod.mk.injEq,balance_iff,and_assoc]
  rfl

def performed (f : File) (y : Cover) :=
  Sale.admitted (paper f y.next) && decide (0<y.next.count) &&
  volume (goods y.next) f.seen (records f)==y.next.count &&
  volume (money y.next) f.seen (records f)==y.next.count*y.next.unit.price

def Executed (f : File) (y : Cover) : Prop :=
  Sale.InScope (paper f y.next) ∧ 0<y.next.count ∧
  Received (goods y.next) f.seen (records f) y.next.count ∧
  Received (money y.next) f.seen (records f) (y.next.count*y.next.unit.price)

theorem performed_iff (f y) : performed f y=true ↔ Executed f y := by
  simp only [performed,Executed,Bool.and_eq_true,Sale.admission,decide_eq_true_eq,
    beq_iff_eq,received_iff,and_assoc]

theorem exactExecution (f y) : performed f y=true ↔
    execution f y=some (⟨y.next.count,0,0⟩,⟨y.next.count*y.next.unit.price,0,0⟩) := by
  rw [performed_iff,execution_iff]
  have exactSum (b : Bond) (n : Nat) :
      (∃ m, Received b f.seen (records f) m ∧ Balances n m ⟨n,0,0⟩) ↔
        Received b f.seen (records f) n := by
    simp [Balances,←received_iff]
    exact eq_comm
  simp only [Executed,exactSum]

theorem times (v f y) (h : Facts v f y) :
    f.breach.event.through f.stopped=true ∧ f.stopped.earlier f.plannedEnd=true ∧
    f.caused=.yes ∧ f.stopped.through y.next.unit.concluded=true ∧
    y.next.unit.concluded.through f.valued=true ∧ f.valued.through f.seen=true := by
  obtain ⟨b,_,w,k,_⟩ := h
  obtain ⟨_,_,_,_,_,_,e,c,t,eq,_,u⟩ := w
  change some f.breach.event=some t at eq
  cases eq
  have dates : (original f).stopped.through (replacement y).agreed=true ∧
      (replacement y).agreed.through (ledger f).cut=true := by
    cases v with
    | seller =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,j,_,_,d,_⟩ := (sellerParties ..).mp k
      exact ⟨d,j⟩
    | buyer =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,j,_,_,d,_⟩ := (concrete ..).mp k
      exact ⟨d,j⟩
  exact ⟨u,e,c,dates.1,dates.2,b.2.2.2.2.2.2.1⟩

theorem resale (f y) (h : Facts .seller f y) :
    f.breach.debt=money f.first ∧ y.next.unit.seller=f.first.unit.seller ∧
    y.next.unit.buyer≠f.first.unit.buyer ∧ y.next.unit.deal≠f.first.unit.deal ∧
    y.against=target (original f) ∧ y.comparable=.yes ∧ y.replaces=.yes ∧
    y.next.unit.currency=f.first.unit.currency ∧
    ∃ n, Received (goods f.first) f.stopped (records f) n ∧
      n+y.next.count=f.first.count ∧ 0<y.next.count ∧
      Received (money f.first) f.stopped (records f) (n*f.first.unit.price) := by
  obtain ⟨b,_,_,m,q⟩ := h
  obtain ⟨key,deal,party,_,other,cur,pos,_,rep,comp,_,_,_,_,old,obj,_⟩ :=
    (sellerParties ..).mp m
  have tie : y.against=target (original f) := by
    exact show Target.mk y.against.deal y.against.key y.against.product =
        Target.mk (original f).duty.deal (original f).duty.key (original f).duty.object from
      by rw [show y.against.deal=(original f).duty.deal from old,
             show y.against.key=(original f).duty.key from key,
             show y.against.product=(original f).duty.object from obj]
  exact ⟨b.2.2.2.2.1,party,other,deal,tie,comp,rep,cur,Units.credit (ledger f),
    (received_iff ..).mp rfl,q,pos,(b.2.2.2.2.2.2.2 rfl).1⟩



theorem unpaid (f y) (h : Facts .seller f y) :
    (balance f.breach.debt f.stopped (records f)).openAmount=y.next.count*f.first.unit.price ∧
    0<(balance f.breach.debt f.breach.event (records f)).openAmount := by
  obtain ⟨debt,_,_,_,_,_,_,_,n,_,total,pos,paid⟩ := resale f y h
  have price : 0<f.first.unit.price := h.1.1.2.2.2.2.1
  have e : (balance f.breach.debt f.stopped (records f)).openAmount =
      y.next.count*f.first.unit.price := by
    rw [debt,balance,(received_iff ..).mpr paid]
    change f.first.count*f.first.unit.price-n*f.first.unit.price=_
    rw [←total,Nat.add_mul]
    exact Nat.add_sub_cancel_left ..
  have mono := decreasing f.breach.debt (records f) _ _ (times _ _ _ h).1
  rw [e] at mono
  exact ⟨e,Nat.lt_of_lt_of_le (Nat.mul_pos pos price) mono⟩

end Dogma.Injury.Replace.ResaleClaim
