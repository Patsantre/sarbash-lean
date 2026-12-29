import Dogma.EarnestRight
import Dogma.Reciprocal



set_option autoImplicit false
namespace Dogma.Earnest.Bargain
open Earnest.Paper (Folder ruling)
inductive Clock where | afterDelivery | fixed
  deriving DecidableEq, Repr
structure Terms where
  id : Key
  buyer : Person
  seller : Person
  product : Key
  quantity : Nat
  currency : Key
  price : Nat
  due : Moment
  clock : Clock
  deriving DecidableEq, Repr
structure Signature where
  terms : Terms
  who : Person
  empowered : Bool
  made : Moment
  available : Moment
structure Case where
  folder : Folder
  offer : Terms
  marks : List Signature
  goods : Key
  price : Key
  down : Key
  log : List (Item Delivery)

def agrees (x : Case) (d : Moment) (p : Person) (s : Signature) :=
  s.terms==x.offer && s.who==p && s.empowered &&
    s.made.through x.folder.payment.transferred && s.made.through s.available && s.available.through d

def matched (x : Case) :=
  let s := x.folder.sale
  let w := x.offer
  w.id==s.id && w.buyer==s.buyer && w.seller==s.seller && s.buyer != s.seller &&
    w.price==s.price && w.due==s.due && decide (0<w.quantity ∧ 0<w.price) &&
    x.goods != x.price

def formed (x : Case) (d : Moment) :=
  matched x && x.marks.any (agrees x d x.offer.buyer) && x.marks.any (agrees x d x.offer.seller)

def Assent (x : Case) (d : Moment) (p : Person) :=
  ∃ s ∈ x.marks, s.terms=x.offer ∧ s.who=p ∧ s.empowered=true ∧
    s.made.through x.folder.payment.transferred=true ∧ s.made.through s.available=true ∧
    s.available.through d=true
theorem assent_iff (x d) : formed x d=true ↔
    matched x=true ∧ Assent x d x.offer.buyer ∧ Assent x d x.offer.seller := by
  simp [formed,agrees,Assent,List.any_eq_true,and_assoc]

def exchange (x : Case) : Exchange.Pair :=
  let w := x.offer
  ⟨⟨x.goods,w.id,w.id,.agreement,w.seller,w.buyer,.doAct,.thing w.product,w.quantity⟩,
   ⟨x.price,w.id,w.id,.agreement,w.buyer,w.seller,.doAct,.money w.currency,w.price⟩,
   w.clock==.afterDelivery⟩
def paid (x : Case) : Item Delivery :=
  let f := x.folder.payment
  ⟨x.down,f.contract,f.transferred,⟨x.price,f.payer,f.recipient,.money x.offer.currency,f.sum⟩⟩
def tender (x : Case) (t : Moment) := amount x.folder.sale x.folder.payment t
def before (x : Case) (t : Moment) := x.log.filter (fun e => e.time.earlier t)
def received (x : Case) (t : Moment) := volume (exchange x).first t (before x t)
def order (x : Case) (t : Moment) :=
  let seen := x.log.filter (fun e => e.time.through t)
  Trace.ordered (paid x :: seen) && seen.all (fun e => (exchange x).first.direct e) &&
    decide (volume (exchange x).first t seen≤x.offer.quantity)
def payable (x : Case) (t : Moment) :=
  match x.offer.clock with
  | .fixed => x.offer.due.through t
  | .afterDelivery => Exchange.afterFull (exchange x) (before x t) t

theorem posted (x t n) (a : matched x=true) (h : tender x t=n) (p : 0<n) :
    Received (exchange x).second t [paid x] n := by
  obtain ⟨d,y,z,_,k,_,m⟩ := (Earnest.paid _ _ _ _ p).mp h
  simp only [matched,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨i,b⟩,s⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := a
  rw [←received_iff]
  simp [volume,paid,Bond.direct,exchange,i,d,b,s,y,z,m,p,k]

theorem byGoods (x t) (u : x.offer.clock=.afterDelivery) :
    payable x t=true ↔ Exchange.Linked (exchange x) ∧ Trace.Admissible (before x t) ∧
      0<x.offer.quantity ∧ x.offer.quantity≤received x t := by
  simp only [payable,u,Exchange.after_iff,←received_iff,received]
  simp [exchange]

def evidence (x : Case) (t d : Moment) :=
  (ruling x.folder t d).map fun a => effect x.folder.sale.id (tender x t) a false

def priceLeft (x : Case) (t d : Moment) := do
  let z ← evidence x t d
  if formed x d && order x t && decide (0<z.inPrice) then
    some (x.offer.price-z.inPrice,payable x t)
  else none

theorem calculation (x t d n b) :
    priceLeft x t d=some (n,b) ↔ formed x d=true ∧ order x t=true ∧
      (ruling x.folder t d=some .earnest ∨ ruling x.folder t d=some .advance) ∧
      0<tender x t ∧ x.offer.price-tender x t=n ∧ payable x t=b := by
  cases h : ruling x.folder t d with
  | none => simp [priceLeft,evidence,h]
  | some j => cases j <;> simp [priceLeft,evidence,h,effect,and_assoc]

theorem debt {x t d n b} (h : priceLeft x t d=some (n,b)) :
    n+tender x t=x.offer.price ∧ Received (exchange x).second t [paid x] (tender x t) := by
  obtain ⟨a,_,r,p,rfl,_⟩ := (calculation ..).mp h
  have m := ((assent_iff ..).mp a).1
  refine ⟨?_,posted x t _ m rfl p⟩
  have v : tender x t≤x.folder.sale.price := by
    rcases r with k|k
    · exact ((Paper.earnest ..).mp k).2.2.1
    · exact ((Paper.advance ..).mp k).2.2.1
  have w : x.offer.price=x.folder.sale.price := by
    simp only [matched,Bool.and_eq_true,beq_iff_eq] at m;exact m.1.1.1.2
  omega
end Dogma.Earnest.Bargain
