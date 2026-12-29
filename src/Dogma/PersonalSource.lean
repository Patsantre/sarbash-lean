import Dogma.PersonalBond
import Dogma.Sale
import Dogma.CompetingCreditors
set_option autoImplicit false
namespace Dogma.Personal
open Obligations.Surety (Scope Formation Terms)

structure PublicOrder where
  buyer : Person
  supplier : Person
  authority : Person
  publicUse : Bool

  purchase : Sale.Terms
  benefit : Evidence
  deriving Repr, DecidableEq

def PublicOrder.secures (o : PublicOrder) (b : Bond) : Option Person :=
  let s := o.purchase
  if o.publicUse && distinct o.buyer o.supplier o.authority &&
     s.buyer == o.buyer && s.seller == o.supplier && s.priceKey != s.articleKey &&
     decide (0 < s.price) && b == Sale.fee s then some o.authority else none

theorem price (o : PublicOrder) (b : Bond) (p : Person) :
    o.secures b=some p ↔ o.publicUse=true ∧ distinct o.buyer o.supplier o.authority=true ∧
      o.purchase.buyer=o.buyer ∧ o.purchase.seller=o.supplier ∧
      o.purchase.priceKey ≠ o.purchase.articleKey ∧ 0 < o.purchase.price ∧
      b=Sale.fee o.purchase ∧ p=o.authority := by
  simp [PublicOrder.secures,and_assoc,eq_comm (a:=p)]

theorem payment (o : PublicOrder) (b : Bond) (p : Person) (ok : o.secures b = some p) :
    b.deal = o.purchase.deal ∧ b.key = o.purchase.priceKey ∧ b.source = o.purchase.origin ∧
    b.basis = .agreement ∧ b.debtor = o.buyer ∧ b.creditor = o.supplier ∧
    b.conduct = .doAct ∧ b.object = .money o.purchase.currency ∧
    b.units = o.purchase.price ∧ 0 < b.units ∧ b ≠ Sale.transfer o.purchase := by
  obtain ⟨_,_,u,v,k,n,rfl,_⟩ := (price ..).mp ok
  simp [Sale.fee,Sale.transfer,u,v,k,n]

theorem benefitIrrelevant (o : PublicOrder) (b : Bond) (e : Evidence) :
    PublicOrder.secures {o with benefit:=e} b = o.secures b := rfl

def terms {α : Type} (f : Formation) (special : Option α) (usual : α) : α :=
  if f=.byLaw true then special.getD usual else usual
theorem priority {α : Type} (v w : α) (s : Option α) (f : Formation) :
    terms (.byLaw true) (some v) w=v ∧ terms f (none : Option α) w=w ∧
    (contract f=true → terms f s w=w) := by
  simp [terms];intro paid
  cases f <;> simp [contract] at *

def enough (k p trigger : Option Key) := k.isSome && p.isSome && trigger.isSome
theorem elements (k p t : Option Key) :
    enough k p t=true ↔ ∃ a b c, k=some a ∧ p=some b ∧ t=some c := by
  cases k <;> cases p <;> cases t <;> simp [enough]

structure File where
  debt : Bond
  born : Dogma.Moment
  defaultAt : Option Dogma.Moment
  deriving Repr, DecidableEq
inductive Descriptor where
  | name (kind : Object)
  | event (id : Key)
  | document (deal : Deal)
  | keys (ks : List Key)
  | series (existing future : Bool)
  deriving Repr, DecidableEq

def refers (d : Descriptor) (b : Bond) :=
  match d with
  | .name obj => b.object == obj
  | .event k => b.source==k
  | .document k => b.deal==k && b.basis==Ground.agreement
  | .keys ks => ks.contains b.key
  | .series _ _ => true
def related (i : Instrument) (d : Descriptor) (b : Bond) :=
  b.debtor==i.debtor && b.creditor==i.creditor && refers d b
def candidates (i : Instrument) (d : Descriptor) (bs : List Bond) := bs.filter (related i d)
def individual (i : Instrument) (d : Descriptor) (bs : List Bond) :=
  match candidates i d bs with | [b] => some b | _ => none

theorem unique (i : Instrument) (d : Descriptor) (bs : List Bond) (b : Bond) :
    individual i d bs=some b ↔ candidates i d bs=[b] := by
  unfold individual
  cases candidates i d bs with
  | nil => simp
  | cons h t => cases t <;> simp

def agreed (i : Instrument) (d : Descriptor) (bs : List Bond) (known : List Deal) : Bool :=
  match d with
  | .document id => decide (id ∈ known)
  | .series ex fut => (ex || fut) && i.business && i.totalPaymentLimit.isSome
  | .keys ks => !ks.isEmpty
  | _ => (individual i d bs).isSome

def included (i : Instrument) (d : Descriptor) (bs : List Bond) (known : List Deal)
    (sign : Dogma.Moment) (f : File) :=
  agreed i d bs known && related i d f.debt &&
    match d with
    | .series ex fut => if f.born.through sign then ex else fut
    | .name _ | .event _ => individual i d bs==some f.debt
    | _ => true

theorem linked (i : Instrument) (b : File) (bs : List Bond) (known : List Deal) (a : Dogma.Moment)
    (n : Deal) : included i (.document n) bs known a b=true ↔
    n ∈ known ∧ b.debt.debtor=i.debtor ∧ b.debt.creditor=i.creditor ∧
      b.debt.deal=n ∧ b.debt.basis=.agreement := by
  simp [included,agreed,related,refers,Bool.and_eq_true,and_assoc]

theorem portfolio (i : Instrument) (b : File) (bs : List Bond) (known : List Deal) (a : Dogma.Moment)
    (ex fut : Bool) : included i (.series ex fut) bs known a b=true ↔
    i.business=true ∧ (∃ n, i.totalPaymentLimit=some n) ∧ b.debt.debtor=i.debtor ∧
      b.debt.creditor=i.creditor ∧ ((b.born.through a=true ∧ ex=true) ∨ (b.born.through a=false ∧ fut=true)) := by
  cases h : b.born.through a <;> cases ex <;> cases fut <;> cases k : i.totalPaymentLimit <;>
    simp [included,agreed,related,refers,h,k,and_assoc]

def now (selected : Bool) (a t : Dogma.Moment) (f : File) : Bool :=
  selected && a.through t && (match f.defaultAt with
    | some u => f.born.through u && u.through t | none => false)
theorem available (s : Bool) (a t : Dogma.Moment) (f : File) :
    now s a t f=true ↔ s=true ∧ a.through t=true ∧
      ∃ u, f.defaultAt=some u ∧ f.born.through u=true ∧ u.through t=true := by
  cases h : f.defaultAt <;> simp [now,h,and_assoc]

def plan (cap x y : Nat) :=
  let n := min cap (x+y)
  ((throughZero (min x n)).filter (fun a => decide (n-a ≤ y))).map (fun a => (a,n-a))

theorem plan_iff (cap x y a b : Nat) :
    (a,b) ∈ plan cap x y ↔ a ≤ x ∧ b ≤ y ∧ a+b=min cap (x+y) := by
  simp only [plan,List.mem_map,List.mem_filter,throughZero_iff,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨u,⟨hu,he⟩,rfl,rfl⟩;omega
  · intro h; exact ⟨a,⟨by omega,by omega⟩,rfl,by omega⟩
theorem always (cap x y : Nat) :
    ∃ a b, (a,b) ∈ plan cap x y := by
  refine ⟨min cap x,min cap (x+y)-min cap x,?_⟩
  rw [plan_iff];omega

def bank : Instrument :=
  {id:=100,debtor:=0,creditor:=1,surety:=2,formation:=.writtenAgreement,effectiveFrom:=1,
   scope:=.allExistingAndFuture,business:=true,totalPaymentLimit:=some 100}
def loan (k n : Nat) : Bond := ⟨k,11,k+20,.agreement,0,1,.doAct,.money 1,n⟩
def old : File := ⟨loan 7 70,⟨0,1⟩,some ⟨3,2⟩⟩
def fresh : File := ⟨loan 8 80,⟨3,1⟩,some ⟨3,3⟩⟩
def harm : Bond := {loan 8 30 with basis:=.injury,source:=25}
def a : Dogma.Moment := ⟨1,1⟩

theorem contrasts :
    individual bank (.name (.money 1)) [old.debt,fresh.debt]=none ∧
    individual bank (.event 25) [old.debt,harm]=some harm ∧
    included {bank with business:=false} (.document 11) [] [11] a fresh=true ∧
    included bank (.document 11) [] [11] a old=true ∧
    included bank (.document 11) [] [11] a ⟨harm,a,none⟩=false ∧
    included bank (.keys [7]) [] [] a fresh=false ∧
    included bank (.series false true) [] [] a old=false ∧
    included bank (.series false true) [] [] a fresh=true ∧
    now true a ⟨3,2⟩ fresh=false ∧ now true a ⟨3,3⟩ fresh=true ∧
    (30,70) ∈ plan 100 80 70 ∧ (80,20) ∈ plan 100 80 70 ∧ (80,70) ∉ plan 100 80 70 := by decide

def goods : Sale.Terms := ⟨11,71,⟨0,1⟩,1,0,9,1,70,6,7⟩
def purchase : PublicOrder := ⟨0,1,2,true,goods,.unknown⟩

def goodsPrice : Bond := Sale.fee goods

theorem exactPrice :
    purchase.secures {goodsPrice with conduct:=.abstain}=none ∧
    purchase.secures {goodsPrice with basis:=.injury}=none ∧
    purchase.secures {goodsPrice with deal:=18}=none ∧
    purchase.secures {goodsPrice with source:=28}=none ∧
    purchase.secures {goodsPrice with units:=71}=none ∧
    purchase.secures {goodsPrice with object:=.money 2}=none ∧
    purchase.secures {goodsPrice with debtor:=1,creditor:=0}=none ∧
    purchase.secures (Sale.transfer goods)=none ∧
    PublicOrder.secures {purchase with publicUse:=false} goodsPrice=none ∧
    PublicOrder.secures {purchase with purchase:={goods with articleKey:=7}} goodsPrice=none ∧
    PublicOrder.secures {purchase with purchase:={goods with price:=0}} {goodsPrice with units:=0}=none := by decide

theorem statutory :
    purchase.secures (Sale.fee goods)=some 2 ∧
    purchase.secures old.debt=none ∧
    (PublicOrder.mk 0 1 0 true goods .yes).secures goodsPrice=none ∧
    (PublicOrder.mk 0 1 2 true goods .yes).secures fresh.debt=none ∧
    extra bank ⟨1,0,5,none⟩=[0,5] ∧ extra bank ⟨1,0,5,some 2⟩=[5] ∧
    extra bank ⟨1,0,5,some 1⟩=[0] := by decide
end Dogma.Personal
