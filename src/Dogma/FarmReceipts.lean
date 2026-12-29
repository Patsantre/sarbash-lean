import Dogma.ShareReadings
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Plural.Choice
open Farm (split hand tenant)

abbrev Receipts := List (Item Delivery)
def seen (t : Moment) (ps : Receipts) := Trace.snapshot ps tractor.deal t
def opened (t : Moment) (ps : Receipts) :=
  Trace.ordered (seen t ps) && (seen t ps).all (fun x =>
    (tractor.route 10 20).direct x || (tractor.route 10 21).direct x)

theorem direct_iff (t ps) : opened t ps=true ↔
    Trace.Admissible (seen t ps) ∧ ∀ x ∈ seen t ps,
      Qualifies (tractor.route 10 20) x ∨ Qualifies (tractor.route 10 21) x := by
  simp [opened,Trace.ordered_iff,List.all_eq_true,Dogma.direct_iff]

def shares : Rule → Option Table
  | .equal => allocation tractor .holders none
  | .named ys => allocation tractor .holders (some ys)
  | _ => none

def receipts (t : Moment) (ps : Receipts) (q : Rule) := do
  if opened t ps then
    let xs ← shares q
    let a ← find xs 20
    let b ← find xs 21
    some (settle a (volume (tractor.route 10 20) t (seen t ps)),
          settle b (volume (tractor.route 10 21) t (seen t ps)))
  else none

theorem dividedPrice (q xs) (ok : shares q=some xs) :
    ∃ a b, xs=[(20,a),(21,b)] ∧ a+b=100 := by
  have d : Division tractor .holders xs := by
    cases q with
    | equal => exact ((allocation_iff tractor .holders none xs).mp ok).1
    | named z => exact ((allocation_iff tractor .holders (some z) xs).mp ok).1
    | _ => cases ok
  have keys : xs.map Prod.fst=[20,21] := d.2.1
  have total : sum xs=100 := d.2.2
  match xs with
  | [(i,a),(j,b)] =>
    obtain ⟨rfl,rfl⟩ := (show i=20 ∧ j=21 by simpa using keys)
    exact ⟨a,b,rfl,by simpa [sum] using total⟩
  | [] | [_] | _::_::_::_ => simp at keys

theorem pay_iff (t ps q x y) : receipts t ps q=some (x,y) ↔
    opened t ps=true ∧ ∃ a b, shares q=some [(20,a),(21,b)] ∧ a+b=100 ∧
    (∃ n, Received (tractor.route 10 20) t (seen t ps) n ∧ Balances a n x) ∧
    (∃ n, Received (tractor.route 10 21) t (seen t ps) n ∧ Balances b n y) := by
  simp only [←received_iff,←settle_iff]
  cases k : shares q with
  | none => cases v : opened t ps <;> simp [receipts,v,k]
  | some rows =>
    obtain ⟨a,b,rfl,h⟩ := dividedPrice _ _ k
    cases v : opened t ps <;> simp [receipts,v,k,find,h]
    exact ⟨fun g => ⟨a,b,⟨rfl,rfl⟩,h,g⟩,fun ⟨_,_,⟨rfl,rfl⟩,_,g⟩ => g⟩

theorem both (t ps q x y) (h : receipts t ps q=some (x,y)) :
    x.credited+x.openAmount+y.credited+y.openAmount=100 ∧
    x.credited+x.extra=volume (tractor.route 10 20) t (seen t ps) ∧
    y.credited+y.extra=volume (tractor.route 10 21) t (seen t ps) := by
  obtain ⟨_,a,b,_,p,⟨_,k,u,l,_⟩,⟨_,m,v,n,_⟩⟩ := (pay_iff ..).mp h
  rw [(received_iff ..).mpr k,(received_iff ..).mpr m]
  exact ⟨by omega,l,n⟩

def showPayments (t ps d) :=
  (rules .externalBasis tractor .holders d).map (receipts t ps)
def openShares (d) :=
  (display .externalBasis tractor .holders 21 d).map fun x => x.2.bind Ratio.integer
def switch := {split .law with contents:=[(21,70),(20,30)]}

theorem names :
    openShares (.known switch)=[some 70] ∧ openShares (.known (split .law))=[some 70] ∧
    openShares (.known {switch with established:=false})=[some 50] ∧
    openShares (.disputed switch)=[some 50,some 70] ∧
    openShares .openText=[none] ∧ openShares .noException=[some 50] ∧
    openShares (.known (split .proceeds))=[some 50] ∧
    openShares (.known {switch with contents:=[(20,50),(20,50)]})=[none] ∧
    openShares (.known {switch with contents:=[(21,100)]})=[none] ∧
    openShares (.known {switch with contents:=[(20,30),(24,70)]})=[none] ∧
    openShares (.known {switch with contents:=[(20,30),(21,80)]})=[none] ∧
    display .externalBasis house .payers 11
      (.known {tenant .regulation with contents:=[(11,30),(10,70)]})=
        [(.named [(10,70),(11,30)],some ⟨30,1⟩)] ∧
    display .externalBasis {tractor with face:=1} .holders 21 .noException=
      [(.equal,some ⟨1,2⟩)] ∧ (Ratio.mk 1 2).integer=none := by decide

def father (n : Nat) : Item Delivery :=
  ⟨9,17,⟨5,4⟩,⟨7,10,20,.money 1,n⟩⟩

theorem successive :
    showPayments ⟨5,3⟩ [hand 50,father 50] .noException=[some (⟨0,50,0⟩,⟨50,0,0⟩)] ∧
    showPayments ⟨5,4⟩ [hand 50,father 50] .noException=[some (⟨50,0,0⟩,⟨50,0,0⟩)] ∧
    showPayments ⟨5,4⟩ [hand 70,father 30] (.disputed switch)=
      [some (⟨30,20,0⟩,⟨50,0,20⟩),some (⟨30,0,0⟩,⟨70,0,0⟩)] ∧
    showPayments ⟨5,4⟩ [hand 70,father 30] (.known (split .proceeds))=
      [some (⟨30,20,0⟩,⟨50,0,20⟩)] ∧
    showPayments ⟨5,4⟩ [hand 50,{father 50 with uid:=8}] .noException=[none] ∧
    showPayments ⟨5,4⟩ [{hand 50 with time:=⟨5,4⟩},father 50] .noException=[none] := by decide
end Dogma.Plural.Choice
