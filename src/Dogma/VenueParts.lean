import Dogma.VenuePrices
import Dogma.PartialDates



set_option autoImplicit false
namespace Dogma.Injury.Price.Market
open Partial (File Row ready linked observed sheet compatible start finish)

def paidPairs (u : Venue.Voice) (f : File) (n : Nat) :=
  let m := f.need
  if 0<n ∧ n<m.quantity ∧ (visible f.seen (sheet f).receipt).isSome=true then
    (atMarket u .quotation .payment .paragraph (start f) f.seen
      {m with quantity:=n} (observed f)).bind fun x =>
    ((atMarket u .quotation .payment .paragraph (finish f) f.seen
      {m with quantity:=m.quantity-n} (observed f)).filter
        fun y => x.1.place==y.1.place).map fun y => (x,y)
  else []
theorem pair (u f n x y) : (x,y) ∈ paidPairs u f n ↔
    0<n ∧ n<f.need.quantity ∧ (visible f.seen (sheet f).receipt).isSome=true ∧
    x ∈ atMarket u .quotation .payment .paragraph (start f) f.seen
      {f.need with quantity:=n} (observed f) ∧
    y ∈ atMarket u .quotation .payment .paragraph (finish f) f.seen
      {f.need with quantity:=f.need.quantity-n} (observed f) ∧
    x.1.place=y.1.place := by
  simp [paidPairs,on,Joint.collect,List.mem_map,List.mem_filter,and_assoc]
  intro _ _ _
  constructor
  · rintro ⟨_,i,_,j,k,rfl,rfl⟩; exact ⟨i,j,k⟩
  rintro ⟨i,j,k⟩; exact ⟨_,i,_,j,k,rfl,rfl⟩

def assessParts (u : Venue.Voice) (f : File) : List Row :=
  if ready f then (List.range f.need.quantity).bind fun n =>
    ((paidPairs u f n).filter (fun z => compatible f z.1.2)).map fun z => (n,z)
  else []
theorem oldParts (f) : assessParts .quote f=Partial.options f := by
  simp only [assessParts,paidPairs,reproduce,start,finish,Partial.options,portions]
theorem chosen (u f n x y) : (n,x,y) ∈ assessParts u f ↔
    ready f=true ∧ (x,y) ∈ paidPairs u f n ∧ compatible f x.2=true := by
  unfold assessParts
  rw [on]
  simp only [Joint.collect,Overdue.Parts.range,List.mem_map,List.mem_filter,Prod.mk.injEq]
  apply and_congr_right;intro _
  constructor
  · rintro ⟨_,_,_,⟨p,k⟩,rfl,rfl⟩
    exact ⟨p,k⟩
  · rintro ⟨p,k⟩
    exact ⟨n,((pair ..).mp p).2.1,_,⟨p,k⟩,rfl,rfl⟩

theorem single (u f n x y) (h : (n,x,y) ∈ assessParts u f) :
    Qualifies (Partial.title f) f.receipt ∧ Venue.Legal u .all false f.town x.1.place ∧
    x.1.place=y.1.place ∧
    ∃ p, x.2=.priced p f.receipt.what.units ∧ n*p=f.receipt.what.units ∧
      ∀ r total, y.2=.priced r total → (f.need.quantity-n)*r=total := by
  obtain ⟨g,z,c⟩ := (chosen ..).mp h
  obtain ⟨_,_,_,q,w,l⟩ := (pair ..).mp z
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := (linked ..).mp g
  rcases x with ⟨b,d⟩
  rcases y with ⟨a,o⟩
  cases d with
  | noQuote | inconsistent => contradiction
  | priced p m =>
    have eq : m=f.receipt.what.units := (beq_iff_eq ..).mp c
    subst m
    have loc := location u .quotation .payment .paragraph (start f) _ _ _ _ _ rfl q
    refine ⟨r,loc,l,p,rfl,((price ..).mp q).2.2.2.2.2,?_⟩
    intro j total k
    change o=.priced j total at k
    rw [k] at w
    exact ((price ..).mp w).2.2.2.2.2


def joint (v : Reading) (a : AfterSuit) (r : Reach) (c : Case) (s : Moment)
    (m : Need) (qs : List Quote) :=
  atMarket (if v=.explanation then .explanation else .quote) v a r c s m qs
theorem quoted (a r c s m qs) : joint .quotation a r c s m qs =
    assess .quotation a r c s m qs := reproduce ..
theorem author (a r c s m qs b z) (p : c.special=none)
    (h : (b,z) ∈ joint .explanation a r c s m qs) :
    Venue.Legal .explanation .all false c.venue b.place :=
  location .explanation .explanation a r c s m qs b z p h
end Dogma.Injury.Price.Market
