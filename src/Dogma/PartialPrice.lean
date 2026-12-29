import Dogma.PriceQuotes
import Dogma.InstalmentDays


set_option autoImplicit false
namespace Dogma.Injury.Price.Partial
structure Identification where
  initial : Bond
  harm : Key
  lost : Moment
  need : Need
  receipt : Item Delivery
  deriving DecidableEq, Repr

structure File where
  town : Venue.Case
  harm : Key
  lost : Moment
  need : Need
  receipt : Item Delivery
  voluntary : Bool
  filed : Moment
  decision : Option Moment
  grounds : Bool
  seen : Moment
  quotes : List Quote
  link : Identification

def title (f : File) :=
  let b := f.town.claim
  Bond.mk f.harm b.deal b.key (.derived b.key) b.debtor b.creditor .doAct
    (.money f.need.currency) f.receipt.what.units
def sheet (f : File) : Case :=
  ⟨f.town,none,some f.receipt.time,some f.filed,f.decision,f.grounds,none⟩
def ready (f : File) :=
  f.town.claim.debtor != f.town.claim.creditor && f.harm != f.town.claim.key &&
  f.town.born.through f.lost && f.lost.through f.receipt.time &&
  f.receipt.time.earlier f.filed && f.filed.through f.seen &&
  f.link==⟨f.town.claim,f.harm,f.lost,f.need,f.receipt⟩ && f.voluntary &&
  (title f).direct f.receipt

theorem linked (f) : ready f=true ↔
    f.town.claim.debtor≠f.town.claim.creditor ∧ f.harm≠f.town.claim.key ∧
    f.town.born.through f.lost=true ∧ f.lost.through f.receipt.time=true ∧
    f.receipt.time.earlier f.filed=true ∧ f.filed.through f.seen=true ∧
    f.link=⟨f.town.claim,f.harm,f.lost,f.need,f.receipt⟩ ∧ f.voluntary=true ∧
    Qualifies (title f) f.receipt := by
  simp [ready,direct_iff,and_assoc]

def observed (f : File) := f.quotes.filter (fun q => decide (q.day≤q.known.day))
def compatible (f : File) (r : Result) :=
  match r with
  | .priced _ n => n==f.receipt.what.units
  | _ => false

abbrev Row := Nat × (Basis × Result) × (Basis × Result)
def options (f : File) : List Row :=
  if ready f then (List.range f.need.quantity).bind fun n =>
    ((portions .payment .paragraph (sheet f) f.seen f.need (observed f) n).filter
       (fun z => compatible f z.1.2)).map fun z => (n,z)
  else []

theorem collected (f n x y) : (n,x,y) ∈ options f ↔
    ready f=true ∧ (x,y) ∈ portions .payment .paragraph (sheet f) f.seen f.need (observed f) n ∧
    compatible f x.2=true := by
  unfold options
  rw [on]
  simp only [Joint.collect,Overdue.Parts.range,List.mem_map,List.mem_filter,Prod.mk.injEq]
  apply and_congr_right;intro _
  constructor
  · rintro ⟨_,_,_,⟨p,k⟩,rfl,rfl⟩
    exact ⟨p,k⟩
  · rintro ⟨p,k⟩
    exact ⟨n,((split_at ..).mp p).2.1,_,⟨p,k⟩,rfl,rfl⟩

theorem original (f n x y) (h : (n,x,y) ∈ options f) :
    f.link.initial=f.town.claim ∧ f.link.harm=f.harm ∧ f.link.lost=f.lost ∧
    f.link.need=f.need ∧ f.link.receipt=f.receipt := by
  obtain ⟨_,_,_,_,_,_,t,_⟩ := (linked ..).mp ((collected ..).mp h).1
  rw [t]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sum (f n x y) (e : (n,x,y) ∈ options f) :
    0<n ∧ n<f.need.quantity ∧ x.1.place=y.1.place ∧
    ∃ p, x.2=.priced p f.receipt.what.units ∧ 0<p ∧ n*p=f.receipt.what.units ∧
    ∀ r total, y.2=.priced r total → (f.need.quantity-n)*r=total := by
  obtain ⟨h,z,c⟩ := (collected ..).mp e
  obtain ⟨g,l,_,q,w,u⟩ := (split_at ..).mp z
  have pos := ((linked ..).mp h).2.2.2.2.2.2.2.2.2.2.2
  rcases x with ⟨b,d⟩
  rcases y with ⟨a,o⟩
  cases d with
  | noQuote | inconsistent => contradiction
  | priced p m =>
    have eq : m=f.receipt.what.units := (beq_iff_eq ..).mp c
    subst m
    obtain ⟨_,_,_,_,_,pay⟩ := (priced ..).mp q
    have v : 0<p := by
      by_cases e : p=0
      · simp [e] at pay;omega
      omega
    refine ⟨g,l,u,p,rfl,v,pay,?_⟩
    intro r total a
    change o=.priced r total at a
    rw [a] at w
    exact ((priced ..).mp w).2.2.2.2.2
end Dogma.Injury.Price.Partial
