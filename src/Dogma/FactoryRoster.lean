import Dogma.FactoryPrice
set_option autoImplicit false
set_option maxRecDepth 12000
namespace Dogma.Cession.Prospect.Factory
private theorem filtered {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs++ys).filter p=xs.filter p++ys.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,List.filter_cons,ih]

theorem later (p a d xs ys x r v cut seen ok complete date) (u : whenAt a (bill x) x.time=some date)
    (late : ∀ y ∈ ys, date.earlier y.time=true) :
    acquireIn p a d (xs++ys) x r v cut seen ok complete =
    acquireIn p a d xs x r v cut seen ok complete := by
  have f : byDate ys date=[] := by
    apply List.filter_eq_nil.mpr
    intro e mem q
    have h := late e mem
    simp only [Moment.through_iff] at q
    simp only [Moment.before_iff] at h
    omega
  have k : x ∉ ys := by
    intro e
    have h := (never_early _ _ _ _ u).2
    have z : x ∈ byDate ys date := List.mem_filter.mpr ⟨e,h⟩
    rw [f] at z; cases z
  have atDate : byDate (xs++ys) date=byDate xs date := by
    simp [byDate,filtered,show ys.filter (fun e => e.time.through date)=[] from f]
  have q : ∀ y ∈ basket a p ys, date.earlier y.born=true := by
    intro y w
    obtain ⟨e,j,rfl⟩ := List.mem_map.mp w
    exact late e ((List.mem_filter ..).mp j).1
  have bs : basket a p (xs++ys)=basket a p xs++basket a p ys := by
    simp [basket,filtered]
  have fin : stock (basket a p ys) date=[] := by
    apply List.filter_eq_nil.mpr
    intro y w ahead
    have h := q y w
    simp only [Moment.through_iff] at ahead
    simp only [Moment.before_iff] at h
    omega
  have stop : stock (basket a p (xs++ys)) date=stock (basket a p xs) date := by
    rw [bs]
    unfold stock at *
    simp [filtered,fin]
  have check : sameCurrency a p d r (xs++ys) date x=sameCurrency a p d r xs date x := by
    simp [sameCurrency,stop]
  have same := noFuture a (describe d r) (sphere (bill x) (basket a p xs) v) (sphere (bill x) (basket a p ys) v)
    (bill x) v cut seen date ok complete u (fun y m => q y (among _ _ _ _ m))
  simp [acquireIn,u,Joint.append,k,atDate,check,bs,combined,same]

theorem chain (p a d xs x r v cut seen ok complete z)
    (h : acquireIn p a d xs x r v cut seen ok complete=some z) :
    z.atStart=⟨x.what.seller,x.time⟩ ∧ z.acquired.party=a.buyer ∧
    z.atStart.date.through z.acquired.date=true ∧ z.acquired.date.through cut=true ∧
    cut.through seen=true ∧ z.part.prior.b.units=0 ∧
    z.part.acquired.b.source=x.uid ∧ z.part.acquired.b.key=x.what.claim ∧
    z.part.acquired.b.deal=x.deal ∧ z.part.acquired.b.creditor=a.buyer ∧
    z.part.acquired.b.debtor=x.what.client ∧ z.part.acquired.b.basis=.agreement ∧
    z.part.acquired.b.object=.money x.what.currency ∧ z.part.acquired.b.units=x.what.price ∧
    z.part.acquired.terms.due=x.what.due := by
  obtain ⟨_,_,u,b,_,_,_,date,s,⟨_,_,_,w,_⟩,c,k,g⟩ := (acquisitionIn ..).mp h
  obtain ⟨⟨_,_,_,_,payee,_⟩,_⟩ := (constraints ..).mp w
  obtain ⟨_,t,_,_,_,_,_,_,l,y,_⟩ := c
  have eq : x.what.seller=a.seller := payee.symm.trans s
  rw [k,g,l,y]
  exact ⟨by rw [eq],rfl,(never_early _ _ _ _ b).2,t,date,by simp [count,shift,bill],
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [count,shift,bill],rfl⟩

namespace Tests
open Prospect.Trials
def chose (ds : Description) (r : Price) (ys : List Contract) :=
  (acquire now ds (car 100::ys) (car 100) r .one ⟨20,0⟩ ⟨20,0⟩ true true).isSome
def price := Price.range 100 100
def previous := {other with time:=⟨0,0⟩}
def whereAt (p x xs) :=
  (acquireIn p now group xs x (.estimate 100) .one ⟨20,0⟩ ⟨20,0⟩ true true).map (·.acquired)
theorem windows :
    chose sellerOnly (.estimate 100) []=false ∧
    chose sellerOnly price [other]=true ∧
    chose {sellerOnly with quantity:=some 100} price [other]=true ∧
    chose {sellerOnly with quantity:=some 99} price [other]=false ∧
    chose sellerOnly (.range 99 100) [other]=true ∧
    chose sellerOnly (.range 99 101) [other]=false ∧
    chose sellerOnly price [{other with what:={other.what with price:=100}}]=false ∧
    chose sellerOnly price [{other with what:={other.what with currency:=2}}]=false ∧
    chose group price [{other with what:={other.what with currency:=2}}]=true ∧
    chose group price [car 101]=false ∧
    chose group price [{other with uid:=21}]=false ∧
    chose group price [{other with deal:=17}]=false ∧
    chose group price [{other with what:={other.what with claim:=7}}]=true ∧
    chose group price [{car 101 with time:=⟨10,1⟩}]=true := by
  repeat' first | apply And.intro | rfl
theorem periods :
    let xs := [previous,car 100]
    whereAt .future (car 100) xs=some ⟨6,⟨10,0⟩⟩ ∧
    whereAt .existing (car 100) xs=none ∧ whereAt .both (car 100) xs=none ∧
    whereAt .future previous xs=none ∧ whereAt .existing previous xs=some ⟨6,⟨1,0⟩⟩ ∧
    whereAt .both previous xs=some ⟨6,⟨1,0⟩⟩ ∧
    chose group (.estimate 100) [{other with time:=⟨1,0⟩}]=true ∧
    chose group (.estimate 100) [{other with time:=⟨1,1⟩}]=false := by
  intro xs; repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Prospect.Factory
