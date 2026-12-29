import Dogma.FutureSphere
set_option autoImplicit false
namespace Dogma.Cession.Prospect.Factory



def forSale (d : Description) (currency : Key) :=
  {d with ground:=some .agreement,conduct:=some .doAct,object:=some (.money currency)}

theorem saleOnly (a d currency xs x v cut seen ok complete z)
    (h : snapshot a (forSale d currency) xs x v cut seen ok complete=some z) :
    x.right.b.basis=.agreement ∧ x.right.b.creditor≠x.right.b.debtor ∧
    0<x.right.b.units ∧ x.right.b.conduct=.doAct ∧ x.right.b.creditor=a.seller ∧
    x.right.b.object=.money currency := by
  obtain ⟨_,_,_,_,s,⟨_,_,_,w,_⟩,_⟩ := (snapshot_iff ..).mp h
  obtain ⟨act,g,diff,n,p,_,_,obj,_⟩ := w
  have ag : x.right.b.basis=.agreement := by simpa [forSale,eq_comm] using g
  have pos : x.right.b.conduct=.doAct := by simpa [forSale,eq_comm] using act
  exact ⟨ag,diff,n,pos,p.symm.trans s,by simpa [forSale,eq_comm] using obj⟩



structure Terms where
  claim : Key
  series : Key
  seller : Person
  client : Person
  currency : Key
  price : Nat
  due : Moment
  deriving DecidableEq, Repr
abbrev Contract := Item Terms

def bill (e : Contract) : Sale :=
  let t := e.what
  let b : Bond :=
    ⟨t.claim,e.deal,e.uid,.agreement,t.client,t.seller,.doAct,.money t.currency,t.price⟩
  ⟨⟨b,.ordinary,⟨t.due,none,none⟩⟩,e.time,t.series⟩

inductive Price where
  | estimate (n : Nat)
  | range (lo hi : Nat)
  deriving DecidableEq, Repr

def applies : Price → Nat → Bool
  | .estimate _,_ => true
  | .range lo hi,n => decide (lo≤n ∧ n≤hi)

def inList (r : Price) (xs : List Contract) :=
  (xs.filter (fun e => applies r e.what.price)).map bill

theorem roster (r xs x) : x ∈ inList r xs ↔
    ∃ e ∈ xs, applies r e.what.price=true ∧ bill e=x := by
  simp [inList,List.mem_map,List.mem_filter,and_assoc]



def describe (d : Description) : Price → Description
  | .estimate _ => d
  | .range lo hi =>
      if lo=hi ∧ (d.quantity=none ∨ d.quantity=some lo) then {d with quantity:=some lo}
      else {d with bands:=(lo,hi)::d.bands}

theorem constraints (d r x) : Within (describe d r) x ↔
    Within d x ∧ applies r x.right.b.units=true := by
  cases r with
  | estimate => simp [describe,applies]
  | range lo hi =>
    simp only [describe]
    split
    · next k =>
      have eq : lo≤x.right.b.units ∧ x.right.b.units≤hi ↔ lo=x.right.b.units := by omega
      obtain ⟨_,h⟩ := k
      simp only [Within,applies,decide_eq_true_eq,eq]
      constructor
      · rintro ⟨a,b,c,n,e,f,g,i,quantity,z⟩
        have q : lo=x.right.b.units := by simpa using quantity
        rw [q] at h
        exact ⟨⟨a,b,c,n,e,f,g,i,h,z⟩,q⟩
      rintro ⟨⟨a,b,c,n,e,f,g,i,_,z⟩,q⟩
      exact ⟨a,b,c,n,e,f,g,i,Or.inr (congrArg some q),z⟩
    simp only [Within,List.forall_mem_cons,applies,decide_eq_true_eq]
    constructor
    · rintro ⟨a,b,c,n,e,f,g,i,j,k,l,⟨bound,h⟩,z⟩
      exact ⟨⟨a,b,c,n,e,f,g,i,j,k,l,h,z⟩,bound⟩
    rintro ⟨⟨a,b,c,n,e,f,g,i,j,k,l,h,z⟩,bound⟩
    exact ⟨a,b,c,n,e,f,g,i,j,k,l,⟨bound,h⟩,z⟩

inductive Period where | future | existing | both deriving DecidableEq, Repr
def included (a : Agreement) (x : Contract) : Period → Bool
  | .future => a.agreed.earlier x.time
  | .existing => x.time.through a.agreed
  | .both => true

theorem separated (a x) : included a x .future=true ↔ included a x .existing=false := by
  rw [← Bool.not_eq_true]
  simp only [included,Moment.through_iff,Moment.before_iff]
  omega

def byDate (xs : List Contract) (t : Moment) := xs.filter (fun e => e.time.through t)



def clean (xs : List Contract) :=
  Many.distinct (xs.map Item.uid) && Many.distinct (xs.map Item.deal)

def Correct (xs : List Contract) :=
  Many.Distinct (xs.map Item.uid) ∧ Many.Distinct (xs.map Item.deal)
theorem clean_iff (xs) : clean xs=true ↔ Correct xs := by
  simp [clean,Correct,Many.distinct_iff,and_assoc]

def basket (a : Agreement) (p : Period) (xs : List Contract) :=
  (xs.filter (fun e => included a e p)).map bill

def byPrice (w : Description) := w.quantity.isSome || !w.bands.isEmpty
def sameCurrency (a : Agreement) (p : Period) (d : Description) (r : Price)
    (xs : List Contract) (t : Moment) (x : Contract) :=
  let w := describe d r
  !byPrice w || (stock (basket a p xs) t).all (fun y =>
    !covers {d with quantity:=none,bands:=[]} y || y.right.b.object==Object.money x.what.currency)

def Comparable (a : Agreement) (p : Period) (d : Description) (r : Price)
    (xs : List Contract) (t : Moment) (x : Contract) :=
  byPrice (describe d r)=true → ∀ y ∈ stock (basket a p xs) t,
    Within {d with quantity:=none,bands:=[]} y → y.right.b.object=.money x.what.currency

theorem currency_iff (a p d r xs t x) :
    sameCurrency a p d r xs t x=true ↔ Comparable a p d r xs t x := by
  have imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [sameCurrency,Comparable,imp,List.all_eq_true,covers_iff,beq_iff_eq]

def acquireIn (p : Period) (a : Agreement) (d : Description) (xs : List Contract) (x : Contract)
    (r : Price) (v : Choice) (cut seen : Moment) (ok complete : Bool) : Option Outcome := do
  let u ← whenAt a (bill x) x.time
  if decide (x ∈ xs) && included a x p && clean (byDate xs u) && sameCurrency a p d r xs u x then
    snapshot a (describe d r) (sphere (bill x) (basket a p xs) v) (bill x) v cut seen ok complete
  else none

def acquire := acquireIn .future

theorem acquisitionIn (p a d xs x r v cut seen ok complete z) :
    acquireIn p a d xs x r v cut seen ok complete=some z ↔
      x ∈ xs ∧ included a x p=true ∧
      ∃ u, whenAt a (bill x) x.time=some u ∧ Correct (byDate xs u) ∧ Comparable a p d r xs u x ∧
        complete=true ∧ cut.through seen=true ∧ d.seller=a.seller ∧
        Selected (describe d r) (stock (sphere (bill x) (basket a p xs) v) u) (bill x) v u seen ∧
        Change (bill x).right (shift a (bill x) u) cut ok z.part ∧
        z.atStart=⟨a.seller,x.time⟩ ∧ z.acquired=⟨a.buyer,u⟩ := by
  have same : (bill x).born=x.time := rfl
  have seller : (describe d r).seller=d.seller := by
    cases r <;> simp [describe]; split <;> rfl
  have condition (b : Bool) (o : Option Outcome) :
      (if b then o else none)=some z ↔ b=true ∧ o=some z := by cases b <;> simp
  simp only [acquireIn,bind,Option.bind_eq_some,condition,Bool.and_eq_true,
    decide_eq_true_eq,clean_iff,currency_iff,snapshot_iff,same,seller]
  constructor
  · rintro ⟨u,k,⟨⟨⟨xmem,inTime⟩,good⟩,unit⟩,s,h,c⟩
    cases Option.some.inj (k.symm.trans h)
    exact ⟨xmem,inTime,u,k,good,unit,c⟩
  rintro ⟨xmem,inTime,u,k,good,unit,c⟩
  exact ⟨u,k,⟨⟨⟨xmem,inTime⟩,good⟩,unit⟩,u,k,c⟩

theorem acquisition (a d xs x r v cut seen ok complete z) :
    acquire a d xs x r v cut seen ok complete=some z ↔
      x ∈ xs ∧ a.agreed.earlier x.time=true ∧
      ∃ u, whenAt a (bill x) x.time=some u ∧ Correct (byDate xs u) ∧ Comparable a .future d r xs u x ∧
        complete=true ∧ cut.through seen=true ∧ d.seller=a.seller ∧
        Selected (describe d r) (stock (sphere (bill x) (basket a .future xs) v) u) (bill x) v u seen ∧
        Change (bill x).right (shift a (bill x) u) cut ok z.part ∧
        z.atStart=⟨a.seller,x.time⟩ ∧ z.acquired=⟨a.buyer,u⟩ := acquisitionIn ..

theorem payable (a d xs x r v cut seen ok complete z)
    (h : acquire a d xs x r v cut seen ok complete=some z) :
    x.what.seller=a.seller ∧ x.what.client≠x.what.seller ∧ 0<x.what.price ∧
      (bill x).right.b.source=x.uid ∧ (bill x).right.b.deal=x.deal ∧
      (bill x).right.b.object=.money x.what.currency ∧ (bill x).right.b.units=x.what.price := by
  obtain ⟨_,_,_,_,_,_,_,_,s,⟨_,_,_,w,_⟩,_⟩ := (acquisition ..).mp h
  obtain ⟨⟨_,_,ne,n,seller,_⟩,_⟩ := (constraints ..).mp w
  exact ⟨seller.symm.trans s,Ne.symm ne,n,rfl,rfl,rfl,rfl⟩

theorem agreedPrice (p a d xs x r v cut seen ok complete z)
    (h : acquireIn p a d xs x r v cut seen ok complete=some z) :
    x ∈ xs ∧ applies r x.what.price=true ∧ bill x ∈ inList r xs := by
  obtain ⟨g,_,_,_,_,_,_,_,_,⟨_,_,_,w,_⟩,_⟩ := (acquisitionIn ..).mp h
  have k := ((constraints ..).mp w).2
  exact ⟨g,k,(roster ..).mpr ⟨x,g,k,rfl⟩⟩

theorem singleton (p a d xs x n v cut seen ok complete) (h : d.quantity=none) :
    acquireIn p a d xs x (.range n n) v cut seen ok complete =
    acquireIn p a {d with quantity:=some n} xs x (.estimate n) v cut seen ok complete := by
  simp [acquireIn,describe,h,sameCurrency]

theorem forecast (a d xs x n m v cut seen ok complete) :
    acquire a d xs x (.estimate n) v cut seen ok complete =
    acquire a d xs x (.estimate m) v cut seen ok complete := rfl

theorem range (lo hi n) : applies (.range lo hi) n=true ↔ lo≤n ∧ n≤hi := by
  simp [applies]

namespace Tests
open Prospect.Trials
def car (n : Nat) : Contract := ⟨21,17,⟨10,0⟩,⟨7,94,3,2,1,n,⟨20,1⟩⟩⟩
def other : Contract := ⟨23,18,⟨10,0⟩,⟨17,94,3,24,1,101,⟨20,1⟩⟩⟩
def testOne (x : Sale) := (snapshot now (forSale {group with object:=none} 1) [x] x .one ⟨20,0⟩ ⟨20,0⟩ true true).isSome
def result (n : Nat) (v := Choice.one) (rs : List Contract := []) (p := Price.range 99 101) :=
  (acquire now group (car n::rs) (car n) p v ⟨20,0⟩ ⟨20,0⟩ true true).isSome

theorem differentSource :
    bill (car 100)=first ∧ testOne first=true ∧
    testOne {first with right:={first.right with b:={first.right.b with basis:=.injury}}}=false ∧
    testOne {first with right:={first.right with b:={first.right.b with basis:=.restitution}}}=false ∧
    testOne {first with right:={first.right with b:={first.right.b with debtor:=3}}}=false ∧
    testOne {first with right:={first.right with b:={first.right.b with conduct:=.abstain}}}=false ∧
    testOne {first with right:={first.right with b:={first.right.b with object:=.work 15}}}=false ∧
    testOne {first with right:={first.right with b:={first.right.b with object:=.money 2}}}=false ∧
    testOne (bill (car 0))=false := by
  repeat' first | apply And.intro | rfl

theorem scope :
    ([98,99,100,101,102].map fun n => result n)=[false,true,true,true,false] ∧
    result 102 .one [] (.estimate 100)=true ∧
    result 100 .one [other]=false ∧ result 100 .each [other]=true ∧
    result 100 .one [other] (.range 99 100)=true ∧
    result 100 .one [{other with time:=⟨10,1⟩}]=true ∧
    result 100 .one [car 100]=false := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Prospect.Factory
