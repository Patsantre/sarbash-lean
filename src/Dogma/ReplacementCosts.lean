import Dogma.Replacement
set_option autoImplicit false
namespace Dogma.Redress.Replacement



inductive Link where | together | earlier | unknown deriving Repr, DecidableEq
def pool (x y r : Nat) := x+y-r
def separate (x y r : Nat) := x-r+y
def bills (v : Link) (x y r : Nat) :=
  let a := pool x y r
  let b := separate x y r
  if v==.together || a==b then [a] else if v==.earlier then [b] else [a,b]

theorem gap (x y r : Nat) : separate x y r = pool x y r + min y (r-x) := by
  unfold separate pool
  omega
theorem agrees (x y r) : pool x y r=separate x y r ↔ r≤x ∨ y=0 := by
  unfold pool separate
  omega

theorem bills_iff (v x y r n) : n ∈ bills v x y r ↔
    (v≠.earlier ∧ n=pool x y r) ∨ (v≠.together ∧ n=separate x y r) := by
  cases v <;> by_cases h : pool x y r=separate x y r <;> simp [bills,h]

def belongs (p : Proposal) (x : Outlay) (t : Moment) :=
  x.job==p.key && x.whose==p.orderedBy && x.incurred.inside p.time t && decide (0<x.amount)
theorem belongs_iff (p x t) : belongs p x t=true ↔
    x.job=p.key ∧ x.whose=p.orderedBy ∧ p.time.through x.incurred=true ∧
    x.incurred.through t=true ∧ 0<x.amount := by
  simp [belongs,Moment.inside,and_assoc]



def together (v : Term) (a : Incident) (t : Moment) (p : Proposal) (x : Outlay)
    (currency : Key) (l : Loss) (basis : Bool) (r : Nat) (g : Link) : List Nat :=
  if permit v a p t && belongs p x t && x.id != a.debt.key && x.id != l.id && l.currency==currency then
    match consequence a t l basis with
    | some b => bills g (expense p x t) b.units r
    | none => []
  else []

theorem together_iff (v a t p x c l basis r g n) :
    n ∈ together v a t p x c l basis r g ↔
    Can v a p t ∧ belongs p x t=true ∧ x.id≠a.debt.key ∧ x.id≠l.id ∧ l.currency=c ∧ Interest a t l ∧ basis=true ∧ l.id≠a.debt.key ∧
    ((g≠.earlier ∧ n=expense p x t+l.units-r) ∨
      (g≠.together ∧ n=expense p x t-r+l.units)) := by
  unfold together
  cases e : consequence a t l basis with
  | some b =>
    obtain ⟨i,u,f,rfl⟩ := (cause ..).mp e
    split
    · rename_i h
      simp [permit_iff] at h
      simp [i,u,f,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2,bills_iff,pool,separate,newDuty]
    · rename_i h
      simp [permit_iff] at h
      simp
      exact fun b c o x d => False.elim (h b c o x d)
  | none =>
    have bad : ¬ (Interest a t l ∧ basis=true ∧ l.id≠a.debt.key) := by
      rintro ⟨i,u,f⟩
      have fact := (cause a t l basis (newDuty a l)).mpr ⟨i,u,f,rfl⟩
      rw [e] at fact
      contradiction
    simp only [not_and] at bad
    simp
    intro _ _ _ _ _ i u
    exact fun f => False.elim (bad i u f)

theorem once (v a t p x c l basis r g n)
    (m : n ∈ together v a t p x c l basis r g) :
    x.id≠l.id ∧ n≤min x.necessary x.amount+l.units := by
  obtain ⟨_,_,_,k,_,_,_,_,e⟩ := (together_iff ..).mp m
  refine ⟨k,?_⟩
  unfold expense at e
  split at e <;> omega

def credited (a : Incident) (x : Outlay) (c : Key) (t : Moment) (e : Item Delivery) :=
  e.deal==a.debt.deal && e.what.forKey==x.id && e.what.giver==a.debt.debtor &&
    e.what.recipient==x.whose && e.what.object==Object.money c && e.time.inside x.incurred t
theorem credited_iff (a x c t e) : credited a x c t e=true ↔
    e.deal=a.debt.deal ∧ e.what.forKey=x.id ∧ e.what.giver=a.debt.debtor ∧
    e.what.recipient=x.whose ∧ e.what.object=.money c ∧
    x.incurred.through e.time=true ∧ e.time.through t=true := by
  simp [credited,Moment.inside,and_assoc]


def accrued (l : Loss) (e : Item Delivery) (g : Link) :=
  if l.atTime.through e.time then g else .earlier

def settlement (v : Term) (a : Incident) (t : Moment) (p : Proposal) (x : Outlay)
    (c : Key) (l : Loss) (basis : Bool) (e : Item Delivery) (g : Link) :=
  if credited a x c t e then together v a t p x c l basis e.what.units (accrued l e g)
  else
    let fromLoss := credited a {x with id:=l.id,incurred:=l.atTime} c t e
    (together v a t p x c l basis 0 g).map fun n =>
      n-(if fromLoss then min e.what.units l.units else 0)
theorem beforeLoss (v a t p x c l b e g) (h : credited a x c t e=true)
    (k : l.atTime.through e.time=false) :
    settlement v a t p x c l b e g=together v a t p x c l b e.what.units .earlier := by
  simp [settlement,h,accrued,k]

theorem laterIntact (v a t p x c l b e g n)
    (h : credited a x c t e=true) (k : l.atTime.through e.time=false)
    (m : n ∈ settlement v a t p x c l b e g) :
    n=expense p x t-e.what.units+l.units ∧ l.units ≤ n := by
  rw [beforeLoss _ _ _ _ _ _ _ _ _ _ h k] at m
  obtain ⟨_,_,_,_,_,_,_,_,u⟩ := (together_iff ..).mp m
  simp at u
  omega

theorem notHere (v a t p x c) (l : Loss) (b e g) (h : credited a x c t e=false)
    (j : credited a {x with id:=l.id,incurred:=l.atTime} c t e=false) :
    settlement v a t p x c l b e g=together v a t p x c l b 0 g := by
  simp [settlement,h,j]
theorem twoKeys (a) (x : Outlay) (c t e l) (h : x.id≠Loss.id l) (p : credited a x c t e=true) :
    credited a {x with id:=l.id,incurred:=l.atTime} c t e=false := by
  apply Bool.eq_false_iff.mpr
  intro q
  exact h (((credited_iff ..).mp p).2.1.symm.trans ((credited_iff ..).mp q).2.1)


namespace Trials
open Cases
def job : Proposal := ⟨10,4,7,3,.task 1,⟨5,2⟩,.self,[],false,false⟩
def i := {incident with debt:={part with object:=.work 1}}
def fee : Outlay := ⟨9,10,3,⟨5,3⟩,6,6,0⟩
def hire := {job with timely:=true,reasonablePrice:=true,way:=.hire 5}
def covered (v p) := if permit v i p t then expense p fee t else 0
theorem repair :
    covered .both job=0 ∧ covered .hiredOnly job=6 ∧
    covered .both {job with timely:=true}=6 ∧ covered .both hire=6 ∧
    covered .both {hire with way:=.hire 2}=0 ∧ covered .both {hire with reasonablePrice:=false}=0 ∧
    covered .both {hire with banned:=[.contract]}=0 ∧ covered .both {hire with banned:=[.statute]}=0 ∧
    covered .both {hire with banned:=[.act]}=0 ∧ covered .both {hire with banned:=[.nature]}=0 ∧
    expense hire fee ⟨5,2⟩=0 ∧ expense hire {fee with necessary:=5,saving:=2} t=3 ∧
    together .both i t hire fee 1 loss true 0 .unknown=[13] ∧
    together .both i t hire fee 1 {loss with id:=9} true 0 .unknown=[] ∧
    together .both i t hire fee 1 {loss with victim:=5} true 0 .unknown=[] ∧
    together .both i t hire fee 1 loss true 7 .unknown=[6,7] := by decide

theorem attributed :
    let e := payment 9 7
    let ask := fun x r => settlement .both i t hire x 1 loss true r .unknown
    ask fee e=[6,7] ∧ ask {fee with job:=77} e=[] ∧ ask {fee with whose:=77} e=[] ∧
    ask {fee with incurred:=⟨8,1⟩} e=[] ∧ ask {fee with id:=7} e=[] ∧
    ask fee {e with deal:=7}=[13] ∧ ask fee {e with time:=⟨5,2⟩}=[13] ∧
    ask fee {e with what:={e.what with forKey:=8}}=[6] ∧
    ask fee {e with what:={e.what with forKey:=8,units:=9}}=[6] ∧
    ask fee {e with what:={e.what with forKey:=77}}=[13] ∧
    ask fee {e with what:={e.what with recipient:=7}}=[13] ∧
    ask fee {e with what:={e.what with object:=.money 2}}=[13] ∧
    demand i t loss true [e]=some 7 := by
  repeat' first | apply And.intro | rfl

theorem chronology :
    let later := {loss with atTime:=⟨5,5⟩}
    let total := fun m g => settlement .both i t hire fee 1 later true {payment 9 7 with time:=m} g
    total ⟨5,4⟩ .unknown=[7] ∧ total ⟨5,4⟩ .together=[7] ∧
    total ⟨5,5⟩ .unknown=[6,7] ∧ total ⟨5,6⟩ .unknown=[6,7] ∧
    total ⟨5,6⟩ .earlier=[7] ∧ total ⟨5,6⟩ .together=[6] := by
  repeat' first | apply And.intro | rfl

theorem piano :
    firstGroup (.give 1 .rent true false)=true ∧ secondGroup false (.give 1 .rent true false)=false ∧
    secondGroup true (.give 1 .rent true false)=true ∧ secondGroup true (.give 1 .owner true false)=false ∧
    under398 (.give 1 .rent true false)=true ∧ under397 (.give 1 .owner true false)=false ∧
    bills .unknown 80 50 80=[50] ∧ bills .unknown 80 50 81=[49,50] ∧
    bills .unknown 80 50 100=[30,50] ∧ bills .earlier 80 50 100=[50] ∧
    bills .together 80 50 100=[30] ∧ bills .unknown 80 0 100=[0] := by decide

def row (l r u : Nat) :=
  let a := pool 80 l r
  let b := separate 80 l r
  let v := if u==1 then Link.together else if u==2 then Link.earlier else Link.unknown
  (bills v 80 l r).map (fun n => [a,b,b-a,n])

end Trials
end Dogma.Redress.Replacement
