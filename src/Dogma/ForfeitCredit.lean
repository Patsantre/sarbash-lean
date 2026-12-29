import Dogma.LenityExamples


set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
namespace Dogma.Forfeit.Court.Work
open Redress
open Redress.Fault.Trials (day file no)

structure Case where
  service : Bond
  price : Bond
  promised : Moment
  delivered : Moment
  due : Moment
  onCompletion : Bool
  paid : Moment
  contractorBlame : Bool
  impediment : Bool
  otherCause : Bool
  faultOnly : Bool := false
  impedimentFrom : Option Moment := none
  sharedDays : List Nat := []
  deriving DecidableEq, Repr

def work : Object → Bool
  | .work _ => true
  | _ => false

def sides (x : Case) :=
  x.service.deal==x.price.deal && x.service.key != x.price.key &&
  x.service.creditor==x.price.debtor && x.service.debtor==x.price.creditor &&
  x.price.conduct==.doAct && x.service.conduct==.doAct && work x.service.object &&
  x.price.debtor != x.price.creditor && x.price.basis==.agreement && x.service.basis==.agreement &&
  decide (0<x.price.units ∧ 0<x.service.units) && Foreign.money x.price.object
def deadline (x : Case) :=
  if x.onCompletion && x.due.earlier x.delivered then x.delivered else x.due



def obstructs (x : Case) :=
  sides x && x.promised.earlier x.delivered && (!x.faultOnly || x.contractorBlame) &&
    x.impediment && (deadline x).earlier x.delivered

theorem notYet (x : Case) (p : x.onCompletion=true) : obstructs x=false := by
  have z : x.delivered.earlier x.delivered=false := by simp [Moment.earlier]
  cases e : x.due.earlier x.delivered <;> simp [obstructs,deadline,p,e,z]




def start (x : Case) :=
  let m := x.impedimentFrom.getD x.promised
  if x.promised.earlier m then m else Moment.mk x.promised.day (x.promised.pos+1)

theorem begins (x s) :
    (start x).through s=true ↔ x.promised.earlier s=true ∧
      ∀ d, x.impedimentFrom=some d → d.through s=true := by
  cases h : x.impedimentFrom <;> simp [start,h,Moment.through_iff,Moment.before_iff]
  · omega
  · split
    · omega
    · dsimp only; omega

def calendar (x : Case) (exclude : Bool) : Delay.Calendar :=
  let k : Delay.Part := ⟨0,x.price.units⟩
  let g : Delay.Span := ⟨x.price,k,start x,x.delivered,true,false⟩
  ⟨x.price,deadline x,[(k,x.paid)],if exclude && obstructs x then [g] else []⟩


theorem time (x exclude s) :
    Delay.lateDebt (calendar x exclude) 0 s=true ↔ 0<x.price.units ∧
      (deadline x).earlier s=true ∧ s.earlier x.paid=true ∧
      (exclude=true → obstructs x=true → (start x).through s=true → x.delivered.through s=true) := by
  have A : (start x).through s=true → s.earlier x.delivered=true →
      (start x).earlier x.delivered=true := by
    simp only [Moment.through_iff,Moment.before_iff];omega
  have D : x.delivered.through s=true ↔ s.earlier x.delivered≠true := by
    simp only [Ne,Moment.through_iff,Moment.before_iff];omega
  rw [D]
  by_cases pos : 0<x.price.units
  · cases exclude <;> cases b : obstructs x <;>
      simp [calendar,b,Delay.debtor_iff,Delay.openAt,Delay.Part.covers,Delay.affects,
        Delay.ongoing,Delay.Part.fits,Delay.excuse,pos,Nat.ne_of_gt pos,and_comm,and_left_comm,and_assoc]
    cases p : (start x).through s <;> cases q : s.earlier x.delivered <;> simp [p,q] at *
    simp [A]
  · simp [Delay.debtor_iff,Delay.openAt,calendar,pos]

def claim (x : Case) (exclude : Bool) (r : Nat) : History :=
  let b := x.price
  let a := {Forfeit.Trials.rent b with chosen:=⟨.contract,⟨0,r,none⟩⟩}
  ⟨a,1,day 7,.business,.text,fun i =>
    let z := Delay.lateDebt (calendar x exclude) 0 (day i)
    ⟨{file false no no 6 with breach:=⟨b,day i,if z then .missing else .none⟩,wrongful:=⟨day i,.yes⟩},b.units,z⟩⟩

def atRate (x : Case) (exclude : Bool) (r n : Nat) :=
  let h := claim x exclude r
  let w := fun i => (h.day i).late
  if sides x then bill h w n else none




def common (x : Case) (i : Nat) :=
  decide (0<i ∧ i∈x.sharedDays) && x.promised.earlier (day i) &&
    Delay.lateDebt (calendar x true) 0 (day i)

def daysOf (x : Case) (n : Nat) :=
  (throughZero n).filter (common x)

theorem days_iff (x n i) : i ∈ daysOf x n ↔
    i≤n ∧ 0<i ∧ i∈x.sharedDays ∧ x.promised.earlier (day i)=true ∧
      Delay.lateDebt (calendar x true) 0 (day i)=true := by
  simp [daysOf,List.mem_filter,common,and_assoc,throughZero_iff]



def rawRoom (x : Case) (n : Nat) := (daysOf x n).length*x.price.units*100
def room (x : Case) (n : Nat) := rawRoom x n / 10000

def role (x : Case) (customerAtFault : Bool) (n base : Nat) :=
  let caused := x.promised.earlier x.delivered && x.promised.earlier x.paid &&
    x.otherCause && sides x && decide (0<rawRoom x n ∧ 0<base)
  let facts : Shared.Facts := ⟨customerAtFault,caused,.yes,false,false,false,false,false⟩
  Shared.power Shared.Trials.context false facts x.contractorBlame

theorem link (x b n s) : role x b n s=.must ↔ b=true ∧ x.promised.earlier x.delivered=true ∧
    x.promised.earlier x.paid=true ∧ x.otherCause=true ∧ sides x=true ∧ 0<rawRoom x n ∧
      0<s ∧ x.contractorBlame=true := by
  simp [role,Shared.required_iff,and_assoc]

structure Figure where
  before : Nat
  excluded : Nat
  further : Nat
  rate : Nat
  result : Nat
  deriving DecidableEq, Repr

def corrected (v : Reading) (e : Proofs) (m : Matter) (q : Shared.Motion)
    (gross shortened afterShare n : Nat) :=
  if shortened≤gross ∧ m.amount=afterShare ∧ Shared.accepts q shortened 0 afterShare ∧
     accepted v .preserve m e n then
    some (Figure.mk gross (gross-shortened) (shortened-afterShare) (afterShare-n) n)
  else none

theorem exact (v e m q g s a n z) : corrected v e m q g s a n=some z ↔
    s≤g ∧ m.amount=a ∧ Shared.Valid q s 0 a ∧
    (n=m.amount ∨ (Can v m e ∧ n<m.amount ∧ 0<n)) ∧
    Figure.mk g (g-s) (s-a) (a-n) n=z := by
  simp [corrected,Shared.valid_iff,result,and_assoc]

theorem conservation (v e m q g s a n z) (h : corrected v e m q g s a n=some z) :
    z.before=z.excluded+z.further+z.rate+z.result ∧ (q=.neither → z.further=0) := by
  obtain ⟨r,t,u,p,rfl⟩ := (exact ..).mp h
  have := u.1
  have k := u.2.1
  dsimp
  constructor
  · have l : n ≤ a := by rcases p with h|⟨_,h,_⟩ <;> omega
    omega
  intro b; have d := k b; omega

structure Covenant where
  docket : Key
  fine : Key
  service : Bond
  price : Bond
  deriving DecidableEq, Repr

def fileOf (k : Covenant) (x : Case) (a : Nat) : Matter :=
  ⟨k.docket,k.fine,x.price.debtor,x.price.creditor,.contract,true,true,a⟩



def heard (k : Covenant) (x : Case) (e : Proofs) (n a : Nat) :=
  sides x && x.service==k.service && x.price==k.price &&
  k.fine != k.price.key && k.fine != k.service.key &&
  sameMatter (fileOf k x a) e &&
  decide (0<n ∧ n≤6) && (day 7).through e.heard &&
  x.paid.through e.heard && x.delivered.through e.heard



def dated (n : Nat) (d : Redress.Fault.Finding) :=
  if (day n).through d.atTime then d else {d with fact:=.unknown}
def afterCalculation (n : Nat) (e : Proofs) :=
  {e with
    requests:=e.requests.filter fun x => (day n).through x.filed
    obvious:=dated n e.obvious
    extraordinary:=dated n e.extraordinary
    danger:=dated n e.danger}

def hear (k : Covenant) (x : Case) (e : Proofs) (n a result : Nat) := do
  if !(heard k x e n a) then none else
    let g ← atRate x false 100 n
    let s ← atRate x true 100 n
    if g%10000=0 ∧ s%10000=0 ∧ s/10000-a≤room x n then
      corrected text (afterCalculation n e) (fileOf k x a) (role x true n (s/10000)) (g/10000) (s/10000) a result
    else none

theorem heard_iff (k x e n a r z) :
    hear k x e n a r=some z ↔
    heard k x e n a=true ∧ ∃ g s,
      atRate x false 100 n=some g ∧ atRate x true 100 n=some s ∧
      g%10000=0 ∧ s%10000=0 ∧ s/10000-a≤room x n ∧
      corrected text (afterCalculation n e) (fileOf k x a) (role x true n (s/10000)) (g/10000) (s/10000) a r=some z := by
  cases u : heard k x e n a <;> cases y : atRate x false 100 n <;>
    cases j : atRate x true 100 n <;> simp [hear,u,y,j,bind,Option.bind]
  split <;> simp_all [and_assoc]
  intros
  omega
theorem noFuture (k x e n a r z) (p : hear k x e n a r=some z) :
    x.service=k.service ∧ x.price=k.price ∧ x.price.conduct=.doAct ∧
    sameMatter (fileOf k x a) e=true ∧ x.paid.through e.heard=true ∧
    x.delivered.through e.heard=true ∧ (∀ i, i≤n → (day i).through e.heard=true) := by
  have u := ((heard_iff ..).mp p).1
  simp only [heard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at u
  obtain ⟨s,h,b,_,_,c,_,k,q,y,f⟩ := u
  have t : x.price.conduct=.doAct := by
    simp only [sides,Bool.and_eq_true,beq_iff_eq,and_assoc] at s
    exact s.2.2.2.2.1
  refine ⟨h,b,t,c,y,f,?_⟩
  intro i v
  simp only [day,Moment.through_iff] at q ⊢
  omega

namespace Trials
def job : Case :=
  ⟨{Cases.part with key:=6,debtor:=20,creditor:=10,object:=.work 1},
    ⟨8,4,6,.agreement,10,20,.doAct,.money 1,1000⟩,day 0,day 3,day 0,false,day 5,true,true,false,false,none,[]⟩
def report (request : Bool) : Proofs :=
  let found : Redress.Fault.Finding := ⟨day 6,.yes⟩
  let motion : Motion := ⟨33,7,job.price.debtor,true,day 6⟩
  ⟨⟨33,7,job.price.debtor,job.price.creditor⟩,day 7,if request then [motion] else [],found,found,found,false⟩

def written : Covenant := ⟨33,7,job.service,job.price⟩
def worked (x : Case) (e : Proofs) (adjusted n : Nat) :=
  hear written x e 4 adjusted n

theorem periods :
    atRate job false 100 4=some 400000 ∧ atRate job true 100 4=some 200000 ∧
    atRate job true 50 4=some 100000 ∧ atRate job true 50 3=some 50000 ∧
    atRate {job with onCompletion:=true} true 100 4=some 100000 ∧
    atRate {job with impediment:=false} true 100 4=some 400000 ∧
    atRate {job with contractorBlame:=false} true 100 4=some 200000 ∧
    atRate {job with contractorBlame:=false,faultOnly:=true} true 100 4=some 400000 ∧
    atRate {job with service:={job.service with creditor:=15}} true 100 4=none ∧
    worked job (report false) 20 20=some ⟨40,20,0,0,20⟩ ∧
    worked job (report true) 20 10=some ⟨40,20,0,10,10⟩ ∧
    worked job (report true) 0 0=none ∧
    worked job (report false) 20 10=none ∧
    worked {job with otherCause:=true} (report false) 15 15=none ∧
    worked {job with otherCause:=true,sharedDays:=[3,4]} (report false) 15 15=some ⟨40,20,5,0,15⟩ ∧
    worked {job with impediment:=false} (report false) 15 15=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Forfeit.Court.Work
