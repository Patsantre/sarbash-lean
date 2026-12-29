import Dogma.LoanAccrual



set_option autoImplicit false
namespace Dogma.LoanAccrual
open Redress.Delay
open Redress.ForcedUse (use free sanction)
open Redress.ForcedUse.Interests (Reading scope)
open Interest (Title)

structure Mode where
  circle : Interest.Scope
  beginAt : Interest.Deferred.Start
  exemption : Reading
  deriving DecidableEq, Repr

inductive StartAt where
  | received (time : Moment)
  | after (last : Moment)
  | outside
  deriving DecidableEq, Repr

def start (x : File) (m : Mode) :=
  match x.paper.fromAct with
  | .issue => StartAt.received x.delivery.time
  | .service .. =>
    if deferred x then
      match m.beginAt with
      | .received => .received x.delivery.time
      | .overdue => .after x.paper.due
    else .outside

def reached (t : Moment) : StartAt → Bool
  | .received a => a.through t
  | .after a => a.earlier t
  | .outside => false

def Started (x : File) (m : Mode) (t : Moment) :=
  match x.paper.fromAct with
  | .issue => x.delivery.time.through t=true
  | .service .. => Gap x ∧
    ((m.beginAt=Interest.Deferred.Start.received ∧ x.delivery.time.through t=true) ∨
     (m.beginAt=Interest.Deferred.Start.overdue ∧ x.paper.due.earlier t=true))

theorem start_iff (x m t) : reached t (start x m)=true ↔ Started x m t := by
  cases a : x.paper.fromAct <;> cases b : m.beginAt <;> cases c : deferred x <;>
    simp [start,Started,reached,a,b,c,←gap_iff]



def silentLoan (x : File) :=
  x.paper.fromAct==.issue && x.link.law==.silent && x.link.contract==.silent

def basis (x : File) (m : Mode) :=
  if silentLoan x then Title.insufficient else Interest.title m.circle x.link

def indicated : Title → Evidence
  | .insufficient => .unknown
  | .conflict => .conflict
  | k => if Interest.liable k then .yes else .no

def Entitled (x : File) (m : Mode) :=
  Interest.Positive m.circle x.link ∧
  (x.paper.fromAct=.issue → x.link.law=.includeFee ∨ x.link.contract=.includeFee)

theorem title_iff (x m) : indicated (basis x m)=.yes ↔ Entitled x m := by
  have e (k) : indicated k=.yes ↔ Interest.liable k=true := by cases k <;> decide
  rw [e]
  unfold basis Entitled
  by_cases z : silentLoan x=true
  · rw [if_pos z]
    simp [silentLoan] at z
    obtain ⟨⟨a,b⟩,c⟩ := z
    simp [a,b,c,Interest.liable]
  rw [if_neg z,Interest.title_iff]
  refine ⟨fun g => ⟨g,?_⟩,And.left⟩
  intro a
  rcases g.2.2.2.2.2.2 with i|j|o
  · exact .inl i
  · exact .inr j
  exact (z (by simp [silentLoan,a,o.1,o.2.1])).elim



def remedy (x : File) :=
  if x.paper.penalty && !x.facts.retainInterest then Evidence.no else x.facts.prerequisites

def Grounds (x : File) :=
  x.facts.prerequisites=.yes ∧ (x.paper.penalty=true → x.facts.retainInterest=true)

theorem remedy_iff (x) : remedy x=.yes ↔ Grounds x := by
  cases p : x.paper.penalty <;> cases k : x.facts.retainInterest <;> simp [remedy,Grounds,p,k]

def paidAt (x : File) (t : Moment) := volume x.debt t x.paid




def calendar (x : File) (t : Moment) : Calendar :=
  ⟨x.debt,x.paper.due,[(⟨0,paidAt x t⟩,t)],x.facts.obstacles⟩

theorem open_iff (x t i) :
    openAt (calendar x t) i t=true ↔ paidAt x t≤i ∧ i<x.debt.units := by
  simp [openAt,calendar,Part.covers,Moment.earlier,and_comm]

def feeOn (x : File) (m : Mode) (t : Moment) :=
  reached t (start x m) && use (scope m.exemption) (calendar x t) (paidAt x t) t

def lateOn (x : File) (m : Mode) (t : Moment) :=
  sanction (calendar x t) (paidAt x t) t true &&
  !(m.exemption==.broad && creditor (calendar x t) (paidAt x t) t)

def UseTime (x : File) (m : Mode) (t : Moment) :=
  Started x m t ∧ paidAt x t<x.debt.units ∧
  free (scope m.exemption) (calendar x t) (paidAt x t) t=false

def DefaultTime (x : File) (m : Mode) (t : Moment) :=
  paidAt x t<x.debt.units ∧ x.paper.due.earlier t=true ∧
  (∀ s ∈ x.facts.obstacles, affects x.debt (paidAt x t) s=true →
    ongoing s t=true → excuse s=false) ∧
  (m.exemption=.broad → creditor (calendar x t) (paidAt x t) t=false)

theorem feeOn_iff {x} (h : Verified x) (m t) : feeOn x m t=true ↔ UseTime x m t := by
  have cash : Foreign.cashBond (calendar x t).debt=true := (verifiedFacts h).1
  simp [feeOn,UseTime,use,cash,start_iff,open_iff,and_assoc]

theorem lateOn_iff {x} (h : Verified x) (m t) : lateOn x m t=true ↔ DefaultTime x m t := by
  have cash : Foreign.cashBond (calendar x t).debt=true := (verifiedFacts h).1
  by_cases z : m.exemption=.broad <;> simp [z,lateOn,DefaultTime,sanction,cash,debtor_iff,open_iff,and_assoc]
  <;> intro _ <;> rfl

structure Answer where
  remaining : Nat
  origin : Title
  fromTime : StartAt
  forDefault : Evidence
  fee : Evidence
  late : Evidence
  deriving DecidableEq, Repr

def restrict (active : Bool) (e : Evidence) := if active then e else Evidence.no

def readAt (x : File) (m : Mode) (t : Moment) : Answer :=
  ⟨x.debt.units-paidAt x t,basis x m,start x m,remedy x,
    restrict (feeOn x m t) (indicated (basis x m)),restrict (lateOn x m t) (remedy x)⟩

def run (x : File) (m : Mode) (t : Moment) : Option Answer :=
  if admissible x && x.delivery.time.through t && t.through x.cut then
    some (readAt x m t)
  else none

def Current (x : File) (t : Moment) :=
  Verified x ∧ x.delivery.time.through t=true ∧ t.through x.cut=true

theorem read_iff (x m t a) : run x m t=some a ↔ Current x t ∧ readAt x m t=a := by
  simp [run,Current,admissible_iff,and_assoc]

def Applies (p : Prop) (reason result : Evidence) :=
  (p ∧ result=reason) ∨ (¬p ∧ result=.no)

theorem restrict_iff {b : Bool} {p : Prop} (k : b=true ↔ p) (a r) :
    restrict b a=r ↔ Applies p a r := by
  cases b <;> simp [restrict,Applies,←k,eq_comm]

def Balance (x : File) (t : Moment) (n : Nat) :=
  ∃ u, Received x.debt t x.paid u ∧ u+n=x.debt.units

theorem balance_iff {x t} (h : Current x t) (n) :
    x.debt.units-paidAt x t=n ↔ Balance x t n := by
  have le := limit h.1 h.2.2
  simp only [Balance,←received_iff,paidAt]
  constructor
  · intro k; exact ⟨_,rfl,by omega⟩
  · rintro ⟨_,rfl,k⟩; omega



def Permitted (x : File) (m : Mode) (t : Moment) (a : Answer) :=
  Current x t ∧ Balance x t a.remaining ∧ basis x m=a.origin ∧ start x m=a.fromTime ∧
  remedy x=a.forDefault ∧ Applies (UseTime x m t) (indicated a.origin) a.fee ∧
  Applies (DefaultTime x m t) a.forDefault a.late

theorem run_iff (x m t a) : run x m t=some a ↔ Permitted x m t a := by
  rw [read_iff]
  unfold Permitted
  apply and_congr_right
  intro h
  cases a
  simp only [readAt,Answer.mk.injEq,balance_iff h,restrict_iff (feeOn_iff h.1 m t),
    restrict_iff (lateOn_iff h.1 m t)]
  constructor <;> rintro ⟨n,rfl,rfl,rfl,u,v⟩ <;> exact ⟨n,rfl,rfl,rfl,u,v⟩

theorem applies_yes {p e r} (h : Applies p e r) : r=.yes ↔ p ∧ e=.yes := by
  rcases h with ⟨a,rfl⟩|⟨a,rfl⟩ <;> simp [a]

theorem separately {x m t a} (h : run x m t=some a) :
    Balance x t a.remaining ∧
    (a.fee=.yes ↔ Entitled x m ∧ UseTime x m t) ∧
    (a.late=.yes ↔ Grounds x ∧ DefaultTime x m t) := by
  obtain ⟨_,n,u,_,v,k,j⟩ := (run_iff ..).mp h
  exact ⟨n,by rw [applies_yes k,←u,title_iff,and_comm],
    by rw [applies_yes j,←v,remedy_iff,and_comm]⟩

def figures (x : File) (m : Mode) (t : Moment) :=
  (run x m t).map fun a => (a.remaining,a.fee,a.late)

theorem pair_iff (x m t n) : figures x m t=some (n,.yes,.yes) ↔
    Current x t ∧ Balance x t n ∧ 0<n ∧ Entitled x m ∧ Started x m t ∧
    free (scope m.exemption) (calendar x t) (paidAt x t) t=false ∧
    Grounds x ∧ x.paper.due.earlier t=true ∧
    (∀ s ∈ x.facts.obstacles, affects x.debt (paidAt x t) s=true →
      ongoing s t=true → excuse s=false) ∧
    (m.exemption=.broad → creditor (calendar x t) (paidAt x t) t=false) := by
  simp only [figures,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨a,h,rfl,k,l⟩
    have c := ((read_iff ..).mp h).1
    obtain ⟨sum,f,s⟩ := separately h
    obtain ⟨e,d,p,v⟩ := f.mp k
    obtain ⟨g,_,q,w,r⟩ := s.mp l
    have eq := (balance_iff c _).mpr sum
    exact ⟨c,sum,by omega,e,d,v,g,q,w,r⟩
  · rintro ⟨c,sum,p,e,d,v,g,q,w,r⟩
    have h := (read_iff x m t _).mpr ⟨c,rfl⟩
    have eq := (balance_iff c _).mpr sum
    have pos : paidAt x t<x.debt.units := by omega
    obtain ⟨_,f,s⟩ := separately h
    exact ⟨_,h,eq,f.mpr ⟨e,d,pos,v⟩,s.mpr ⟨g,pos,q,w,r⟩⟩

theorem closed {x m t a} (h : run x m t=some a) (z : a.remaining=0) :
    a.fee=.no ∧ a.late=.no := by
  obtain ⟨c,n,_,_,_,k,j⟩ := (run_iff ..).mp h
  have sum := (balance_iff c _).mpr n
  have low : ¬paidAt x t<x.debt.units := by omega
  exact ⟨(k.resolve_left (fun u => low u.1.2.1)).2,(j.resolve_left (fun u => low u.1.1)).2⟩

theorem continuity {x : File} (h : x.paper.fromAct=.issue) (m : Mode) (t) :
    start x m=.received x.delivery.time ∧
    run x {m with beginAt:=.overdue} t=run x {m with beginAt:=.received} t := by
  simp [run,readAt,start,h,basis,feeOn,lateOn]

theorem noGap {x m t a b r} (h : run x m t=some a) (s : x.paper.fromAct=.service b r)
    (g : ¬Gap x) : a.fromTime=.outside ∧ a.fee=.no := by
  obtain ⟨_,rfl⟩ := (read_iff ..).mp h
  simp [readAt,start,s,gap_iff,g,restrict,feeOn,reached]

theorem ordinary {x m t a b r} (h : run x m t=some a) (s : x.paper.fromAct=.service b r)
    (l : x.facts.law=.silent) (c : x.paper.fee=.silent) :
    a.fee=.yes ↔ Interest.Class m.circle x.link ∧ UseTime x m t := by
  rw [(separately h).2.1]
  have cash : Interest.monetary x.link=true := (verifiedFacts ((read_iff ..).mp h).1.1).1
  have u : x.link.law=.silent := l
  have v : x.link.contract=.silent := c
  have k : x.link.purpose=.price := by simp [File.link,s]
  rw [Entitled,←Interest.title_iff,Interest.general_iff _ _ u v]
  simp [s,cash,Interest.Ordinary,u,v,k]




theorem freeContract {x m t a} (h : run x m t=some a)
    (s : x.paper.fee=.excludeFee) (l : x.facts.law=.silent) :
    a.origin=.excluded ∧ a.fee=.no ∧
    (a.late=.yes ↔ Grounds x ∧ DefaultTime x m t) := by
  have cash : Interest.monetary x.link=true := (verifiedFacts ((read_iff ..).mp h).1.1).1
  have u : x.link.law=.silent := l
  have v : x.link.contract=.excludeFee := s
  have k : basis x m=.excluded := by
    simp [basis,silentLoan,Interest.title,Interest.rejects,Interest.provides,u,v,cash]
  refine ⟨?_,?_,(separately h).2.2⟩
  · exact ((run_iff ..).mp h).2.2.1.symm.trans k
  · obtain ⟨_,rfl⟩ := (read_iff ..).mp h
    simp [readAt,k,restrict,indicated,Interest.liable]

theorem penaltyOnly {x m t a} (h : run x m t=some a)
    (p : x.paper.penalty=true) (r : x.facts.retainInterest=false) :
    a.late=.no ∧ (a.fee=.yes ↔ Entitled x m ∧ UseTime x m t) := by
  refine ⟨?_,(separately h).2.1⟩
  obtain ⟨_,rfl⟩ := (read_iff ..).mp h
  simp [readAt,restrict,remedy,p,r]

theorem impossible {x m t a} (h : run x m t=some a)
    (k : prevents (calendar x t) (paidAt x t) t=true) :
    a.fee=.no ∧ a.late=.no := by
  obtain ⟨_,rfl⟩ := (read_iff ..).mp h
  obtain ⟨u,v⟩ := Redress.ForcedUse.stopped _ _ _ k (scope m.exemption) true
  simp [readAt,restrict,feeOn,lateOn,u,v]




theorem loanPair {x : File} (o : x.paper.fromAct=.issue)
    (fee : x.paper.fee=.includeFee) (law : x.facts.law=.silent)
    (clear : x.facts.obstacles=[]) (m t n) :
    figures x m t=some (n,.yes,.yes) ↔
      Current x t ∧ Balance x t n ∧ 0<n ∧ x.paper.due.earlier t=true ∧
      x.facts.prerequisites=.yes ∧ (x.paper.penalty=true → x.facts.retainInterest=true) := by
  rw [pair_iff]
  apply and_congr_right
  intro c
  have cash : Interest.monetary x.link=true := (verifiedFacts c.1).1
  have ent : Entitled x m := by
    rw [←title_iff]
    have u : x.link.law=.silent := law
    have v : x.link.contract=.includeFee := fee
    simp [indicated,basis,silentLoan,u,v,Interest.title,cash,Interest.rejects,Interest.liable]
  simp [Started,o,c.2.1,ent,free,creditor,calendar,clear,Grounds,and_assoc,and_left_comm,and_comm]




theorem serviceDefault {x m t a b r} (h : run x m t=some a)
    (s : x.paper.fromAct=.service b r) (l : x.facts.law=.silent) (c : x.paper.fee=.silent)
    (startNow : m.beginAt=.received) (clear : x.facts.obstacles=[]) :
    a.fee=.yes ↔ Gap x ∧ Interest.Class m.circle x.link ∧ 0<a.remaining := by
  have cur := ((read_iff ..).mp h).1
  have amount := (balance_iff cur _).mpr (separately h).1
  have pos : 0<a.remaining ↔ paidAt x t<x.debt.units := by omega
  rw [ordinary h s l c,pos]
  simp [UseTime,Started,s,startNow,cur.2.1,free,creditor,calendar,clear,and_left_comm]

end Dogma.LoanAccrual
