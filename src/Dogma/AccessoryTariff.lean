import Dogma.DelayBenefitHistory
import Dogma.AlertOmission




set_option autoImplicit false

namespace Dogma.Personal.Transfer.AccessoryTariff
open HistoryBenefits
open HistoryBenefits.Delay (Earlier)
open Routes.Tape (Balance)

def principal (h : Wire) (xs : Earlier) : Option (Balance × Result) := do
  if Delay.history h xs then
    let w ← check h
    let z ← Collateral.titleOf (book h w)
    pure (w,z)
  else none

def Payment (h : Wire) (xs : Earlier) (w : Balance) (z : Result) : Prop :=
  Delay.History h xs ∧
  Single.ordered h.debt h.terms h.receipt h.cut=true ∧
  Routes.Tape.go h.cover h.debt h.demand h.cut [Single.post h.receipt]=some w ∧
  Shift (book h w) z

theorem principal_iff (h xs w z) : principal h xs=some (w,z) ↔ Payment h xs w z := by
  unfold Payment
  rw [←Delay.history_iff,←shift_iff]
  simp [principal,Defects.if_result,Option.bind_eq_some,check_iff]
  intro a
  have comp := ((Delay.history_iff ..).mp a).2.1
  simp [comp,and_assoc]



theorem delay_iff (h xs m w s) :
    Delay.take h xs m=some (w,s) ↔
    principal h xs=some (w,s.right) ∧ Delay.Applies h.debt.principal m s.delay := by
  rw [Delay.take_iff,principal_iff]
  constructor
  · rintro ⟨a,⟨_,b,c⟩,d,e⟩
    exact ⟨⟨a,b,c,d⟩,e⟩
  · rintro ⟨⟨a,b,c,d⟩,e⟩
    exact ⟨a,⟨a.2.1,b,c⟩,d,e⟩

theorem Payment.titleOfPayment {h xs w z} (p : Payment h xs w z) :
    result (book h w).payment h.cut=some z :=
  (title ..).mpr ((Papers.convey_iff ..).mp ((shift_iff ..).mpr p.2.2.2)).2.2

theorem Payment.process {h xs w z} (p : Payment h xs w z) :
    Single.process h.cover h.debt h.terms h.demand h.cut h.receipt=some (w,z) :=
  (Single.trace ..).mpr ⟨p.2.1,p.2.2.1,(together ..).mp p.titleOfPayment⟩

def credited (h : Wire) :=
  min (Promise.amount (Promise.prepare h.cover h.debt h.demand) h.debt.due)
    h.receipt.what.units

theorem Payment.amounts {h xs w z} (p : Payment h xs w z) :
    0<z.successor.units ∧ z.successor.units=credited h ∧
    z.successor.units+w.excessP=h.receipt.what.units ∧ z.held=w.debt.face ∧
    z.held+z.successor.units=h.debt.due ∧
    volume h.debt.principal h.demand xs+h.debt.due=h.debt.principal.units ∧
    (z.held=0 ↔ credited h=h.debt.due) := by
  have s := p.process
  have e := Single.proceeds _ _ _ _ _ _ _ _ s
  obtain ⟨_,_,_,_,_,extra,left,sum,_⟩ := Single.credited _ _ _ _ _ _ _ _ s
  obtain ⟨_,_,_,_,n,v,b⟩ := p.1
  obtain ⟨_,_,law,_,eq,_⟩ := p.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,pos,_⟩,_⟩ := law
  refine ⟨by rw [eq]; exact pos,e,extra,left,sum,?_,?_⟩
  · rw [(received_iff ..).mpr v,b]
  · unfold credited
    omega

theorem Payment.identity {h xs w z} (p : Payment h xs w z) :
    z.successor={h.debt.principal with creditor:=h.cover.guaranty.surety,units:=credited h} ∧
    z.terms=h.terms ∧ z.date=h.receipt.time ∧
    z.successor.basis=.agreement ∧ z.successor.creditor≠h.debt.principal.creditor ∧
    h.receipt.what.forKey=h.cover.guaranty.id ∧ h.receipt.what.forKey≠h.debt.principal.key := by
  obtain ⟨eq,t,d,_⟩ := Single.identity _ _ _ _ _ _ _ _ p.process
  obtain ⟨k,n,_⟩ := Single.credited _ _ _ _ _ _ _ _ p.process
  have distinct := (held _ _ _ p.titleOfPayment).2.1
  refine ⟨?_,t,d,?_,distinct,k,n⟩
  · rw [← p.amounts.2.1]
    exact eq
  · rw [eq]; exact p.1.1


theorem Payment.byLaw {h xs w z} (p : Payment h xs w z) (id : Key)
    (fresh : id≠h.cover.guaranty.id) :
    let f := (book h w).payment
    (entry f).cause=.expense (.surety h.debt.principal h.cover.guaranty.surety) f.paid ∧
    (Cession.change f.primary (entry f) h.cut true).map Comparison.effect=some z ∧
    (Cession.change f.primary (Comparison.bargain f id true true) h.cut true).map
      Comparison.effect=some z ∧
    (Comparison.bargain f id true true).cause≠(entry f).cause ∧
    Cession.change f.primary (Comparison.bargain f id false true) h.cut true=none := by
  have r := p.titleOfPayment
  have d := Comparison.differentGround _ _ _ id r fresh
  exact ⟨rfl,((together ..).mp r).2,Comparison.equivalent _ _ _ r id,
    (fun e => by cases e),d.2.2⟩



def settlement (h : Wire) : Balance :=
  let n := Promise.amount (Promise.prepare h.cover h.debt h.demand) h.debt.due
  ⟨⟨h.debt.due-credited h,n-credited h⟩,0,h.receipt.what.units-credited h⟩

def content (h : Wire) : Result :=
  ⟨h.debt.due-credited h,
    {h.debt.principal with creditor:=h.cover.guaranty.surety,units:=credited h},
    h.terms,h.receipt.time⟩

theorem Payment.canonical {h xs w z} (p : Payment h xs w z) :
    w=settlement h ∧ z=content h := by
  obtain ⟨_,_,_,_,zero,ex,face,sum,free⟩ := Single.credited _ _ _ _ _ _ _ _ p.process
  have e := p.amounts.2.1
  obtain ⟨id,t,u,_⟩ := p.identity
  have rem : z.held=h.debt.due-credited h := by omega
  have left : w.debt.face=h.debt.due-credited h := by omega
  have unused : w.debt.free=
      Promise.amount (Promise.prepare h.cover h.debt h.demand) h.debt.due-credited h := by omega
  have excess : w.excessP=h.receipt.what.units-credited h := by omega
  constructor
  · have pair : w=⟨⟨w.debt.face,w.debt.free⟩,w.excessD,w.excessP⟩ := rfl
    rw [pair,left,unused,zero,excess]
    rfl
  · cases z
    simp only [content,Result.mk.injEq]
    exact ⟨rem,id,t,u⟩

open Routes.Tape (Course start valid posted window)
def Posting (h : Wire) (w : Balance) : Prop :=
  let es := [Single.post h.receipt]
  ∃ r, Promise.recover h.cover h.debt h.demand=some r ∧
    h.cover.guaranty.route=.solidary ∧ h.debt.component=.principal ∧
    r.instrument≠h.debt.principal.key ∧ h.demand.through h.cut=true ∧
    Trace.Admissible (window h.cut es) ∧
    (∀ e ∈ window h.cut es, valid h.cover h.debt r h.demand e=true) ∧
    Course (start h.debt r) (posted h.cut es) w

def Facts (h : Wire) (xs : Earlier) : Prop :=
  Delay.History h xs ∧ h.receipt.time.through h.cut=true ∧
  (∃ u, h.debt.file.defaultAt=some u ∧ h.terms.due.through u=true) ∧
  Posting h (settlement h) ∧ Law (book h (settlement h)).payment h.cut

theorem ordered_iff (h : Wire) :
    Single.ordered h.debt h.terms h.receipt h.cut=true ↔
    h.receipt.time.through h.cut=true ∧
      ∃ u, h.debt.file.defaultAt=some u ∧ h.terms.due.through u=true := by
  cases k : h.debt.file.defaultAt <;> simp [Single.ordered,k,Option.any]

theorem Posting.bound {h w} (q : Posting h w) (l : Law (book h w).payment h.cut) :
    Papers.bound (book h w).payment (book h w).claim (book h w).paid=true := by
  obtain ⟨r,u,_,pr,_⟩ := q
  obtain ⟨⟨_,_,_,_,_,_,_,cov,_⟩,_⟩ := (Promise.recover_iff ..).mp u
  rw [pr] at cov
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pay,_,lim,money,_⟩ := l
  have incl : (book h w).payment.i.covers .principal=true := cov
  apply (Papers.bound_iff ..).mpr
  refine ⟨money,pay.2.2.2.2.2.2.1,?_,?_,?_,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · simp [book,Single.fund]
  · simp [book,Papers.Parts.total]
  · rw [Volume.slice,if_pos incl]
    exact lim

theorem payment_iff (h xs w z) :
    Payment h xs w z ↔ Facts h xs ∧ w=settlement h ∧ z=content h := by
  constructor
  · intro p
    obtain ⟨e,k⟩ := p.canonical
    subst w
    obtain ⟨history,ord,tape,_,_,law,_⟩ := p
    obtain ⟨time,due⟩ := (ordered_iff h).mp ord
    exact ⟨⟨history,time,due,(Routes.Tape.permitted ..).mp tape,law⟩,rfl,k⟩
  · rintro ⟨⟨history,time,due,q,l⟩,rfl,rfl⟩
    let w := settlement h
    let z := made (book h w).payment
    have p : Payment h xs w z :=
      ⟨history,(ordered_iff h).mpr ⟨time,due⟩,(Routes.Tape.permitted ..).mpr q,
        (shift_iff ..).mp ((Papers.convey_iff ..).mpr ⟨q.bound l,rfl,l,rfl⟩)⟩
    exact p.canonical.2 ▸ p

end Dogma.Personal.Transfer.AccessoryTariff
